/-
  Boole.TraitResolve — point spec-level trait-method calls at the concrete
  impl that implements them.

  An exec call to a trait method arrives already resolved (`resolved_method`
  names the impl).  The spec-level clauses an impl inherits from its trait —
  e.g. `impl&%13::mul`'s `requires mul_req(self, rhs)` — arrive with
  `resolved_method = null`, naming the abstract trait spec fn rather than the
  impl's.  Left that way, a caller sees an uninterpreted predicate, the
  impl's own spec fn (`Impl__12_mul_req`) is dropped as unreferenced, and the
  leftover generic vstd declarations fail SMT encoding.

  This pass rewrites such a call to the impl's spec fn when the call's type
  arguments are all concrete and name one impl: the impl whose trait type
  arguments they are.  A call with open type parameters is left unchanged.
  It runs before pruning, so the reference counts pruning consults already
  point at the impl: the impl's spec fn is kept, the abstract trait
  declaration dropped.
-/
import VerusLean.VLIR.Defs
import VerusLean.VLIR.Boole.Names
import VerusLean.VLIR.Boole.Reveal

namespace VerusLean.Boole.TraitResolve

open VerusLean
open VerusLean.Boole.Names

/-- The type names no type parameter. -/
def typIsConcrete (ty : Typ) : Bool := (Reveal.typTypeVars ty).isEmpty

/-- The type without `&`, `Box` and the other decorations, at every level. -/
partial def eraseDecor : Typ → Typ
  | .Decorated _ ty => eraseDecor ty
  | .Tuple a b => .Tuple (eraseDecor a) (eraseDecor b)
  | .Array t n => .Array (eraseDecor t) n
  | .SpecFn ps r => .SpecFn (ps.map eraseDecor) (eraseDecor r)
  | .Struct n ps => .Struct n (ps.map eraseDecor)
  | ty => ty

/-- An impl of a trait method: its name and the trait's type arguments there. -/
structure Impl where
  name : Ident
  typArgs : List Typ

private def declTraitImpl? : Decl → Option (Ident × Impl)
  | .specFn f => f.traitImplMethod?.map (·, ⟨f.name, f.traitImplTypArgs⟩)
  | .execFn f => f.traitImplMethod?.map (·, ⟨f.name, f.traitImplTypArgs⟩)
  | _ => none

/-- All `(method, impl)` pairs in the program, including inside
    `mutualBlock`s. -/
private partial def collectTraitImpls : List Decl → List (Ident × Impl)
  | [] => []
  | .mutualBlock ds :: rest => collectTraitImpls ds ++ collectTraitImpls rest
  | d :: rest => (declTraitImpl? d).toList ++ collectTraitImpls rest

/-- The impls of each trait method (by Boole name).  A repeated copy of the
    same impl counts once (Verus can split a program across several JSON files,
    so an impl may appear more than once). -/
def buildTraitImplMap (decls : List Decl) : Std.HashMap String (List Impl) :=
  (collectTraitImpls decls).foldl (init := {}) fun m (method, impl) =>
    let key := identToBoole method
    let impls := m.getD key []
    if impls.any (fun i => identToBoole i.name == identToBoole impl.name) then m
    else m.insert key (impls ++ [impl])

/-- The one item whose trait type arguments are `want`.  `&T` and `T` are
    tried as written first (both can have an impl), then as one type. -/
def selectByTypArgs {α : Type} (items : List α) (typArgs : α → List Typ) (want : List Typ) :
    Option α :=
  let same (norm : Typ → Typ) (a b : List Typ) : Bool :=
    let n := min a.length b.length
    n != 0 && (a.take n).map norm == (b.take n).map norm
  let pick (norm : Typ → Typ) : Option α :=
    match items.filter (fun i => same norm (typArgs i) want) with
    | [i] => some i
    | _ => none
  pick id <|> pick eraseDecor

/-- The impl a call means, as Verus resolves it: the one whose trait type
    arguments are the call's.  A clause that an impl inherits from its trait
    carries no type arguments; there the impl's own (`ctx`) decide.  Failing
    both, the only impl in the program. -/
def selectImpl (impls : List Impl) (ctx typs : List Typ) : Option Ident :=
  (selectByTypArgs impls (·.typArgs) typs <|> selectByTypArgs impls (·.typArgs) ctx).map (·.name)
    <|> (match impls with | [i] => some i.name | _ => none)

/-- Bottom-up rewrite of every subexpression by `post`. -/
partial def mapExp (post : Exp → Exp) : Exp → Exp
  | .Const c ty => post (.Const c ty)
  | .Var v => post (.Var v)
  | .Call fn typs exps => post (.Call fn typs (exps.map (mapExp post)))
  | .CallLambda body args => post (.CallLambda (mapExp post body) (args.map (mapExp post)))
  | .StructCtor n fields => post (.StructCtor n (fields.map fun (f, e) => (f, mapExp post e)))
  | .EnumCtor n v fields => post (.EnumCtor n v (fields.map fun (f, e) => (f, mapExp post e)))
  | .TupleCtor n data => post (.TupleCtor n (data.map (mapExp post)))
  | .Unary op e => post (.Unary op (mapExp post e))
  | .Binary op a b => post (.Binary op (mapExp post a) (mapExp post b))
  | .If c t f => post (.If (mapExp post c) (mapExp post t) (mapExp post f))
  | .Bind bind body =>
    let bind := match bind with
      | .Let v ty rhs => .Let v ty (mapExp post rhs)
      | .Quant q vars trigs => .Quant q vars (trigs.map (·.map (mapExp post)))
      | .Lambda vars => .Lambda vars
      | .Choose vars pred => .Choose vars (mapExp post pred)
    post (.Bind bind (mapExp post body))
  | .ArrayLiteral elems => post (.ArrayLiteral (elems.map (mapExp post)))
  | .MatchBlock (scrut, pat) body => post (.MatchBlock (mapExp post scrut, pat) (mapExp post body))

/-- The trait-call redirection, as a `mapExp` post-function. -/
private def resolveCall (m : Std.HashMap String (List Impl)) (ctx : List Typ) : Exp → Exp
  | .Call (.Fun name) typs exps =>
    match (m.get? (identToBoole name)).bind
        (if typs.all typIsConcrete then (selectImpl · ctx typs) else fun _ => none) with
    | some impl => .Call (.Fun impl) typs exps
    | none => .Call (.Fun name) typs exps
  | e => e

partial def rewriteExp (m : Std.HashMap String (List Impl)) (ctx : List Typ := []) : Exp → Exp :=
  mapExp (resolveCall m ctx)

/-- `rewriteStm`/`mapStm`: an expression rewrite lifted over the expressions inside a statement. -/
partial def mapStm (rewriteExp : Exp → Exp) : Stm → Stm
  | .Call fn typArgs args => .Call fn typArgs (args.map rewriteExp)
  | .Assert e => .Assert (rewriteExp e)
  | .AssertBitVector reqs enss =>
    .AssertBitVector (reqs.map rewriteExp) (enss.map rewriteExp)
  | .AssertQuery mode body => .AssertQuery mode (mapStm rewriteExp body)
  | .AssertCompute e => .AssertCompute (rewriteExp e)
  | .AssertLean e => .AssertLean (rewriteExp e)
  | .Assume e => .Assume (rewriteExp e)
  | .Assign lhs lhsTy rhs lhsIsInit => .Assign lhs lhsTy (rewriteExp rhs) lhsIsInit
  | .DeadEnd s => .DeadEnd (mapStm rewriteExp s)
  | .Return e? => .Return (e?.map rewriteExp)
  | .BreakOrContinue label isBreak => .BreakOrContinue label isBreak
  | .If cond b1 b2 => .If (rewriteExp cond) (mapStm rewriteExp b1) (b2.map (mapStm rewriteExp))
  | .Loop isFor label cond body invs decrease =>
    let cond := cond.map fun (s, e) => (mapStm rewriteExp s, rewriteExp e)
    let invs := invs.map fun inv => { inv with body := rewriteExp inv.body }
    .Loop isFor label cond (mapStm rewriteExp body) invs (decrease.map rewriteExp)
  | .OpenInvariant s => .OpenInvariant (mapStm rewriteExp s)
  | .ClosureInner s => .ClosureInner (mapStm rewriteExp s)
  | .Block stms => .Block (stms.map (mapStm rewriteExp))
  | .Reveal fn fuel => .Reveal fn fuel

/-- An expression rewrite lifted over every expression a decl holds
    (body, spec clauses, recommends, decreases). -/
partial def mapDecl (rewriteExp : Exp → Exp) : Decl → Decl
  | .specFn f => .specFn { f with
      body := f.body.map rewriteExp
      decreases := f.decreases.map (mapStm rewriteExp)
      recommends := f.recommends.map rewriteExp }
  | .proofFn f => .proofFn { f with
      requires := f.requires.map rewriteExp
      ensures := f.ensures.map rewriteExp
      body := f.body.map (mapStm rewriteExp)
      decreases := f.decreases.map (mapStm rewriteExp) }
  | .execFn f => .execFn { f with
      requires := f.requires.map rewriteExp
      ensures := f.ensures.map rewriteExp
      body := mapStm rewriteExp f.body
      decreases := f.decreases.map (mapStm rewriteExp) }
  | .func f => .func { f with
      reqs := f.reqs.map rewriteExp
      postCondition := f.postCondition.map rewriteExp }
  | .mutualBlock ds => .mutualBlock (ds.map (mapDecl rewriteExp))
  | d => d

/-- Point every spec-level call to an abstract trait method, where the call's
    type arguments are concrete, at the impl for those types. -/
partial def resolveTraitSpecCalls (decls : List Decl) : List Decl :=
  let m := buildTraitImplMap decls
  let rec go : Decl → Decl
    | .mutualBlock ds => .mutualBlock (ds.map go)
    | d =>
      let ctx := match d with
        | .specFn f => f.traitImplTypArgs
        | .execFn f => f.traitImplTypArgs
        | _ => []
      mapDecl (rewriteExp m ctx) d
  if m.isEmpty then decls else decls.map go

end VerusLean.Boole.TraitResolve
