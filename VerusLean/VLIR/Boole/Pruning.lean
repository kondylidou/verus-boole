/-
  Boole.Pruning — Drop unreferenced Verus-synthesised impl accessors.

  Verus emits one `->`-accessor spec fn per field per variant
  (`impl&%N::arrow_*`) eagerly for every enum in scope. Most go unused
  in any given test, but we'd translate them all without this pass —
  producing long stretches of never-called `Impl__N_arrow_*` decls that
  bloat the emitted Boole source and slow Strata's verification pass.

  `pruneUnreferencedImpls` keeps an impl accessor only if it's
  transitively reachable from a non-impl decl. Modelled after the boogie
  branch's `pruneUnreferencedSyntheticHelpers` but operating on VLIR
  `Decl`s rather than Core ones.

  Pure: no `BuildM`, no BooleDDM emission. Just a reachability closure
  over `Decl`/`Exp`/`Stm`.
-/
import VerusLean.VLIR.Defs
import VerusLean.VLIR.Boole.Names

namespace VerusLean.Boole.Pruning

open VerusLean
open VerusLean.Boole.Names

/-- Identify the name prefix Verus uses for auto-generated impl-block
    accessor spec fns. Matches after `identToBoole` sanitisation, which
    preserves `Impl__N_` / `impl__N_` segments. -/
def isSyntheticImplName (s : String) : Bool :=
  s.startsWith "Impl__" || s.startsWith "impl__"

def declIsSyntheticImpl : Decl → Bool
  | .specFn f => isSyntheticImplName (identToBoole f.name)
  | _ => false

def declName? : Decl → Option String
  | .specFn f => some (identToBoole f.name)
  | .proofFn f => some (identToBoole f.name)
  | .execFn f => some (identToBoole f.name)
  | .func f => some (identToBoole f.name)
  | .struct _ | .enum _ | .assertion _ | .mutualBlock _ => none

partial def expCallRefs : Exp → List String
  | .Call fn _ args =>
    let here := identToBoole (CallFun.name fn)
    let rest := args.flatMap expCallRefs
    here :: rest
  | .CallLambda body args =>
    expCallRefs body ++ args.flatMap expCallRefs
  | .StructCtor _ fields => fields.flatMap (fun (_, e) => expCallRefs e)
  | .EnumCtor _ _ fields => fields.flatMap (fun (_, e) => expCallRefs e)
  | .TupleCtor _ data => data.flatMap expCallRefs
  | .Unary _ e => expCallRefs e
  | .Binary _ a b => expCallRefs a ++ expCallRefs b
  | .If c t f => expCallRefs c ++ expCallRefs t ++ expCallRefs f
  | .Bind bind body =>
    let bindRefs := match bind with
      | .Let _ _ rhs => expCallRefs rhs
      | .Quant _ _ trigs => trigs.flatMap (fun g => g.flatMap expCallRefs)
      | .Lambda _ => []
      | .Choose _ pred => expCallRefs pred
    bindRefs ++ expCallRefs body
  | .ArrayLiteral elems => elems.flatMap expCallRefs
  | .MatchBlock (scrut, _) body => expCallRefs scrut ++ expCallRefs body
  | .Const _ _ | .Var _ => []

partial def stmCallRefs : Stm → List String
  | .Call fn _ args => identToBoole fn :: args.flatMap expCallRefs
  | .Assert e | .AssertCompute e | .AssertLean e | .Assume e => expCallRefs e
  | .AssertBitVector reqs enss =>
    reqs.flatMap expCallRefs ++ enss.flatMap expCallRefs
  | .AssertQuery _ body => stmCallRefs body
  | .Assign _ _ e _ => expCallRefs e
  | .DeadEnd s | .OpenInvariant s | .ClosureInner s => stmCallRefs s
  | .Return e? => (e?.map expCallRefs).getD []
  | .BreakOrContinue _ _ | .Reveal .. => []
  | .If cond b1 b2 =>
    expCallRefs cond ++ stmCallRefs b1 ++ (b2.map stmCallRefs).getD []
  | .Loop _ _ cond body invs decrease =>
    let condRefs := match cond with
      | some (s, e) => stmCallRefs s ++ expCallRefs e
      | none => []
    condRefs ++ stmCallRefs body ++ invs.flatMap (fun inv => expCallRefs inv.body) ++
      decrease.flatMap expCallRefs
  | .Block stms => stms.flatMap stmCallRefs

partial def declRefs : Decl → List String
  | .assertion a => expCallRefs a.body
  | .specFn f =>
    -- `recommends` lower to `requires`, so their callees count as references.
    (f.body.map expCallRefs).getD [] ++ f.recommends.flatMap expCallRefs
  | .proofFn f =>
    f.requires.flatMap expCallRefs ++ f.ensures.flatMap expCallRefs ++
      (f.body.map stmCallRefs).getD []
  | .execFn f =>
    f.requires.flatMap expCallRefs ++ f.ensures.flatMap expCallRefs ++
      stmCallRefs f.body
  | .func f =>
    f.reqs.flatMap expCallRefs ++ f.postCondition.flatMap expCallRefs
  | .struct _ | .enum _ => []
  | .mutualBlock ds => ds.flatMap declRefs

/-- Fixed-point closure: starting from `seed` impl-names, repeatedly add
    impl-names referenced by kept impl decls until the frontier stabilises. -/
partial def closeImplRefs (implDecls : List Decl)
    (seed : List String) : List String :=
  let rec loop (fuel : Nat) (keep : List String) : List String :=
    match fuel with
    | 0 => keep
    | fuel + 1 =>
      let kept := implDecls.filter (fun d =>
        match declName? d with
        | some n => keep.contains n
        | none => false)
      let next := (keep ++ (kept.flatMap declRefs).filter isSyntheticImplName).eraseDups
      if next.length == keep.length then keep else loop fuel next
  loop (implDecls.length + 1) seed.eraseDups

/-- Drop synthetic impl-block accessor spec fns that no user-level decl
    transitively references. Non-synthetic decls (struct/enum/proofFn/
    execFn/user spec fns/mutualBlocks) are retained unchanged. -/
def pruneUnreferencedImpls (decls : List Decl) : List Decl :=
  let (helpers, others) := decls.partition declIsSyntheticImpl
  let seed := (others.flatMap declRefs).filter isSyntheticImplName
  let kept := closeImplRefs helpers seed
  decls.filter (fun d =>
    if declIsSyntheticImpl d then
      match declName? d with
      | some n => kept.contains n
      | none => true
    else true)


/-! ## Entry-point pruning (`--only`) -/

/-- True iff `name` designates the Boole decl name `n`: exact match, or `n`
    ends with `_name` (so `sum_of_slice` selects `Scalar_sum_of_slice`). -/
def entryMatches (name n : String) : Bool :=
  n == name || n.endsWith ("_" ++ name)

/-- Keep only the declarations transitively reachable (through calls in bodies
    and contracts) from the named entry functions.  Type declarations
    (`struct`/`enum`) are always kept; module-level `assertion`s are dropped.
    A `mutualBlock` is kept iff one of its members is reachable. -/
partial def pruneToEntries (entries : List String) (decls : List Decl) : List Decl :=
  if entries.isEmpty then decls else
  let named := decls.filter (fun d => (declName? d).isSome)
  let seed := named.filterMap (fun d =>
    match declName? d with
    | some n => if entries.any (fun e => entryMatches e n) then some n else none
    | none => none)
  let rec loop (fuel : Nat) (keep : List String) : List String :=
    match fuel with
    | 0 => keep
    | fuel + 1 =>
      let kept := decls.filter (fun d =>
        match d with
        | .mutualBlock ds => ds.any (fun m => (declName? m).any keep.contains)
        | _ => (declName? d).any keep.contains)
      let next := (keep ++ kept.flatMap declRefs).eraseDups
      if next.length == keep.length then keep else loop fuel next
  let keep := loop (decls.length + 1) seed.eraseDups
  let declared := decls.filterMap declName?
  decls.filter (fun d =>
    match d with
    | .struct _ | .enum _ => true
    -- an assertion stays when it refers to a kept declaration and to nothing dropped
    | .assertion a =>
      let refs := expCallRefs a.body
      refs.any keep.contains && refs.all (fun r => !declared.contains r || keep.contains r)
    | .mutualBlock ds => ds.any (fun m => (declName? m).any keep.contains)
    | _ => (declName? d).any keep.contains)


/-- With `--only`, every reachable exec or proof function other than the entry
    points is emitted as a contract stub: its body is dropped (`Block []` /
    `none`), which `Translate` emits as a procedure without a body, so callers
    use the callee's `requires`/`ensures` only; the callee is verified separately.
    Spec functions keep their bodies: they are definitions. -/
def stubNonEntries (entries : List String) (decls : List Decl) : List Decl :=
  if entries.isEmpty then decls else
  let isEntry (d : Decl) : Bool :=
    (declName? d).any (fun n => entries.any (fun e => entryMatches e n))
  let rec go : Decl → Decl
    | .execFn f => if isEntry (.execFn f) then .execFn f else .execFn { f with body := .Block [], decreases := [], locals := [] }
    | .proofFn f => if isEntry (.proofFn f) then .proofFn f else .proofFn { f with body := none, decreases := [], locals := [] }
    | .mutualBlock ds => .mutualBlock (ds.map go)
    | d => d
  decls.map go

/-! ## Declaration order -/

/-- The datatypes a type names. -/
partial def typRefs : Typ → List String
  | .Tuple a b => typRefs a ++ typRefs b
  | .Array t _ => typRefs t
  | .SpecFn ps r => ps.flatMap typRefs ++ typRefs r
  | .Decorated _ t => typRefs t
  | .Struct n ps | .Enum n ps => datatypeNameOf n :: ps.flatMap typRefs
  | _ => []

private partial def visitDecl (decls : Array Decl) (deps : Array (List Nat)) (i : Nat) :
    StateM (Std.HashSet Nat × Array Decl) Unit := do
  if (← get).1.contains i then return
  modify fun (seen, out) => (seen.insert i, out)
  for j in deps[i]! do visitDecl decls deps j
  modify fun (seen, out) => (seen, out.push decls[i]!)

/-- The declarations in an order Boole accepts: the types, then the functions
    and axioms, each after what it refers to, then the procedures.  The given
    order is kept wherever these rules leave a choice. -/
def orderDecls (decls : List Decl) : List Decl :=
  let arr := decls.toArray
  let isType : Decl → Bool
    | .struct _ | .enum _ => true
    | _ => false
  let isProc : Decl → Bool
    | .execFn _ | .proofFn _ => true
    | .mutualBlock ds => ds.any fun | .execFn _ | .proofFn _ => true | _ => false
    | _ => false
  let names : Decl → List String
    | .struct s => [datatypeNameOf s.name]
    | .enum e => [datatypeNameOf e.name]
    | .mutualBlock ds => ds.filterMap declName?
    | d => (declName? d).toList
  let refs : Decl → List String
    | .struct s => s.fields.flatMap (typRefs ·.2)
    | .enum e => e.fields.flatMap fun
      | .labeled _ data => data.flatMap (typRefs ·.2)
      | .tuple _ ts => ts.flatMap typRefs
    | d => declRefs d
  -- Types and functions are looked up apart: a type and a function can share a name.
  let owners (keep : Decl → Bool) : Std.HashMap String (List Nat) :=
    arr.zipIdx.foldl (init := {}) fun m (d, i) =>
      if keep d then (names d).foldl (fun m n => m.insert n (m.getD n [] ++ [i])) m else m
  let typeOwners := owners isType
  let fnOwners := owners fun d => !isType d && !isProc d
  let deps := arr.map fun d =>
    if isProc d then []
    else (refs d).flatMap ((if isType d then typeOwners else fnOwners).getD · [])
  let idx (keep : Decl → Bool) := (arr.zipIdx.filter (keep ·.1)).toList.map (·.2)
  let order := idx isType ++ idx (fun d => !isType d && !isProc d) ++ idx isProc
  ((order.forM (visitDecl arr deps)).run ({}, #[])).2.2.toList

/-- Identify vstd spec fns that came in as uninterpreted (`spec_axioms: null`
    in the JSON) — these are kept after parsing because exec wrappers can
    name them in their `ensures` clauses (e.g. `Slice_spec_slice_len` is
    referenced from `Slice_len`'s ensures, lowered from
    `vstd::slice::spec_slice_len`). Ones that nothing else references should
    still be dropped so they don't leak declarations like
    `Pervasive_exec_invariant` that mention vstd-private types
    (`Pervasive_ExecIter`) we don't translate. -/
def declIsVstdUninterpretedSpec : Decl → Bool
  | .specFn f =>
    f.body.isNone &&
      (let h := Ident.head f.name; h == "Vstd" || h == "vstd")
  | _ => false

/-- `Pervasive_*` helpers (e.g. `Pervasive_arbitrary`,
    `Pervasive_exec_invariant`, `Pervasive_ghost_*`) are auto-synthesized
    by Verus into for-loop measure/invariant clauses.  The translator's
    for-loop recovery strips those clauses from the emitted Boole — but the
    references survive in the IR long enough for `declRefs` to see them.
    Drop their declarations unconditionally so we don't leak dangling
    references to vstd-private types like `Pervasive_ExecIter`. -/
private def isPervasiveScaffoldingBooleName (n : String) : Bool :=
  n.startsWith "Pervasive_"

/-- Higher-order / polymorphic Seq builtins whose vstd spec-fn *declaration*
    is never the right source in the emitted Boole, so it's dropped here
    unconditionally:
      * `Seq_lib_map` / `Seq_lib_map_values` — calls are replaced by
        `emitSeqMapDecls` synthesis, or (on the non-primitive fallback) by the
        on-demand `Seq_lib_*` SupportDecl;
      * `Seq_lib_filter` / `Seq_lib_sort_by` / `Seq_new` / `Seq_lib_to_set` —
        calls route to the on-demand SupportDecl via `mkFallback`;
      * `Seq_subrange` — lowered to Strata's built-in `Sequence.subrange`.
    Keeping the vstd declaration would re-introduce the unused-polymorphic
    type-var encoding error (`Unimplemented encoding for type var`) the
    SupportDecl migration exists to avoid. -/
private def isSeqBuiltinHandledElsewhere (n : String) : Bool :=
  n ∈ ["Seq_lib_map", "Seq_lib_map_values", "Seq_lib_filter",
       "Seq_lib_sort_by", "Seq_new", "Seq_lib_to_set", "Set_finite",
       "Seq_subrange"]

/-- A vstd spec fn whose calls are all inlined at the call site by
    `expToBoole` (matched by `isPureBooleBuiltinCallName`).  Examples:
    `view`, `Seq.len`, `Vec.len`, `Vec.index`, `cloned`, `Box::new`,
    `Array::array_as_slice`, `Slice::into_vec`, `Clone::clone`,
    `Array::array_index_get`, `Array::array_fill_for_copy_types`.

    Keeping declarations for these would leak return/input type references
    to vstd-private types like `View_V` that we don't translate, since the
    declarations are never actually used in the emitted Boole. -/
def declCallIsInlinedAtCallSite : Decl → Bool
  | .specFn f =>
    isViewName f.name || isSeqLenSpecName f.name || isVecLenSpecName f.name ||
      isVecLenExecName f.name || isVecIndexSpecName f.name ||
      isVecIndexExecName f.name || isClonedName f.name || isBoxNewName f.name ||
      isArrayAsSliceName f.name || isSliceIntoVecName f.name ||
      isCloneExecName f.name || isArrayIndexGetName f.name ||
      isArrayFillForCopyTypesName f.name
  | _ => false

/-- Drop vstd uninterpreted spec fns that no other decl references.  Verus
    pre-inlines autospec wrappers (e.g. `len%returns_clause_autospec`'s body
    `spec_slice_len(slice)` is already substituted into the exec ensures
    before export), so a single-pass reference scan over non-vstd-uninterpreted
    decls is sufficient — no transitive closure through specfn bodies needed.

    Two categories are dropped unconditionally even when they appear
    referenced:
      * `Pervasive_*` scaffolding helpers — their references live inside
        for-loop measure/invariant clauses that the translator strips.
      * Helpers whose calls are inlined at the call site (`view`, `Seq.len`,
        etc.) — their declarations are never actually used in the emitted
        Boole, but their type signatures would leak references to
        vstd-private associated types like `View_V`. -/
def pruneUnreferencedVstdSpecs (decls : List Decl) : List Decl :=
  let referenced :=
    (decls.filter (fun d => !declIsVstdUninterpretedSpec d)).flatMap declRefs
  let referencedSet := referenced.eraseDups
  decls.filter (fun d =>
    if declIsVstdUninterpretedSpec d then
      if declCallIsInlinedAtCallSite d then false
      else
        match declName? d with
        | some n =>
          if isPervasiveScaffoldingBooleName n then false
          else if isSeqBuiltinHandledElsewhere n then false
          else referencedSet.contains n
        | none => false
    else true)

/-- Abstract trait-method declarations (`kind = TraitMethodDecl`) parsed as
    bodiless exec fns, e.g. `core::ops::arith::Mul::mul`.  A call resolves to
    the concrete impl, so an unreferenced one only produces spec obligations
    over type variables, which the SMT encoding rejects. -/
def declIsBodilessTraitMethodDecl : Decl → Bool
  | .execFn f => f.isTraitMethodDecl && (match f.body with | .Block [] => true | _ => false)
  | _ => false

def pruneUnreferencedTraitMethodDecls (decls : List Decl) : List Decl :=
  let referenced :=
    ((decls.filter (fun d => !declIsBodilessTraitMethodDecl d)).flatMap declRefs).eraseDups
  decls.filter (fun d =>
    if declIsBodilessTraitMethodDecl d then
      match declName? d with
      | some n => referenced.contains n
      | none => true
    else true)

end VerusLean.Boole.Pruning
