/-
  Boole.Choose: a `choose` inside the body of a spec function.

  Boole has no `choose` expression, but it declares a function by one:
  `function f(args) : T := choose v : T :: pred;`.  A `choose` that is only a
  part of a body becomes such a function over the parameters of the spec
  function, and the body calls it.
-/
import VerusLean.VLIR.Defs
import VerusLean.VLIR.Boole.Normalize

namespace VerusLean.Boole.Choose

open VerusLean
open VerusLean.Boole.Normalize

private partial def stripBox : Exp → Exp
  | .Unary (.Box _) e | .Unary (.Unbox _) e => stripBox e
  | e => e

/-- The body of `f` with each `choose|v| pred` over its parameters replaced by
    a call; the state collects the functions that are called.  `lets` are the
    enclosing `let`s: the predicate may use them, and takes them along. -/
private partial def hoist (f : SpecFn) (lets : List (String × Typ × Exp)) :
    Exp → StateM (List SpecFn) Exp
  | .Call fn typs args => return .Call fn typs (← args.mapM (hoist f lets))
  | .CallLambda body args =>
    return .CallLambda (← hoist f lets body) (← args.mapM (hoist f lets))
  | .StructCtor n fields =>
    return .StructCtor n (← fields.mapM fun (x, e) => return (x, ← hoist f lets e))
  | .EnumCtor n v fields =>
    return .EnumCtor n v (← fields.mapM fun (x, e) => return (x, ← hoist f lets e))
  | .TupleCtor n data => return .TupleCtor n (← data.mapM (hoist f lets))
  | .Unary op e => return .Unary op (← hoist f lets e)
  | .Binary op a b => return .Binary op (← hoist f lets a) (← hoist f lets b)
  | .If c t e => return .If (← hoist f lets c) (← hoist f lets t) (← hoist f lets e)
  | e@(.Bind (.Choose [(v, ty)] pred) body) => do
    let params := f.inputs.map (·.1)
    let isV := match stripBox body with | .Var x => x == v | _ => false
    -- the `let`s the predicate needs, and all it refers to with them
    let (needed, refs) := lets.foldr (init := ([], expVarRefs pred)) fun (x, xTy, rhs) (acc, refs) =>
      if refs.contains x then ((x, xTy, rhs) :: acc, refs ++ expVarRefs rhs) else (acc, refs)
    -- a predicate over anything but the parameters stays where it is
    if isV && refs.all (fun x => x == v || params.contains x || needed.any (·.1 == x)) then
      let n := (← get).length
      let name := f.name.appendAfter (if n == 0 then "_choose" else s!"_choose{n + 1}")
      let pred := needed.foldr (fun (x, xTy, rhs) acc => .Bind (.Let x xTy rhs) acc) pred
      modify (· ++ [{ name, inputs := f.inputs, returnType := ty, decreases := none,
                      body := some (.Bind (.Choose [(v, ty)] pred) body),
                      recommends := f.recommends }])
      return .Call (.Fun name) [] (params.map .Var)
    else return e
  | .Bind (.Let v ty rhs) body => do
    let rhs ← hoist f lets rhs
    return .Bind (.Let v ty rhs) (← hoist f (lets ++ [(v, ty, rhs)]) body)
  | .Bind b body => return .Bind b (← hoist f lets body)
  | .ArrayLiteral elems => return .ArrayLiteral (← elems.mapM (hoist f lets))
  | .MatchBlock (s, p) body => return .MatchBlock (← hoist f lets s, p) (← hoist f lets body)
  | e => return e

/-- The functions made for `f`, and `f` calling them. -/
private def hoistSpecFn (f : SpecFn) : List SpecFn × SpecFn :=
  match f.body with
  -- a body that is a `choose` as a whole is declared as it is (`specFnToBoole`)
  | some (.Bind (.Choose _ _) _) | none => ([], f)
  | some body =>
    let (body, fns) := (hoist f [] body).run []
    (fns, { f with body := some body })

/-- Every `choose` inside the body of a spec function as a function of its own. -/
def hoistChoose (decls : List Decl) : List Decl := Id.run do
  let results := decls.map fun
    | .specFn f => let (fns, f) := hoistSpecFn f; (fns, Decl.specFn f)
    | d => ([], d)
  let made := results.filterMap fun
    | (fns@(_ :: _), .specFn f) => some (f.name, fns)
    | _ => none
  -- The new functions go before the first declaration of the name: an export can hold
  -- a copy without a body first, and the copy with the body is emitted in its place.
  let mut out : Array Decl := #[]
  let mut placed : List Ident := []
  for (_, d) in results do
    if let .specFn f := d then
      if !placed.contains f.name then
        placed := f.name :: placed
        out := out ++ ((made.filter (·.1 == f.name)).flatMap (·.2)).map Decl.specFn
    out := out.push d
  return out.toList

end VerusLean.Boole.Choose
