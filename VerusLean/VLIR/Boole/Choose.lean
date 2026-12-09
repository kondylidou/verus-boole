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
    a call; the state collects the functions that are called. -/
private partial def hoist (f : SpecFn) : Exp → StateM (List SpecFn) Exp
  | .Call fn typs args => return .Call fn typs (← args.mapM (hoist f))
  | .CallLambda body args => return .CallLambda (← hoist f body) (← args.mapM (hoist f))
  | .StructCtor n fields =>
    return .StructCtor n (← fields.mapM fun (x, e) => return (x, ← hoist f e))
  | .EnumCtor n v fields =>
    return .EnumCtor n v (← fields.mapM fun (x, e) => return (x, ← hoist f e))
  | .TupleCtor n data => return .TupleCtor n (← data.mapM (hoist f))
  | .Unary op e => return .Unary op (← hoist f e)
  | .Binary op a b => return .Binary op (← hoist f a) (← hoist f b)
  | .If c t e => return .If (← hoist f c) (← hoist f t) (← hoist f e)
  | e@(.Bind (.Choose [(v, ty)] pred) body) => do
    let params := f.inputs.map (·.1)
    let isV := match stripBox body with | .Var x => x == v | _ => false
    -- a predicate over anything but the parameters stays where it is
    if isV && (expVarRefs pred).all (fun x => x == v || params.contains x) then
      let n := (← get).length
      let name := f.name.appendAfter (if n == 0 then "_choose" else s!"_choose{n + 1}")
      modify (· ++ [{ name, inputs := f.inputs, returnType := ty, decreases := none,
                      body := some e, recommends := f.recommends }])
      return .Call (.Fun name) [] (params.map .Var)
    else return e
  | .Bind (.Let v ty rhs) body => return .Bind (.Let v ty (← hoist f rhs)) (← hoist f body)
  | .Bind b body => return .Bind b (← hoist f body)
  | .ArrayLiteral elems => return .ArrayLiteral (← elems.mapM (hoist f))
  | .MatchBlock (s, p) body => return .MatchBlock (← hoist f s, p) (← hoist f body)
  | e => return e

private def hoistSpecFn (f : SpecFn) : List Decl :=
  match f.body with
  -- a body that is a `choose` as a whole is declared as it is (`specFnToBoole`)
  | some (.Bind (.Choose _ _) _) | none => [.specFn f]
  | some body =>
    let (body, fns) := (hoist f body).run []
    fns.map .specFn ++ [.specFn { f with body := some body }]

/-- Every `choose` inside the body of a spec function as a function of its own. -/
def hoistChoose (decls : List Decl) : List Decl :=
  decls.flatMap fun
    | .specFn f => hoistSpecFn f
    | d => [d]

end VerusLean.Boole.Choose
