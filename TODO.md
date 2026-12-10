# Boole backend: status and open items

Last updated 2026-12-05.

## Status

`dalek/rust_to_boole.sh` takes dalek-lite's `Scalar::sum_of_slice` from Rust to a checked
Lean file of Strata-Boole, `StrataBooleTest/dalek_sum_of_slice.lean`.

This branch builds against Strata-Boole's current `main` line (Lean 4.35). The `boole`
branch is the one that pairs with Strata-Boole's `demo/dalek-sum-of-slice` (Lean 4.31).

- Boole program: 80 lines. `u8` is `bv8`, Verus `nat` is Boole's native `nat`, and the
  contract of `sum_of_slice` has the same clauses as the Verus source.
- cvc5: 35/35 obligations, with symbolic execution as the VC generator and a limit of 60 s
  per check. With Strata's default generator cvc5 times out on one loop invariant
  (strata-org/Strata#1512).
- Lean: the contract of `sum_of_slice` is proved against Core's Hoare logic in
  Strata-Boole, `StrataBooleTest/HoareLogic/dalek_lift.lean`. That file imports the
  generated program, so cvc5 and the Lean proof check the same one. The proof is written by
  hand, not generated.
- `tests/check_working_tests.sh` on Verus `0.2026.11.02`: 69 passed, 12 skipped (2 Strata
  gaps, 10 solver unknown), 1 failed. The failure is `crypto_noref.rs`: Rust 1.99 expands
  `vec![a, b]` through functions of the standard library that are not translated yet.

## Where the output differs from the Verus source

Each of these is a flag the demo passes. None is on by default.

- `--only f`: every other exec and proof function keeps its contract and loses its body.
  Core takes a procedure without a body as trusted: nothing is checked for it, and a call
  gives its outputs arbitrary values that satisfy its `ensures`. For a callee that is
  modular verification. For a lemma it means assumed, not proved; the procedures without a
  body in the output show which.
- `--drop-proof-hints`: proof blocks are removed. A lemma with no parameters and no
  `requires` keeps its `ensures` as axioms.
- `--values-invariants`: an invariant `f(a) == f(b)`, with `f` a `mod` reduction, is
  strengthened to `a == b`. Sound, but a heuristic: it may not verify elsewhere.
- `--index-by-prefix`: a spec function recursing on `subrange(s, 0, len - 1)` gets a
  prefix-length parameter, and the `=~=` hints that existed for it are dropped.
- `--literal-consts-as-axioms`: `Scalar::ZERO` becomes a constant with a length axiom and
  an element axiom. Only a uniform array has been exercised.
- `--total-select`: reads of `[T; N]` are total. This is a patch, see the first open
  item.
- `--short-names`: names only.

Without any flag, the translator states two Rust typing facts that Boole's types cannot
carry. `length == N` for a `[T; N]` value is emitted only when the program applies a
checked operation to such a value or takes its length (`sum_of_slice` does neither).
`length <= usize::MAX` for a slice or `Vec` parameter is always assumed.

Also: the unfolding axiom of a recursive spec function is guarded by its `recommends`,
and a recursive spec function has a `decreases` only if its defining module was exported.

All of the above is verified on `sum_of_slice` only.

## Open

1. **`--total-select` is a patch.** In Verus a spec read (`Seq::index`) is total, an
   exec read (`array_index_get`) is checked, and both return the same element. The
   translator cannot follow that yet, because Strata does not relate `Sequence.select`
   and `Sequence.select!`: even in bounds, `select(s, i) == select!(s, i)` is not
   provable, so a fact stated with one read does not apply to the other. Tried on the
   local branch `wip/reads-by-mode`: `sum_of_slice` drops to 36/39. Needs a Strata fix
   first. Until then the translator uses one kind of read per sequence, which is too
   strict for spec code by default and too lax for exec reads of `[T; N]` under the flag.
2. Report what `--only` stubbed, or split it into separate choices for callees and lemmas.
3. `=~=` on sets and maps lowers to `==`. Whether to change this depends on how Strata
   ends up encoding them (native theories make `=~=` and `==` coincide).
4. The order of datatype declarations varies between runs for files with several
   datatypes (`matching`, `guide/datatypes`). Cause not yet found.
5. A lexicographic `decreases` keeps only its first term, and the `when` condition of a
   `decreases` becomes a `requires`. Strata checks both, so `syntax_attr` has three
   expected failures (`tests/lib/boole_verify.sh`).

## Lesson

A pass count means nothing if the entry function was emitted without its body. This
happened once (an "81/81" that was vacuous). `rust_to_boole.sh` refuses to continue if the
entry procedure is missing or has no body.
