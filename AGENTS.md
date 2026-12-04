# Working on the Liquid Shplait formalization

This is a Brown CSCI 1715 final project, written in Lean 4. The [README](README.md) gives the author's account of the two completed goals and the extensions left open. Start from the current branch when editing prose or slides. The README contains the author's own revisions.

## Read the proof in this order

1. **What does a good run mean?** In [Core.lean](LiquidShplait/Core.lean), read `run`, `Good`, then `vc_sound` and `function_sound`. The induction is on fuel for all commands and functions together. A recursive call gets a smaller fuel budget, so the induction hypothesis justifies using its contract.
2. **What does the checker ask for?** In [RecursiveVC.lean](LiquidShplait/RecursiveVC.lean), read the `.call` case of `vc`. The arguments must satisfy the callee's precondition, and the continuation must work for every result its postcondition allows. [RecursiveLogic.lean](LiquidShplait/RecursiveLogic.lean) defines what those formulas mean and how substitution works under a quantifier.
3. **Where do the two results meet?** `ValidBodies` says that every generated body formula holds. Core's `BodiesValid` expresses the semantic obligations for those bodies. `validBodies_toCore` proves the implication between them. Follow `entry_sound` to `recursive_function_sound` for the combined result. [Bridge and entry theorems](LiquidShplait/RecursiveVC.lean)

The combined theorem covers resolved, first-order recursive integer programs. For inputs meeting the precondition and valid generated formulas, every finite-fuel execution avoids a modeled runtime error. A return preserves the heap and satisfies the postcondition at the original arguments. Timeout is allowed. In [RecursiveExamples.lean](LiquidShplait/RecursiveExamples.lean), compare `loop_valid` with `loop_timeout` to see why soundness can hold for a function that never returns. `double_core_total` gives a separate termination proof for one function.

## Where to make a change

- For changes to evaluation or compilation, use `codeRun_correct` in [RecursiveSemantics.lean](LiquidShplait/RecursiveSemantics.lean) to check agreement between the integer interpreter and Core.
- For numeric name resolution or arity checks, see [RecursiveFrontend.lean](LiquidShplait/RecursiveFrontend.lean). [RecursiveExport.lean](LiquidShplait/RecursiveExport.lean) prints formulas for inspection. The proof assumes formula validity. Verifying the Racket front end and its solver connection remains open.
- The two deferred extensions are refined datatypes with total measures, and mutation with aliasing. The implementation fix for stale reads after a box write lives upstream in [shriram/liquid-shplait#1](https://github.com/shriram/liquid-shplait/pull/1). The source fragment proved here is pure.
- The editable, offline talk is [presentation-cartesian/index.html](presentation-cartesian/index.html). The GIF and MP4 beside it are previews. If a slide changes, edit the HTML first.

## Check a change

Use the version in [lean-toolchain](lean-toolchain). Run these commands from the repository root.

```sh
lake build
lake env lean --run Demo.lean
```

After changing a proof, run `python3 scripts/verify.py`. It performs a clean build, runs the demo, audits the declarations listed in [Audit.lean](Audit.lean), scans the Lean sources for proof admissions, and checks that a deliberate proof of `False` fails. The script writes [the verification summary](logs/verification.json) and source hashes. If you add a main theorem, include it in the axiom audit so the verification report covers it.
