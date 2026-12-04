# If a recursive function uses its own contract when we check its body, why is that reasoning sound?

When `double(n)` calls `double(n − 1)`, the checker lets the caller use the callee’s promised result. The proof has to explain why the callee keeps that promise. Every function body owes a proof, and every nested call runs with less fuel. Together these facts justify the rule, even for mutually recursive functions.

This CSCI 1715 project proves two results for the same resolved, first-order integer language. **Refinement soundness** says that a verified function called within its precondition avoids modeled errors and every return satisfies its postcondition. **Soundness of VC generation** says that proving the generated verification conditions (VCs) supplies the body obligations needed for refinement soundness.

## What must doubling prove?

The contract promises `2*n` for any integer input `n ≥ 0`. The Lean body corresponds to this pseudocode.

```text
double(n):
  if n ≤ 0:
    return 0
  let r = double(n − 1)
  return r + 2
```

In the first branch, `0 ≤ n` and `n ≤ 0` force `n = 0`, so returning zero keeps the promise. In the other branch we know `n > 0`. With readable names, the generator produces this obligation for the recursive call and the code that follows it.

```text
0 ≤ n − 1  ∧  (∀ r : Int, r = 2*(n − 1) → r + 2 = 2*n)
```

The first conjunct establishes that `n − 1` is a legal argument. The second checks the continuation, `return r + 2`. Pick any `r` satisfying the callee’s promise. Substitution leaves the arithmetic identity `2*(n − 1) + 2 = 2*n`. Why **every** `r`? A weaker contract could permit several results. If the caller picked one convenient value, its proof could fail on a different value the callee was entitled to return. [Generator](LiquidShplait/RecursiveVC.lean) · [Doubling body](LiquidShplait/RecursiveExamples.lean)

## Why the rule is sound

1. **From a formula to a command.** `vc_toCore` starts with a generated formula that holds at an input and a Core environment that agrees on its integer variables. It proves the semantic VC for the compiled command. At a call, the universal quantifier supplies Core’s obligation for the continuation.
2. **From one body to every callee.** `ValidBodies` requires each formula “precondition implies body VC” to hold at every input of every declared function. `validBodies_toCore` applies this implication at an entry satisfying its precondition, then uses `vc_toCore`. This establishes `BodiesValid` for the whole compiled table. Core IDs outside the signature have a false precondition. [Body and entry proofs](LiquidShplait/RecursiveVC.lean)
3. **From obligations to execution.** Fuel is a natural number bounding evaluation depth. Core’s `vc_sound` inducts on fuel for all commands and functions together. Zero fuel yields a timeout. At a call with fuel `k+1`, the callee runs with fuel `k`. The body obligation and the induction hypothesis justify its contract at that smaller budget. A timeout propagates. On a return, the actual value satisfies the contract, so the universal continuation obligation applies. The continuation also runs with fuel `k`, allowing a second use of the induction hypothesis. [Evaluator and fuel induction](LiquidShplait/Core.lean)

`recursive_function_sound` puts these steps together through `entry_sound`. For a declared function and inputs satisfying its precondition, it applies `(valid f ρ) pre` to obtain the entry’s VC. At **every** fuel budget, the run avoids errors. If it returns, the heap equals the entry heap and the result satisfies the postcondition at the **original arguments**. A timeout supplies no return value. [Function-entry theorem](LiquidShplait/RecursiveVC.lean)

## Does doubling return? Could it return 7 on input 4?

`double_valid` proves the generated body formulas by arithmetic. `double_sound` then proves that every return on a nonnegative input equals `2*n`. Termination takes a separate induction on the natural input. `double_core_total` transfers that proof to Core execution. For every natural `n` and heap `h`, fuel `2*n+2` yields exactly `.done h (.int (2*n))`. Thus the body on input 4 returns 8 at fuel 10. [Doubling proofs](LiquidShplait/RecursiveExamples.lean) · [Interpreter correspondence](LiquidShplait/RecursiveSemantics.lean)

Now call `double(4)`, return its result directly, and claim the answer is 7. The generated VC is `0 ≤ 4 ∧ (∀ r : Int, r = 2*4 → r = 7)`. Its first conjunct is true. In the second, choose `r = 8`. The premise is true and the conclusion is `8 = 7`. This counterexample is the proof of `wrongRecursiveResult_rejected`. [Rejected claim](LiquidShplait/RecursiveExamples.lean) · [Six-slide presentation](presentation-cartesian/index.html)

## Language boundary and assumptions

The theorem starts from **resolved syntax**. Functions have numeric IDs in a finite signature and fixed arities. Arguments, locals, and results are integers. Bodies use return, let, branches, and first-order calls, including self- and mutual recursion. Terms support literals, variables, addition, subtraction, and scaling by constants. Guards and contracts are quantifier-free Boolean combinations of equality and order tests. Generated formulas can quantify over integer call results. [Source syntax](LiquidShplait/RecursiveVC.lean) · [Logic](LiquidShplait/RecursiveLogic.lean)

The hypotheses are **validity of every generated body formula** and the selected entry’s precondition. Lean checks the validity proof for doubling. The audit reports only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`. General termination, mutation in the source language, textual Shplait parsing, and soundness of the Racket checker or its SMT output lie outside the claim.

## Build, run the demo, and audit

Run these commands from the project root with elan and Python 3.7 or later installed.

```sh
elan toolchain install leanprover/lean4:v4.35.0
lake build
lake env lean --run Demo.lean
lake env lean Audit.lean
/usr/bin/python3 scripts/verify.py
```

The last command uses the system Python tested on macOS. With Python installed elsewhere, use `python3 scripts/verify.py`. The verifier starts with a clean build, runs the demo, prints the axioms of all 53 named theorems, scans all 10 Lean files for proof admissions, and checks that Lean rejects a proposed proof of `False`. The expected rejection is part of a successful run. [Verification summary](logs/verification.json) · [Demo output](logs/demo.txt) · [Theorem axioms](logs/axioms.txt)
