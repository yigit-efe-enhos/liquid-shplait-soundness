# Formalization of Liquid Shplait’s recursive integer fragment in Lean 4

**Public repository:** https://github.com/yigit-efe-enhos/liquid-shplait-soundness

In Liquid Shplait a function’s type can say “the result is at least as large as the input.” A caller can then use that fact without looking inside the function. A natural question is; what if the function making the call is the one that made the promise (i.e. recursion)? In this project I modeled first-order functions on integers and set out to prove two things.

**(1) Refinement soundness:** Prove that if each function body meets its proof obligations and I call a function on inputs satisfying its precondition execution avoids runtime errors and every return satisfies the promised refinement. (Notably this is a partial correctness result. A recursive call can run forever.) [`function_sound`](LiquidShplait/Core.lean#L303)

**(2) Soundness of verification-condition generation:** Write the generator in Lean then prove that if its formulas are valid for every function body they supply the obligations the first proof needs. [Generator](LiquidShplait/RecursiveVC.lean#L20) · [`validBodies_toCore`](LiquidShplait/RecursiveVC.lean#L176)

<br>

[![Silent preview of the six-slide talk, from a liquid type to the two Lean theorems](presentation-cartesian/presentation-preview.gif)](presentation-cartesian/presentation-preview.mp4)

[Watch the 34-second preview (MP4)](presentation-cartesian/presentation-preview.mp4) · [Download the six-slide deck (open locally in a browser)](https://github.com/yigit-efe-enhos/liquid-shplait-soundness/raw/refs/heads/main/presentation-cartesian/index.html)

## More On Recursion 

As per above the interesting case is a recursive call. When I check a function’s body I get to use that function’s own contract. Why isn’t that circular? The proof is by induction on _fuel_ a bound on evaluation depth. If the outer call has `n + 1` _fuel_ the inner call gets `n`. I can apply the induction hypothesis to that call even when it goes right back to the same function. [Fuel induction in `vc_sound`](LiquidShplait/Core.lean#L193)

On the generator side a call creates two obligations. **(1)** Are the arguments legal for the function I’m calling **(2)** and can the rest of my code keep its promise for every result that function’s contract allows? The second question is a little more subtle. Consider if the caller  gets to pick which legal result comes back to see why it matters (hint it doesn't). [The call rule](LiquidShplait/RecursiveVC.lean#L24)

If you open one theorem open `recursive_function_sound`. Start with a program whose generated formulas are valid and an input meeting the precondition. At any fuel budget the run can time out or return an integer satisfying the refinement at the original arguments. On return the heap is unchanged. The theorem starts from resolved programs. Connecting the Racket front end and its solver to the theorem’s hypotheses remains open. [Combined theorem](LiquidShplait/RecursiveVC.lean#L209) · [Return guarantee](LiquidShplait/RecursiveVC.lean#L228)

## Reaches  

**(1) Refined datatypes and total measures:** I’d like to write a contract about the length of a list. That means adding datatypes to the fragment and showing that a measure such as `length` returns a value on every list.

**(2) Mutation and aliasing:** If `x` and `y` refer to the same box and I write through `x` which facts can I still use the next time I read through `y`? 

> [!NOTE]
> While working on this I found a bug in how Liquid Shplait checks mutation. Save a box’s value, increment the box, then subtract the saved value from a fresh read. The result is always `1`. The checker could accept `r == 0` because it reused the value from before the write. I sent a fix upstream and left mutation out of the Lean fragment for this project. [shriram/liquid-shplait#1](https://github.com/shriram/liquid-shplait/pull/1)

## Run it! 

The project pins Lean 4.35.0. From the project root, run

```sh
lake build
lake env lean --run Demo.lean
```

For the clean build, demo and axiom audit together run `python3 scripts/verify.py`. [Verification results](logs/verification.json) · [Examples proved in Lean](LiquidShplait/RecursiveExamples.lean)
