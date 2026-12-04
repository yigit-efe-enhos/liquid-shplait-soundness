import LiquidShplait.RecursiveVC

namespace LiquidShplait.Recursive

/-- A direct interpreter for the resolved, integer-only language. -/
inductive Result where
  | timeout : Result
  | done : Int → Result
  deriving Repr, DecidableEq

def codeRun {k : Nat} {arity : Fin k → Nat} :
    (fuel : Nat) → Defs arity → {n : Nat} → Code arity n → Val n → Result
  | 0, _, _, _, _ => .timeout
  | fuel + 1, defs, _, code, ρ =>
    match code with
    | .ret e => .done (e.eval ρ)
    | .letv e body => codeRun fuel defs body (extend ρ (e.eval ρ))
    | .ite t yes no => if t.eval ρ then codeRun fuel defs yes ρ else codeRun fuel defs no ρ
    | .call f args body =>
      match codeRun fuel defs (defs f) (fun i => (args i).eval ρ) with
      | .timeout => .timeout
      | .done v => codeRun fuel defs body (extend ρ v)

def liftResult (h : Heap) : Result → Outcome
  | .timeout => .timeout h
  | .done v => .done h (.int v)

theorem codeRun_correct {k : Nat} {arity : Fin k → Nat} (defs : Defs arity) (fuel : Nat) :
    ∀ {n : Nat} (code : Code arity n) (ρ : Val n) (η : Env) (h : Heap),
    EnvRel ρ η → run fuel (toProgram defs) (toCore code) η h = liftResult h (codeRun fuel defs code ρ) := by
  induction fuel with
  | zero => intro n code ρ η h hr; rfl
  | succ fuel ih =>
    intro n code ρ η h hr
    cases code with
    | ret e => simp [run, toCore, codeRun, liftResult, eval_toExpr ρ η hr]
    | letv e body =>
      simpa [run, toCore, codeRun, eval_toExpr ρ η hr] using
        ih body (extend ρ (e.eval ρ)) (bind η n (.int (e.eval ρ))) h (envRel_extend hr _)
    | ite t yes no =>
      cases ht : t.eval ρ with
      | false => simpa [run, toCore, codeRun, eval_toTest ρ η hr, ht] using ih no ρ η h hr
      | true => simpa [run, toCore, codeRun, eval_toTest ρ η hr, ht] using ih yes ρ η h hr
    | call f args body =>
      have he := evalArgs_toCore ρ η hr args
      have hc := ih (defs f) (fun i => (args i).eval ρ)
        (argsEnv (values (fun i => (args i).eval ρ))) h (argsEnv_values _)
      have hp : toProgram defs f.val = toCore (defs f) := by simp [toProgram, f.isLt]
      cases hv : codeRun fuel defs (defs f) (fun i => (args i).eval ρ) with
      | timeout => simp [run, toCore, codeRun, he, hp, hc, hv, liftResult]
      | done v =>
        have hb := ih body (extend ρ v) (bind η n (.int v)) h (envRel_extend hr v)
        simpa [run, toCore, codeRun, he, hp, hc, hv, liftResult] using hb

/-- This typed, total-primitive fragment has no dynamic error even before a
refinement is checked. Generated VCs add returned-value refinement guarantees. -/
theorem typed_core_no_error {k n : Nat} {arity : Fin k → Nat} (defs : Defs arity)
    (fuel : Nat) (code : Code arity n) (ρ : Val n) (η : Env) (h : Heap)
    (rel : EnvRel ρ η) :
    run fuel (toProgram defs) (toCore code) η h ≠ .error := by
  rw [codeRun_correct defs fuel code ρ η h rel]
  cases codeRun fuel defs code ρ <;> simp [liftResult]

end LiquidShplait.Recursive
