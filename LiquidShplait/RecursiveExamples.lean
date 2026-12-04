import LiquidShplait.RecursiveSemantics
import LiquidShplait.RecursiveFrontend

namespace LiquidShplait.Recursive.Examples

def unaryArity : Fin 1 → Nat := fun _ => 1

def doubleContract : Contract 1 where
  pre := .le (.lit 0) (.var 0)
  post := .eq (.var 1) (.scale 2 (.var 0))

def doubleContracts : Contracts unaryArity := fun _ => doubleContract

def doubleBody : Code unaryArity 1 :=
  .ite (.le (.var 0) (.lit 0)) (.ret (.lit 0))
    (.call 0 (fun _ => .sub (.var 0) (.lit 1))
      (.ret (.add (.var 1) (.lit 2))))

def doubleDefs : Defs unaryArity := fun _ => doubleBody

theorem double_valid : ValidBodies doubleContracts doubleDefs := by
  intro f ρ
  change Val 1 at ρ
  change decide (0 ≤ ρ 0) = true →
    (decide (ρ 0 ≤ 0) = true → decide (0 = 2 * ρ 0) = true) ∧
    ((!decide (ρ 0 ≤ 0)) = true → decide (0 ≤ ρ 0 - 1) = true ∧
      ∀ r : Int, decide (r = 2 * (ρ 0 - 1)) = true → decide (r + 2 = 2 * ρ 0) = true)
  intro hp
  have nonneg := of_decide_eq_true hp
  constructor
  · intro hz
    apply decide_eq_true
    have hz' := of_decide_eq_true hz
    omega
  · intro hz
    have hz' : ¬ρ 0 ≤ 0 := by simpa using hz
    constructor
    · apply decide_eq_true
      omega
    · intro r hr
      apply decide_eq_true
      have hr' := of_decide_eq_true hr
      omega

theorem double_sound (ρ : Val 1) (h : Heap) (fuel : Nat) (pre : 0 ≤ ρ 0) :
    Good (fun _ => True) (Post (.atom doubleContract.post) ρ h)
      (run fuel (toProgram doubleDefs) (toCore doubleBody) (argsEnv (values ρ)) h) := by
  exact recursive_function_sound doubleContracts doubleDefs double_valid 0 ρ h fuel (by change decide (0 ≤ ρ 0) = true; exact decide_eq_true pre)

def numVal (z : Int) : Val 1 := fun _ => z

example : codeRun 10 doubleDefs doubleBody (numVal 4) = .done 8 := by decide

theorem double_terminates (n : Nat) :
    codeRun (2 * n + 2) doubleDefs doubleBody (numVal n) = .done (2 * n : Int) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hfuel : 2 * (n + 1) + 2 = (2 * n + 2) + 2 := by omega
    rw [hfuel]
    change (if decide ((n : Int) + 1 ≤ 0) then Result.done 0 else
      match codeRun (2 * n + 2) doubleDefs doubleBody (fun _ => (n : Int) + 1 - 1) with
      | .timeout => .timeout
      | .done r => codeRun (2 * n + 2) doubleDefs (.ret (.add (.var 1) (.lit 2))) (extend (numVal (n + 1)) r)) = .done (2 * ((n : Int) + 1))
    have hn : ¬ ((n : Int) + 1 ≤ 0) := by omega
    have he : (fun _ : Fin 1 => (n : Int) + 1 - 1) = numVal n := by funext i; simp [numVal]
    rw [he, ih]
    simp only [hn, decide_false, Bool.false_eq_true, ↓reduceIte, codeRun, Term.eval]
    apply congrArg Result.done
    change extend (numVal (n + 1)) (2 * n) (Fin.last 1) + 2 = 2 * ((n : Int) + 1)
    rw [extend_last]
    omega

def mutualArity : Fin 2 → Nat := fun _ => 1
def identityContract : Contract 1 where
  pre := .le (.lit 0) (.var 0)
  post := .eq (.var 1) (.var 0)
def mutualContracts : Contracts mutualArity := fun _ => identityContract
def other (f : Fin 2) : Fin 2 := if f = 0 then 1 else 0
def mutualBody (f : Fin 2) : Code mutualArity 1 :=
  .ite (.le (.var 0) (.lit 0)) (.ret (.lit 0))
    (.call (other f) (fun _ => .sub (.var 0) (.lit 1))
      (.ret (.add (.var 1) (.lit 1))))
def mutualDefs : Defs mutualArity := mutualBody

theorem mutual_valid : ValidBodies mutualContracts mutualDefs := by
  intro f ρ
  change Val 1 at ρ
  change decide (0 ≤ ρ 0) = true →
    (decide (ρ 0 ≤ 0) = true → decide (0 = ρ 0) = true) ∧
    ((!decide (ρ 0 ≤ 0)) = true → decide (0 ≤ ρ 0 - 1) = true ∧
      ∀ r : Int, decide (r = ρ 0 - 1) = true → decide (r + 1 = ρ 0) = true)
  intro hp
  have h := of_decide_eq_true hp
  constructor
  · intro hz; apply decide_eq_true; have hz' := of_decide_eq_true hz; omega
  · intro hz
    have hz' : ¬ ρ 0 ≤ 0 := by simpa using hz
    constructor
    · apply decide_eq_true; omega
    · intro r hr; apply decide_eq_true; have hr' := of_decide_eq_true hr; omega

example : codeRun 12 mutualDefs (mutualDefs 0) (numVal 4) = .done 4 := by decide
example : codeRun 12 mutualDefs (mutualDefs 1) (numVal 4) = .done 4 := by decide

def badCall : Code unaryArity 0 :=
  .call 0 (fun _ => .lit (-1)) (.ret (.var 0))

theorem badCall_rejected : ¬ (vc doubleContracts badCall (.atom .truth)).Holds (fun i => Fin.elim0 i) := by
  intro h
  have hp := h.1
  change decide (0 ≤ (-1 : Int)) = true at hp
  contradiction

def badResult : Code unaryArity 0 := .ret (.lit 0)
def resultOne : Formula 1 := .atom (.eq (.var 0) (.lit 1))
theorem badResult_rejected : ¬ (vc doubleContracts badResult resultOne).Holds (fun i => Fin.elim0 i) := by
  intro h
  change decide ((0 : Int) = 1) = true at h
  contradiction

def shadowCode : Code unaryArity 1 :=
  .letv (.lit 9) (.ret (.add (.var 0) (.var 1)))
def shadowPost : Formula 2 := .atom (.eq (.var 1) (.add (.var 0) (.lit 9)))
theorem shadow_valid (ρ : Val 1) : (vc doubleContracts shadowCode shadowPost).Holds ρ := by
  change decide (ρ 0 + 9 = ρ 0 + 9) = true
  simp
example : codeRun 3 doubleDefs shadowCode (numVal 4) = .done 13 := by decide

def loopContract : Contract 1 where
  pre := .truth
  post := .not .truth
def loopContracts : Contracts unaryArity := fun _ => loopContract
def loopBody : Code unaryArity 1 := .call 0 (fun i => .var i) (.ret (.var 1))
def loopDefs : Defs unaryArity := fun _ => loopBody

theorem loop_valid : ValidBodies loopContracts loopDefs := by
  intro f ρ
  simp [bodyVC, loopContracts, loopDefs, loopBody, loopContract, vc, Formula.Holds, Test.eval, Test.inst]

theorem loop_timeout (fuel : Nat) (ρ : Val 1) : codeRun fuel loopDefs loopBody ρ = .timeout := by
  induction fuel generalizing ρ with
  | zero => rfl
  | succ fuel ih =>
    change (match codeRun fuel loopDefs loopBody (fun i => ρ i) with
      | .timeout => Result.timeout
      | .done r => codeRun fuel loopDefs (.ret (.var 1)) (extend ρ r)) = Result.timeout
    rw [ih]

/-- Substitution below a quantifier preserves the newly bound last variable. -/
theorem capture_free_example :
    Formula.inst (fun _ : Fin 1 => Term.var (1 : Fin 2))
      (.all (.atom (.eq (.var 0) (.var 1)))) =
      (.all (.atom (.eq (.var 1) (.var 2))) : Formula 2) := by
  decide

/-- The example-specific termination bound is transferred to the actual Core run. -/
theorem double_core_total (n : Nat) (h : Heap) :
    run (2 * n + 2) (toProgram doubleDefs) (toCore doubleBody)
      (argsEnv (values (numVal n))) h = .done h (.int (2 * n : Int)) := by
  rw [codeRun_correct doubleDefs (2 * n + 2) doubleBody (numVal n) _ h (argsEnv_values _),
    double_terminates]
  rfl

theorem mutual_sound (f : Fin 2) (ρ : Val 1) (h : Heap) (fuel : Nat) (pre : 0 ≤ ρ 0) :
    Good (fun _ => True) (Post (.atom identityContract.post) ρ h)
      (run fuel (toProgram mutualDefs) (toCore (mutualDefs f)) (argsEnv (values ρ)) h) := by
  exact recursive_function_sound mutualContracts mutualDefs mutual_valid f ρ h fuel
    (by change decide (0 ≤ ρ 0) = true; exact decide_eq_true pre)

def doubleFour : Code unaryArity 0 := .call 0 (fun _ => .lit 4) (.ret (.var 0))
def resultSeven : Formula 1 := .atom (.eq (.var 0) (.lit 7))

/-- A false postcondition for an actual terminating recursive call is rejected. -/
theorem wrongRecursiveResult_rejected :
    ¬ (vc doubleContracts doubleFour resultSeven).Holds Fin.elim0 := by
  intro accepted
  have contradiction := accepted.2 8 (by change decide ((8 : Int) = 2 * 4) = true; decide)
  change decide ((8 : Int) = 7) = true at contradiction
  cases contradiction

example : codeRun 12 doubleDefs doubleFour Fin.elim0 = .done 8 := by decide

def frozenCall : Code unaryArity 1 :=
  .letv (.add (.var 0) (.lit 1))
    (.call 0 (fun _ => .var 1) (.ret (.var 2)))
def frozenPost : Formula 2 :=
  .atom (.eq (.var 1) (.scale 2 (.add (.var 0) (.lit 1))))

/-- The enclosing post refers to the original parameter; the callee sees the
new local argument. The returned value occupies a third, distinct slot. -/
theorem frozenCall_valid (ρ : Val 1) (pre : 0 ≤ ρ 0) :
    (vc doubleContracts frozenCall frozenPost).Holds ρ := by
  change decide (0 ≤ ρ 0 + 1) = true ∧
    ∀ r : Int, decide (r = 2 * (ρ 0 + 1)) = true → decide (r = 2 * (ρ 0 + 1)) = true
  constructor
  · apply decide_eq_true; omega
  · intro r hr; exact hr

example : codeRun 15 doubleDefs frozenCall (numVal 4) = .done 10 := by decide

theorem unknownFunction_rejected :
    checkedCall unaryArity 1 ([] : List (Term 0)) (.ret (.lit 0)) = none := rfl

theorem wrongArity_rejected :
    checkedCall unaryArity 0 ([] : List (Term 0)) (.ret (.lit 0)) = none := rfl

end LiquidShplait.Recursive.Examples
