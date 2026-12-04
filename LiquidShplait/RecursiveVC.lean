import LiquidShplait.Core
import LiquidShplait.RecursiveLogic

namespace LiquidShplait.Recursive

structure Contract (n : Nat) where
  pre : Test n
  post : Test (n + 1)

abbrev Contracts {k : Nat} (arity : Fin k → Nat) := (f : Fin k) → Contract (arity f)

inductive Code {k : Nat} (arity : Fin k → Nat) : Nat → Type where
  | ret : Term n → Code arity n
  | letv : Term n → Code arity (n + 1) → Code arity n
  | ite : Test n → Code arity n → Code arity n → Code arity n
  | call : (f : Fin k) → (Fin (arity f) → Term n) → Code arity (n + 1) → Code arity n

abbrev Defs {k : Nat} (arity : Fin k → Nat) := (f : Fin k) → Code arity (arity f)

def vc {k n : Nat} {arity : Fin k → Nat} (cs : Contracts arity) : Code arity n → Formula (n + 1) → Formula n
  | .ret e, q => q.replaceLast e
  | .letv e body, q => (vc cs body q.liftPost).replaceLast e
  | .ite t a b, q => .and (.imp (.atom t) (vc cs a q)) (.imp (.atom (.not t)) (vc cs b q))
  | .call f args body, q => .and (.atom ((cs f).pre.inst args))
      (.all (.imp (.atom ((cs f).post.inst (liftSub args))) (vc cs body q.liftPost)))

def bodyVC {k : Nat} {arity : Fin k → Nat} (cs : Contracts arity) (defs : Defs arity) (f : Fin k) : Formula (arity f) :=
  .imp (.atom (cs f).pre) (vc cs (defs f) (.atom (cs f).post))

def ValidBodies {k : Nat} {arity : Fin k → Nat} (cs : Contracts arity) (defs : Defs arity) : Prop :=
  ∀ f ρ, (bodyVC cs defs f).Holds ρ

def toExpr {n : Nat} : Term n → Expr
  | .var i => .var i.val
  | .lit v => .val (.int v)
  | .add a b => .binary .add (toExpr a) (toExpr b)
  | .sub a b => .binary .sub (toExpr a) (toExpr b)
  | .scale k a => .binary .mul (.val (.int k)) (toExpr a)

def toTest {n : Nat} : Test n → Expr
  | .truth => .val (.bool true)
  | .eq a b => .binary .eq (toExpr a) (toExpr b)
  | .le a b => .binary .le (toExpr a) (toExpr b)
  | .not p => .unary .not (toTest p)
  | .and p q => .and (toTest p) (toTest q)
  | .imp p q => .or (.unary .not (toTest p)) (toTest q)

def toCore {k n : Nat} {arity : Fin k → Nat} : Code arity n → Cmd
  | .ret e => .ret (toExpr e)
  | .letv e body => .letv n (toExpr e) (toCore body)
  | .ite t a b => .ite (toTest t) (toCore a) (toCore b)
  | .call f args body => .call n f.val (List.ofFn (fun i => toExpr (args i))) (toCore body)

def toProgram {k : Nat} {arity : Fin k → Nat} (defs : Defs arity) : Program :=
  fun f => if h : f < k then toCore (defs ⟨f, h⟩) else .ret (.val (.int 0))

def EnvRel {n : Nat} (ρ : Val n) (η : Env) : Prop := ∀ i, η i.val = some (.int (ρ i))

def values {n : Nat} (ρ : Val n) : List Value := List.ofFn (fun i => .int (ρ i))

def coreSpecs {k : Nat} {arity : Fin k → Nat} (cs : Contracts arity) : Specs := fun f =>
  if h : f < k then
    let c := cs ⟨f, h⟩
    { pre := fun _ args => ∃ ρ, args = values ρ ∧ c.pre.eval ρ = true
      post := fun h args h' v => h' = h ∧ ∃ ρ r, args = values ρ ∧ v = .int r ∧ c.post.eval (extend ρ r) = true }
  else { pre := fun _ _ => False, post := fun _ _ _ _ => False }

def Post {n : Nat} (q : Formula (n + 1)) (ρ : Val n) (h : Heap) : LiquidShplait.Post :=
  fun h' v => h' = h ∧ ∃ r, v = .int r ∧ q.Holds (extend ρ r)

theorem envRel_extend {n : Nat} {ρ : Val n} {η : Env} (hr : EnvRel ρ η) (v : Int) :
    EnvRel (extend ρ v) (bind η n (.int v)) := by
  intro i
  refine Fin.lastCases ?_ ?_ i
  · simp [bind]
  · intro j
    have h : j.val ≠ n := Nat.ne_of_lt j.isLt
    simp [bind, h, hr j]

theorem eval_toExpr {n : Nat} (ρ : Val n) (η : Env) (hr : EnvRel ρ η) (e : Term n) :
    eval η (toExpr e) = some (.int (e.eval ρ)) := by
  induction e with
  | var i => exact hr i
  | lit v => rfl
  | add a b ia ib => simp [toExpr, eval, ia, ib, binary, Term.eval]
  | sub a b ia ib => simp [toExpr, eval, ia, ib, binary, Term.eval]
  | scale k a ia => simp [toExpr, eval, ia, binary, Term.eval]

theorem eval_toTest {n : Nat} (ρ : Val n) (η : Env) (hr : EnvRel ρ η) (t : Test n) :
    eval η (toTest t) = some (.bool (t.eval ρ)) := by
  induction t with
  | truth => rfl
  | eq a b => simp [toTest, eval, eval_toExpr ρ η hr, binary, Test.eval]
  | le a b => simp [toTest, eval, eval_toExpr ρ η hr, binary, Test.eval]
  | not p ih => simp [toTest, eval, ih, unary, Test.eval]
  | and p q ip iq => cases hp : p.eval ρ <;> simp [toTest, eval, ip, iq, hp, Test.eval]
  | imp p q ip iq => cases hp : p.eval ρ <;> simp [toTest, eval, ip, iq, hp, unary, Test.eval]

theorem evalArgs_toCore {n m : Nat} (ρ : Val n) (η : Env) (hr : EnvRel ρ η) (args : Fin m → Term n) :
    evalArgs η (List.ofFn (fun i => toExpr (args i))) = some (values (fun i => (args i).eval ρ)) := by
  have hf : (fun i => eval η (toExpr (args i))) = (fun i => some (.int ((args i).eval ρ))) := by
    funext i; exact eval_toExpr ρ η hr (args i)
  unfold evalArgs values
  have hm : List.ofFn (fun i => toExpr (args i)) = (List.ofFn (fun i : Fin m => i)).map (fun i => toExpr (args i)) := by
    simp [List.map_ofFn, Function.comp_def]
  rw [hm, List.mapM_map]
  simp only [Function.comp_def, hf]
  change List.mapM (fun i => pure (.int ((args i).eval ρ))) _ = (pure _ : Option (List Value))
  rw [List.mapM_pure, List.map_ofFn]
  rfl

theorem argsEnv_values {n : Nat} (ρ : Val n) : EnvRel ρ (argsEnv (values ρ)) := by
  intro i
  simp [argsEnv, values]

theorem values_inj {n : Nat} {ρ σ : Val n} (h : values ρ = values σ) : ρ = σ := by
  funext i
  have h' := congrArg (fun l : List Value => l[i.val]?) h
  simpa [values] using h'

theorem vc_toCore {k n : Nat} {arity : Fin k → Nat} (cs : Contracts arity)
    (code : Code arity n) : ∀ (q : Formula (n + 1)) (ρ : Val n) (η : Env) (h : Heap),
    EnvRel ρ η → (vc cs code q).Holds ρ →
    LiquidShplait.vc (fun _ => True) (coreSpecs cs) (toCore code) (Post q ρ h) η h := by
  induction code with
  | ret e =>
    intro q ρ η h hr hc
    simp only [vc, Formula.holds_replaceLast] at hc
    simp [toCore, LiquidShplait.vc, eval_toExpr ρ η hr, Post, hc]
  | letv e body ih =>
    intro q ρ η h hr hc
    simp only [vc, Formula.holds_replaceLast] at hc
    have ht := ih q.liftPost (extend ρ (e.eval ρ)) (bind η _ (.int (e.eval ρ))) h (envRel_extend hr _) hc
    have hp : Post q.liftPost (extend ρ (e.eval ρ)) h = Post q ρ h := by
      funext h' v
      apply propext
      simp only [Post, Formula.holds_liftPost]
    rw [hp] at ht
    simpa [toCore, LiquidShplait.vc, eval_toExpr ρ η hr] using ht
  | ite t a b ia ib =>
    intro q ρ η h hr hc
    simp only [vc, Formula.Holds, Test.eval] at hc
    cases ht : t.eval ρ with
    | false =>
      have hb := ib q ρ η h hr (hc.2 (by simp [ht]))
      simpa [toCore, LiquidShplait.vc, eval_toTest ρ η hr, ht] using hb
    | true =>
      have ha := ia q ρ η h hr (hc.1 ht)
      simpa [toCore, LiquidShplait.vc, eval_toTest ρ η hr, ht] using ha
  | call f args body ih =>
    intro q ρ η h hr hc
    simp only [vc, Formula.Holds, Test.eval_inst] at hc
    have he := evalArgs_toCore ρ η hr args
    simp only [toCore, LiquidShplait.vc, he, true_and]
    constructor
    · simp only [coreSpecs, dite_eq_left f.isLt]
      exact ⟨fun i => (args i).eval ρ, rfl, hc.1⟩
    · intro h' v _ post
      simp only [coreSpecs, dite_eq_left f.isLt] at post
      obtain ⟨hh, σ, r, hargs, hv, hpost⟩ := post
      subst h'
      subst v
      have hs : σ = (fun i => (args i).eval ρ) := values_inj hargs.symm
      subst σ
      have hsub := hc.2 r
      have hp : (cs f).post.eval (fun i => (liftSub args i).eval (extend ρ r)) = true := by
        rw [liftSub_eval]
        exact hpost
      have hb := ih q.liftPost (extend ρ r) (bind η _ (.int r)) h (envRel_extend hr r) (hsub hp)
      have hpq : Post q.liftPost (extend ρ r) h = Post q ρ h := by
        funext h' v
        apply propext
        simp only [Post, Formula.holds_liftPost]
      simpa only [hpq] using hb

theorem validBodies_toCore {k : Nat} {arity : Fin k → Nat} (cs : Contracts arity) (defs : Defs arity)
    (valid : ValidBodies cs defs) : BodiesValid (fun _ => True) (coreSpecs cs) (toProgram defs) := by
  intro f h args _ pre
  by_cases hf : f < k
  · let id : Fin k := ⟨f, hf⟩
    have pre' : ∃ ρ, args = values ρ ∧ (cs id).pre.eval ρ = true := by
      simpa [coreSpecs, hf, id] using pre
    obtain ⟨ρ, rfl, hp⟩ := pre'
    have hb : (vc cs (defs id) (.atom (cs id).post)).Holds ρ := by
      exact (valid id ρ) hp
    have hv := vc_toCore cs (defs id) (.atom (cs id).post) ρ (argsEnv (values ρ)) h (argsEnv_values ρ) hb
    have heq : Post (.atom (cs id).post) ρ h = (coreSpecs cs f).post h (values ρ) := by
      funext h' v
      apply propext
      simp only [Post, Formula.Holds, coreSpecs, hf, dite_eq_left]
      constructor
      · rintro ⟨hh, r, hv, hp⟩
        exact ⟨hh, ρ, r, rfl, hv, hp⟩
      · rintro ⟨hh, σ, r, hargs, hv, hp⟩
        have hs : ρ = σ := values_inj hargs
        subst σ
        exact ⟨hh, r, hv, hp⟩
    rw [heq] at hv
    simpa [toProgram, hf, id] using hv
  · simp [coreSpecs, hf] at pre

theorem entry_sound {k n : Nat} {arity : Fin k → Nat} (cs : Contracts arity) (defs : Defs arity)
    (valid : ValidBodies cs defs) (code : Code arity n) (q : Formula (n + 1))
    (ρ : Val n) (η : Env) (h : Heap) (fuel : Nat) (rel : EnvRel ρ η)
    (checked : (vc cs code q).Holds ρ) :
    Good (fun _ => True) (Post q ρ h) (run fuel (toProgram defs) (toCore code) η h) :=
  vc_sound _ _ _ (validBodies_toCore cs defs valid) fuel _ _ η h (vc_toCore cs code q ρ η h rel checked)

theorem recursive_function_sound {k : Nat} {arity : Fin k → Nat} (cs : Contracts arity) (defs : Defs arity)
    (valid : ValidBodies cs defs) (f : Fin k) (ρ : Val (arity f)) (h : Heap) (fuel : Nat)
    (pre : (cs f).pre.eval ρ = true) :
    Good (fun _ => True) (Post (.atom (cs f).post) ρ h)
      (run fuel (toProgram defs) (toCore (defs f)) (argsEnv (values ρ)) h) := by
  apply entry_sound cs defs valid (defs f) (.atom (cs f).post) ρ (argsEnv (values ρ)) h fuel (argsEnv_values ρ)
  exact (valid f ρ) pre

/-- A verified entry cannot signal a runtime error at any fuel budget. -/
theorem entry_no_error {k n : Nat} {arity : Fin k → Nat} (cs : Contracts arity) (defs : Defs arity)
    (valid : ValidBodies cs defs) (code : Code arity n) (q : Formula (n + 1))
    (ρ : Val n) (η : Env) (h : Heap) (fuel : Nat) (rel : EnvRel ρ η)
    (checked : (vc cs code q).Holds ρ) :
    run fuel (toProgram defs) (toCore code) η h ≠ .error := by
  intro bad
  have good := entry_sound cs defs valid code q ρ η h fuel rel checked
  simp [bad, Good] at good

/-- Whenever an entry terminates, it leaves the heap unchanged and establishes its postcondition. -/
theorem entry_result {k n : Nat} {arity : Fin k → Nat} (cs : Contracts arity) (defs : Defs arity)
    (valid : ValidBodies cs defs) (code : Code arity n) (q : Formula (n + 1))
    (ρ : Val n) (η : Env) (h h' : Heap) (fuel : Nat) (v : Value) (rel : EnvRel ρ η)
    (checked : (vc cs code q).Holds ρ)
    (finished : run fuel (toProgram defs) (toCore code) η h = .done h' v) :
    h' = h ∧ ∃ r, v = .int r ∧ q.Holds (extend ρ r) := by
  have good := entry_sound cs defs valid code q ρ η h fuel rel checked
  simpa [finished, Good, Post] using good

end LiquidShplait.Recursive
