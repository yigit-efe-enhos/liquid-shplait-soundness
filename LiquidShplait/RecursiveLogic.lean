import Std

namespace LiquidShplait.Recursive

abbrev Val (n : Nat) := Fin n → Int

def extend {n : Nat} (ρ : Val n) (v : Int) : Val (n + 1) :=
  Fin.lastCases v ρ

@[simp] theorem extend_castSucc {n : Nat} (ρ : Val n) (v : Int) (i : Fin n) :
    extend ρ v i.castSucc = ρ i := by simp [extend]

@[simp] theorem extend_last {n : Nat} (ρ : Val n) (v : Int) :
    extend ρ v (Fin.last n) = v := by simp [extend]

inductive Term (n : Nat) where
  | var : Fin n → Term n
  | lit : Int → Term n
  | add : Term n → Term n → Term n
  | sub : Term n → Term n → Term n
  | scale : Int → Term n → Term n
  deriving Repr, DecidableEq

def Term.eval {n : Nat} (ρ : Val n) : Term n → Int
  | .var i => ρ i
  | .lit v => v
  | .add a b => a.eval ρ + b.eval ρ
  | .sub a b => a.eval ρ - b.eval ρ
  | .scale k a => k * a.eval ρ

def Term.inst {n m : Nat} (σ : Fin n → Term m) : Term n → Term m
  | .var i => σ i
  | .lit v => .lit v
  | .add a b => .add (a.inst σ) (b.inst σ)
  | .sub a b => .sub (a.inst σ) (b.inst σ)
  | .scale k a => .scale k (a.inst σ)

def Term.rename {n m : Nat} (f : Fin n → Fin m) (t : Term n) : Term m :=
  t.inst (fun i => .var (f i))

def Term.weaken {n : Nat} (t : Term n) : Term (n + 1) := t.rename Fin.castSucc

@[simp] theorem Term.eval_inst {n m : Nat} (σ : Fin n → Term m) (ρ : Val m) (t : Term n) :
    (t.inst σ).eval ρ = t.eval (fun i => (σ i).eval ρ) := by
  induction t with
  | var i => rfl
  | lit v => rfl
  | add a b ia ib => simp [inst, eval, ia, ib]
  | sub a b ia ib => simp [inst, eval, ia, ib]
  | scale k a ia => simp [inst, eval, ia]

@[simp] theorem Term.eval_weaken {n : Nat} (ρ : Val n) (v : Int) (t : Term n) :
    t.weaken.eval (extend ρ v) = t.eval ρ := by
  simp [weaken, rename, eval_inst, eval]

inductive Test (n : Nat) where
  | truth : Test n
  | eq : Term n → Term n → Test n
  | le : Term n → Term n → Test n
  | not : Test n → Test n
  | and : Test n → Test n → Test n
  | imp : Test n → Test n → Test n
  deriving Repr, DecidableEq

def Test.eval {n : Nat} (ρ : Val n) : Test n → Bool
  | .truth => true
  | .eq a b => decide (a.eval ρ = b.eval ρ)
  | .le a b => decide (a.eval ρ ≤ b.eval ρ)
  | .not p => !(p.eval ρ)
  | .and p q => p.eval ρ && q.eval ρ
  | .imp p q => !(p.eval ρ) || q.eval ρ

def Test.inst {n m : Nat} (σ : Fin n → Term m) : Test n → Test m
  | .truth => .truth
  | .eq a b => .eq (a.inst σ) (b.inst σ)
  | .le a b => .le (a.inst σ) (b.inst σ)
  | .not p => .not (p.inst σ)
  | .and p q => .and (p.inst σ) (q.inst σ)
  | .imp p q => .imp (p.inst σ) (q.inst σ)

@[simp] theorem Test.eval_inst {n m : Nat} (σ : Fin n → Term m) (ρ : Val m) (p : Test n) :
    (p.inst σ).eval ρ = p.eval (fun i => (σ i).eval ρ) := by
  induction p with
  | truth => rfl
  | eq a b => simp [inst, eval]
  | le a b => simp [inst, eval]
  | not p ih => simp [inst, eval, ih]
  | and p q ip iq => simp [inst, eval, ip, iq]
  | imp p q ip iq => simp [inst, eval, ip, iq]

inductive Formula : Nat → Type where
  | atom : Test n → Formula n
  | and : Formula n → Formula n → Formula n
  | imp : Formula n → Formula n → Formula n
  | all : Formula (n + 1) → Formula n
  deriving Repr, DecidableEq

def Formula.Holds {n : Nat} (ρ : Val n) : Formula n → Prop
  | .atom p => p.eval ρ = true
  | .and p q => p.Holds ρ ∧ q.Holds ρ
  | .imp p q => p.Holds ρ → q.Holds ρ
  | .all p => ∀ v : Int, p.Holds (extend ρ v)

def liftSub {n m : Nat} (σ : Fin n → Term m) : Fin (n + 1) → Term (m + 1) :=
  Fin.lastCases (.var (Fin.last m)) (fun i => (σ i).weaken)

def Formula.inst {n m : Nat} (σ : Fin n → Term m) : Formula n → Formula m
  | .atom p => .atom (p.inst σ)
  | .and p q => .and (p.inst σ) (q.inst σ)
  | .imp p q => .imp (p.inst σ) (q.inst σ)
  | .all p => .all (p.inst (liftSub σ))

theorem liftSub_eval {n m : Nat} (σ : Fin n → Term m) (ρ : Val m) (v : Int) :
    (fun i => (liftSub σ i).eval (extend ρ v)) = extend (fun i => (σ i).eval ρ) v := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp [liftSub, Term.eval]
  · intro j; simp [liftSub]

theorem Formula.holds_inst {n : Nat} (p : Formula n) : ∀ {m : Nat} (σ : Fin n → Term m) (ρ : Val m),
    (p.inst σ).Holds ρ ↔ p.Holds (fun i => (σ i).eval ρ) := by
  induction p with
  | atom p => intro m σ ρ; simp [inst, Holds]
  | and p q ip iq => intro m σ ρ; simp [inst, Holds, ip, iq]
  | imp p q ip iq => intro m σ ρ; simp [inst, Holds, ip, iq]
  | all p ih => intro m σ ρ; simp [inst, Holds, ih, liftSub_eval]

def Formula.weaken {n : Nat} (p : Formula n) : Formula (n + 1) :=
  p.inst (fun i => .var i.castSucc)

@[simp] theorem Formula.holds_weaken {n : Nat} (ρ : Val n) (v : Int) (p : Formula n) :
    p.weaken.Holds (extend ρ v) ↔ p.Holds ρ := by
  simp [weaken, holds_inst, Term.eval]

def Formula.replaceLast {n : Nat} (e : Term n) (q : Formula (n + 1)) : Formula n :=
  q.inst (Fin.lastCases e (fun i => .var i))

theorem Formula.holds_replaceLast {n : Nat} (ρ : Val n) (e : Term n) (q : Formula (n + 1)) :
    (q.replaceLast e).Holds ρ ↔ q.Holds (extend ρ (e.eval ρ)) := by
  rw [replaceLast, holds_inst]
  have h : (fun i => ((Fin.lastCases e (fun j => Term.var j) : Fin (n + 1) → Term n) i).eval ρ) = extend ρ (e.eval ρ) := by
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp [extend]
    · intro j; simp [extend, Term.eval]
  rw [h]

def Formula.liftPost {n : Nat} (q : Formula (n + 1)) : Formula (n + 2) :=
  q.inst (Fin.lastCases (.var (Fin.last (n + 1))) (fun i => .var i.castSucc.castSucc))

theorem Formula.holds_liftPost {n : Nat} (ρ : Val n) (v result : Int) (q : Formula (n + 1)) :
    q.liftPost.Holds (extend (extend ρ v) result) ↔ q.Holds (extend ρ result) := by
  rw [liftPost, holds_inst]
  have h : (fun i => ((Fin.lastCases (.var (Fin.last (n + 1))) (fun j => .var j.castSucc.castSucc) : Fin (n + 1) → Term (n + 2)) i).eval (extend (extend ρ v) result)) = extend ρ result := by
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp [Term.eval]
    · intro j; simp [Term.eval]
  rw [h]

end LiquidShplait.Recursive
