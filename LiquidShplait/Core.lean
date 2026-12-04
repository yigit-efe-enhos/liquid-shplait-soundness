import Std

/-!
A checked research core, not an implementation of the Racket frontend.
Expressions perform only ordinary primitive/type checks; refinements are never
checked by the interpreter. Recursive calls are interpreted using explicit fuel.
Fuel exhaustion is distinct from a runtime error and retains the current heap.
-/
namespace LiquidShplait

inductive Value where
  | int : Int → Value
  | bool : Bool → Value
  | list : List Int → Value
  | pair : Value → Value → Value
  | ref : Nat → Value
  deriving DecidableEq, Repr

abbrev Env := Nat → Option Value
abbrev Heap := List Value

def bind (ρ : Env) (x : Nat) (v : Value) : Env :=
  fun y => if y = x then some v else ρ y

def argsEnv (args : List Value) : Env := fun i => args[i]?

inductive Unary where
  | not | length | headD0 | tail | isNil | fst | snd
  deriving DecidableEq, Repr

inductive Binary where
  | add | sub | mul | quot | mod | lt | le | eq | cons | pair
  deriving DecidableEq, Repr

def unary : Unary → Value → Option Value
  | .not, .bool b => some (.bool (!b))
  | .length, .list xs => some (.int xs.length)
  | .headD0, .list xs => some (.int (xs.headD 0))
  | .tail, .list (_ :: xs) => some (.list xs)
  | .isNil, .list xs => some (.bool xs.isEmpty)
  | .fst, .pair a _ => some a
  | .snd, .pair _ b => some b
  | _, _ => none

def binary : Binary → Value → Value → Option Value
  | .add, .int a, .int b => some (.int (a + b))
  | .sub, .int a, .int b => some (.int (a - b))
  | .mul, .int a, .int b => some (.int (a * b))
  | .quot, .int a, .int b => if b = 0 then none else some (.int (Int.tdiv a b))
  | .mod, .int a, .int b => if b = 0 then none else some (.int (Int.fmod a b))
  | .lt, .int a, .int b => some (.bool (decide (a < b)))
  | .le, .int a, .int b => some (.bool (decide (a ≤ b)))
  | .eq, a, b => some (.bool (decide (a = b)))
  | .cons, .int a, .list xs => some (.list (a :: xs))
  | .pair, a, b => some (.pair a b)
  | _, _, _ => none

inductive Expr where
  | val : Value → Expr
  | var : Nat → Expr
  | unary : Unary → Expr → Expr
  | binary : Binary → Expr → Expr → Expr
  | and : Expr → Expr → Expr
  | or : Expr → Expr → Expr
  deriving Repr

def eval (ρ : Env) : Expr → Option Value
  | .val v => some v
  | .var x => ρ x
  | .unary op e => (eval ρ e).bind (unary op)
  | .binary op a b => (eval ρ a).bind fun v => (eval ρ b).bind (binary op v)
  | .and a b => match eval ρ a with
    | some (.bool false) => some (.bool false)
    | some (.bool true) => match eval ρ b with
      | some (.bool c) => some (.bool c)
      | _ => none
    | _ => none
  | .or a b => match eval ρ a with
    | some (.bool true) => some (.bool true)
    | some (.bool false) => match eval ρ b with
      | some (.bool c) => some (.bool c)
      | _ => none
    | _ => none

def evalArgs (ρ : Env) (es : List Expr) : Option (List Value) :=
  es.mapM (eval ρ)

inductive Cmd where
  | ret : Expr → Cmd
  | letv : Nat → Expr → Cmd → Cmd
  | ite : Expr → Cmd → Cmd → Cmd
  | call : Nat → Nat → List Expr → Cmd → Cmd
  | read : Nat → Expr → Cmd → Cmd
  | write : Expr → Expr → Cmd → Cmd
  | alloc : Nat → Expr → Cmd → Cmd
  deriving Repr

abbrev Program := Nat → Cmd

inductive Outcome where
  | timeout : Heap → Outcome
  | error : Outcome
  | done : Heap → Value → Outcome
  deriving DecidableEq, Repr

/-- Fuel bounds nesting, not an instruction counter. Divergence is not concluded
from any single timeout. Function-local environments do not escape calls. -/
def run : Nat → Program → Cmd → Env → Heap → Outcome
  | 0, _, _, _, h => .timeout h
  | n+1, p, c, ρ, h => match c with
    | .ret e => match eval ρ e with
      | some v => .done h v
      | none => .error
    | .letv x e k => match eval ρ e with
      | some v => run n p k (bind ρ x v) h
      | none => .error
    | .ite e a b => match eval ρ e with
      | some (.bool true) => run n p a ρ h
      | some (.bool false) => run n p b ρ h
      | _ => .error
    | .call x f es k => match evalArgs ρ es with
      | none => .error
      | some vs => match run n p (p f) (argsEnv vs) h with
        | .error => .error
        | .timeout h' => .timeout h'
        | .done h' v => run n p k (bind ρ x v) h'
    | .read x r k => match eval ρ r with
      | some (.ref l) => match h[l]? with
        | some v => run n p k (bind ρ x v) h
        | none => .error
      | _ => .error
    | .write r e k => match eval ρ r, eval ρ e with
      | some (.ref l), some v => match h[l]? with
        | some _ => run n p k ρ (h.set l v)
        | none => .error
      | _, _ => .error
    | .alloc x e k => match eval ρ e with
      | some v => run n p k (bind ρ x (.ref h.length)) (h ++ [v])
      | none => .error

structure Spec where
  pre : Heap → List Value → Prop
  post : Heap → List Value → Heap → Value → Prop

abbrev Specs := Nat → Spec
abbrev HeapInv := Heap → Prop
abbrev Post := Heap → Value → Prop

/-- The semantic predicate transformer for Core. For resolved recursive integer
programs, `Recursive.vc_toCore` proves that the generated finite formula
establishes this semantic obligation. -/
def vc (I : HeapInv) (Δ : Specs) : Cmd → Post → Env → Heap → Prop
  | c, Q, ρ, h => I h ∧ match c with
    | .ret e => match eval ρ e with
      | some v => Q h v
      | none => False
    | .letv x e k => match eval ρ e with
      | some v => vc I Δ k Q (bind ρ x v) h
      | none => False
    | .ite e a b => match eval ρ e with
      | some (.bool true) => vc I Δ a Q ρ h
      | some (.bool false) => vc I Δ b Q ρ h
      | _ => False
    | .call x f es k => match evalArgs ρ es with
      | none => False
      | some vs => (Δ f).pre h vs ∧
        ∀ h' v, I h' → (Δ f).post h vs h' v → vc I Δ k Q (bind ρ x v) h'
    | .read x r k => match eval ρ r with
      | some (.ref l) => match h[l]? with
        | some v => vc I Δ k Q (bind ρ x v) h
        | none => False
      | _ => False
    | .write r e k => match eval ρ r, eval ρ e with
      | some (.ref l), some v => match h[l]? with
        | some _ => vc I Δ k Q ρ (h.set l v)
        | none => False
      | _, _ => False
    | .alloc x e k => match eval ρ e with
      | some v => vc I Δ k Q (bind ρ x (.ref h.length)) (h ++ [v])
      | none => False

def BodiesValid (I : HeapInv) (Δ : Specs) (p : Program) : Prop :=
  ∀ f h args, I h → (Δ f).pre h args →
    vc I Δ (p f) ((Δ f).post h args) (argsEnv args) h

def Good (I : HeapInv) (Q : Post) : Outcome → Prop
  | .timeout h => I h
  | .error => False
  | .done h v => I h ∧ Q h v

/-- Simultaneous recursive-contract soundness, primitive safety, and heap
invariant preservation, for every finite fuel budget. -/
theorem vc_sound (I : HeapInv) (Δ : Specs) (p : Program)
    (bodies : BodiesValid I Δ p) (n : Nat) (c : Cmd) (Q : Post) (ρ : Env) (h : Heap)
    (checked : vc I Δ c Q ρ h) : Good I Q (run n p c ρ h) := by
  induction n generalizing c Q ρ h with
  | zero => cases c <;> exact checked.1
  | succ n ih =>
    cases c with
    | ret e =>
      have hi := checked.1
      have hc := checked.2
      cases he : eval ρ e with
      | none => simp [vc, he] at checked
      | some v => simpa [run, he, Good, vc] using checked
    | letv x e k =>
      have hi := checked.1
      have hc := checked.2
      cases he : eval ρ e with
      | none => simp [vc, he] at checked
      | some v => simpa [run, he] using ih k Q (bind ρ x v) h (by simpa [vc, he] using hc)
    | ite e a b =>
      have hi := checked.1
      have hc := checked.2
      cases he : eval ρ e with
      | none => simp [vc, he] at checked
      | some v =>
        cases v with
        | bool v =>
          cases v <;> simp only [he] at hc <;>
            simpa [run, he] using ih _ Q ρ h hc
        | int v => simp [vc, he] at checked
        | list v => simp [vc, he] at checked
        | pair v w => simp [vc, he] at checked
        | ref l => simp [vc, he] at checked
    | call x f es k =>
      have hi := checked.1
      have hc := checked.2
      cases he : evalArgs ρ es with
      | none => simp [vc, he] at checked
      | some vs =>
        have hc' : (Δ f).pre h vs ∧
            ∀ h' v, I h' → (Δ f).post h vs h' v → vc I Δ k Q (bind ρ x v) h' := by
          simpa [vc, he] using hc
        have callee := ih (p f) ((Δ f).post h vs) (argsEnv vs) h
          (bodies f h vs hi hc'.1)
        cases hr : run n p (p f) (argsEnv vs) h with
        | error => simp [hr, Good] at callee
        | timeout h' => simpa [run, he, hr, Good] using callee
        | done h' v =>
          have hp : I h' ∧ (Δ f).post h vs h' v := by simpa [hr, Good] using callee
          simpa [run, he, hr] using ih k Q (bind ρ x v) h' (hc'.2 h' v hp.1 hp.2)
    | read x r k =>
      have hi := checked.1
      have hc := checked.2
      cases he : eval ρ r with
      | none => simp [vc, he] at checked
      | some v =>
        cases v with
        | ref l =>
          cases hl : h[l]? with
          | none => simp [vc, he, hl] at checked
          | some v => simpa [run, he, hl] using ih k Q (bind ρ x v) h (by simpa [vc, he, hl] using hc)
        | int v => simp [vc, he] at checked
        | bool v => simp [vc, he] at checked
        | list v => simp [vc, he] at checked
        | pair v w => simp [vc, he] at checked
    | write r e k =>
      have hi := checked.1
      have hc := checked.2
      cases hr : eval ρ r with
      | none => simp [vc, hr] at checked
      | some v =>
        cases v with
        | ref l =>
          cases he : eval ρ e with
          | none => simp [vc, hr, he] at checked
          | some v =>
            cases hl : h[l]? with
            | none => simp [vc, hr, he, hl] at checked
            | some old =>
              simpa [run, hr, he, hl] using
                ih k Q ρ (h.set l v) (by simpa [vc, hr, he, hl] using hc)
        | int v => simp [vc, hr] at checked
        | bool v => simp [vc, hr] at checked
        | list v => simp [vc, hr] at checked
        | pair v w => simp [vc, hr] at checked
    | alloc x e k =>
      have hi := checked.1
      have hc := checked.2
      cases he : eval ρ e with
      | none => simp [vc, he] at checked
      | some v =>
        simpa [run, he] using
          ih k Q (bind ρ x (.ref h.length)) (h ++ [v]) (by simpa [vc, he] using hc)

theorem no_runtime_error (I : HeapInv) (Δ : Specs) (p : Program)
    (bodies : BodiesValid I Δ p) (n : Nat) (c : Cmd) (Q : Post) (ρ : Env) (h : Heap)
    (checked : vc I Δ c Q ρ h) : run n p c ρ h ≠ .error := by
  intro bad
  have good := vc_sound I Δ p bodies n c Q ρ h checked
  simp [bad, Good] at good

theorem result_refinement (I : HeapInv) (Δ : Specs) (p : Program)
    (bodies : BodiesValid I Δ p) (n : Nat) (c : Cmd) (Q : Post) (ρ : Env) (h h' : Heap)
    (v : Value) (checked : vc I Δ c Q ρ h) (finished : run n p c ρ h = .done h' v) :
    I h' ∧ Q h' v := by
  have good := vc_sound I Δ p bodies n c Q ρ h checked
  simpa [finished, Good] using good

/-- Entry-point corollary: the caller establishes the initial invariant and
precondition; the body obligations establish the result for every fuel budget. -/
theorem function_sound (I : HeapInv) (Δ : Specs) (p : Program)
    (bodies : BodiesValid I Δ p) (n f : Nat) (h : Heap) (args : List Value)
    (initial : I h) (precondition : (Δ f).pre h args) :
    Good I ((Δ f).post h args) (run n p (p f) (argsEnv args) h) :=
  vc_sound I Δ p bodies n (p f) ((Δ f).post h args) (argsEnv args) h
    (bodies f h args initial precondition)

end LiquidShplait
