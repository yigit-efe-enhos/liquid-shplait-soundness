import LiquidShplait.RecursiveVC

/-! Checked construction of calls from numeric names and lists, and explicit
enumeration of finite function tables. This is not a Shplait text parser. -/
namespace LiquidShplait.Recursive

def resolveName (count name : Nat) : Option (Fin count) :=
  if h : name < count then some ⟨name, h⟩ else none

theorem resolveName_exact {count name : Nat} {f : Fin count}
    (h : resolveName count name = some f) : f.val = name := by
  unfold resolveName at h
  split at h
  · cases h; rfl
  · contradiction

theorem resolveName_unknown {count name : Nat} (h : count ≤ name) :
    resolveName count name = none := by
  simp [resolveName, Nat.not_lt.mpr h]

def checkedCall {k n : Nat} (arity : Fin k → Nat) (name : Nat)
    (args : List (Term n)) (body : Code arity (n + 1)) : Option (Code arity n) :=
  if hf : name < k then
    let f : Fin k := ⟨name, hf⟩
    if ha : args.length = arity f then
      some (.call f (fun i => args[i.val]'(by rw [ha]; exact i.isLt)) body)
    else none
  else none

/-- Numeric names are checked, never silently reduced modulo the function count. -/
theorem checkedCall_unknown {k n : Nat} (arity : Fin k → Nat) (name : Nat)
    (args : List (Term n)) (body : Code arity (n + 1)) (h : k ≤ name) :
    checkedCall arity name args body = none := by
  simp [checkedCall, Nat.not_lt.mpr h]

theorem checkedCall_wrong_arity {k n : Nat} (arity : Fin k → Nat) (f : Fin k)
    (args : List (Term n)) (body : Code arity (n + 1)) (h : args.length ≠ arity f) :
    checkedCall arity f.val args body = none := by
  simp [checkedCall, f.isLt, h]

theorem checkedCall_exact {k n : Nat} (arity : Fin k → Nat) (f : Fin k)
    (args : Fin (arity f) → Term n) (body : Code arity (n + 1)) :
    checkedCall arity f.val (List.ofFn args) body = some (.call f args body) := by
  simp [checkedCall, f.isLt]

theorem checkedCall_name_and_arity {k n : Nat} (arity : Fin k → Nat) (name : Nat)
    (args : List (Term n)) (body : Code arity (n + 1)) (out : Code arity n)
    (h : checkedCall arity name args body = some out) :
    ∃ f : Fin k, f.val = name ∧ args.length = arity f := by
  unfold checkedCall at h
  split at h
  · rename_i hf
    dsimp only at h
    split at h
    · rename_i ha
      exact ⟨⟨name, hf⟩, rfl, ha⟩
    · contradiction
  · contradiction

/-- Concrete finite Core syntax: every call's argument tuple is enumerated to a
list by toCore, and the top-level table is enumerated here. -/
def compiledBodies {k : Nat} {arity : Fin k → Nat} (defs : Defs arity) : List Cmd :=
  List.ofFn (fun f => toCore (defs f))

theorem compiledBodies_lookup {k : Nat} {arity : Fin k → Nat} (defs : Defs arity)
    (f : Fin k) : (compiledBodies defs)[f.val]? = some (toCore (defs f)) := by
  simp [compiledBodies]

theorem compiledBodies_length {k : Nat} {arity : Fin k → Nat} (defs : Defs arity) :
    (compiledBodies defs).length = k := by simp [compiledBodies]

/-- Data-only enumeration of the finite generated formula family. -/
def generatedObligations {k : Nat} {arity : Fin k → Nat}
    (cs : Contracts arity) (defs : Defs arity) : List ((n : Nat) × Formula n) :=
  List.ofFn (fun f => ⟨arity f, bodyVC cs defs f⟩)

theorem generatedObligations_lookup {k : Nat} {arity : Fin k → Nat}
    (cs : Contracts arity) (defs : Defs arity) (f : Fin k) :
    (generatedObligations cs defs)[f.val]? = some ⟨arity f, bodyVC cs defs f⟩ := by
  simp [generatedObligations]

example : resolveName 2 2 = none := rfl
example : resolveName 2 1 = some 1 := rfl

end LiquidShplait.Recursive
