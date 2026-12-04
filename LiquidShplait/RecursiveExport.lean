import LiquidShplait.RecursiveFrontend

/-! A diagnostic SMT-LIB-like printer for inspecting generated formulas.
Printing and an external solver are not used in any proof. No theorem about the
SMT text or an external solver is asserted. Variable indices are scope levels;
each universal binder appends a fresh name. -/
namespace LiquidShplait.Recursive.Export

def numeral (i : Int) : String :=
  if i < 0 then "(- " ++ toString i.natAbs ++ ")" else toString i.natAbs

def app (name : String) (args : List String) : String :=
  "(" ++ name ++ (if args.isEmpty then "" else " " ++ String.intercalate " " args) ++ ")"

def term {n : Nat} : Term n → String
  | .var i => "v" ++ toString i.val
  | .lit i => numeral i
  | .add a b => app "+" [term a, term b]
  | .sub a b => app "-" [term a, term b]
  | .scale k a => app "*" [numeral k, term a]

def test {n : Nat} : Test n → String
  | .truth => "true"
  | .eq a b => app "=" [term a, term b]
  | .le a b => app "<=" [term a, term b]
  | .not p => app "not" [test p]
  | .and p q => app "and" [test p, test q]
  | .imp p q => app "=>" [test p, test q]

def formula {n : Nat} : Formula n → String
  | .atom p => test p
  | .and p q => app "and" [formula p, formula q]
  | .imp p q => app "=>" [formula p, formula q]
  | .all p => "(forall ((v" ++ toString n ++ " Int)) " ++ formula p ++ ")"

def closedFormula {n : Nat} (q : Formula n) : String :=
  if n = 0 then formula q else
    "(forall (" ++ String.intercalate " "
      ((List.range n).map (fun i => "(v" ++ toString i ++ " Int)")) ++ ") " ++ formula q ++ ")"

def obligations {k : Nat} {arity : Fin k → Nat}
    (cs : Contracts arity) (defs : Defs arity) : List String :=
  List.ofFn (fun f => closedFormula (bodyVC cs defs f))

end LiquidShplait.Recursive.Export
