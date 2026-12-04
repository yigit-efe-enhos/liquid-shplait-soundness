import LiquidShplait

open LiquidShplait LiquidShplait.Recursive LiquidShplait.Recursive.Examples

def main : IO Unit := do
  IO.println "Generated body obligation for double with n ≥ 0 and result = 2*n"
  IO.println (Export.closedFormula (bodyVC doubleContracts doubleDefs 0))

  let input := argsEnv (values (numVal 4))
  let outcome := run 10 (toProgram doubleDefs) (toCore doubleBody) input []
  IO.println s!"Core execution of double(4) at fuel 10 gives {repr outcome}"

  IO.println "Generated obligation for the claim double(4) = 7"
  IO.println (Export.closedFormula (Recursive.vc doubleContracts doubleFour resultSeven))
