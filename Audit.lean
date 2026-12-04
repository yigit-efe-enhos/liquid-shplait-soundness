import LiquidShplait

-- Core
#print axioms LiquidShplait.vc_sound
#print axioms LiquidShplait.no_runtime_error
#print axioms LiquidShplait.result_refinement
#print axioms LiquidShplait.function_sound

-- RecursiveLogic
#print axioms LiquidShplait.Recursive.extend_castSucc
#print axioms LiquidShplait.Recursive.extend_last
#print axioms LiquidShplait.Recursive.Term.eval_inst
#print axioms LiquidShplait.Recursive.Term.eval_weaken
#print axioms LiquidShplait.Recursive.Test.eval_inst
#print axioms LiquidShplait.Recursive.liftSub_eval
#print axioms LiquidShplait.Recursive.Formula.holds_inst
#print axioms LiquidShplait.Recursive.Formula.holds_weaken
#print axioms LiquidShplait.Recursive.Formula.holds_replaceLast
#print axioms LiquidShplait.Recursive.Formula.holds_liftPost

-- RecursiveVC
#print axioms LiquidShplait.Recursive.envRel_extend
#print axioms LiquidShplait.Recursive.eval_toExpr
#print axioms LiquidShplait.Recursive.eval_toTest
#print axioms LiquidShplait.Recursive.evalArgs_toCore
#print axioms LiquidShplait.Recursive.argsEnv_values
#print axioms LiquidShplait.Recursive.values_inj
#print axioms LiquidShplait.Recursive.vc_toCore
#print axioms LiquidShplait.Recursive.validBodies_toCore
#print axioms LiquidShplait.Recursive.entry_sound
#print axioms LiquidShplait.Recursive.recursive_function_sound
#print axioms LiquidShplait.Recursive.entry_no_error
#print axioms LiquidShplait.Recursive.entry_result

-- RecursiveSemantics
#print axioms LiquidShplait.Recursive.codeRun_correct
#print axioms LiquidShplait.Recursive.typed_core_no_error

-- RecursiveFrontend
#print axioms LiquidShplait.Recursive.resolveName_exact
#print axioms LiquidShplait.Recursive.resolveName_unknown
#print axioms LiquidShplait.Recursive.checkedCall_unknown
#print axioms LiquidShplait.Recursive.checkedCall_wrong_arity
#print axioms LiquidShplait.Recursive.checkedCall_exact
#print axioms LiquidShplait.Recursive.checkedCall_name_and_arity
#print axioms LiquidShplait.Recursive.compiledBodies_lookup
#print axioms LiquidShplait.Recursive.compiledBodies_length
#print axioms LiquidShplait.Recursive.generatedObligations_lookup

-- RecursiveExamples
#print axioms LiquidShplait.Recursive.Examples.double_valid
#print axioms LiquidShplait.Recursive.Examples.double_sound
#print axioms LiquidShplait.Recursive.Examples.double_terminates
#print axioms LiquidShplait.Recursive.Examples.mutual_valid
#print axioms LiquidShplait.Recursive.Examples.badCall_rejected
#print axioms LiquidShplait.Recursive.Examples.badResult_rejected
#print axioms LiquidShplait.Recursive.Examples.shadow_valid
#print axioms LiquidShplait.Recursive.Examples.loop_valid
#print axioms LiquidShplait.Recursive.Examples.loop_timeout
#print axioms LiquidShplait.Recursive.Examples.capture_free_example
#print axioms LiquidShplait.Recursive.Examples.double_core_total
#print axioms LiquidShplait.Recursive.Examples.mutual_sound
#print axioms LiquidShplait.Recursive.Examples.wrongRecursiveResult_rejected
#print axioms LiquidShplait.Recursive.Examples.frozenCall_valid
#print axioms LiquidShplait.Recursive.Examples.unknownFunction_rejected
#print axioms LiquidShplait.Recursive.Examples.wrongArity_rejected
