import ResidualLinearPacketSyndromeFanoMenus

open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives (allEdges)
open FanoMenus
open BooleanWitnessAlgebra.Conditional.Syndrome

#eval (allEdges (menus false)).length
#eval (Closure.staged (menus false) == expected false,
  Closure.staged (menus true) == expected true)
#eval (PairClosure.regularize (expected false) == expected false, PairClosure.quiet (expected false))
