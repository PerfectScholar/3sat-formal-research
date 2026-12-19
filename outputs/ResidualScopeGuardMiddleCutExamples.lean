import ResidualScopeGuardMiddleCutConvergence

/-! Compare conditional endpoint replacement with a middle cut that is required. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.Examples

open Cslib.Logic.PL

def gate (l r z : Nat) : CNF Nat :=
  [[(l,false),(r,true)],[(l,false),(2,true)],[(l,true),(r,false),(z,true)],[(r,true),(3,true)]]

def firstPair : Anchors := ((0,true),(1,true))
def secondPair : Anchors := ((5,true),(6,true))

def partition : CNF Nat := [[(0,true),(1,true)],[(2,true)],[(3,true)],[(4,true)],[(5,true),(6,true)]]

def exteriorGate : CNF Nat := [[(5,false),(6,true)],[(5,false),(2,true)],[(6,true),(3,true)]]

def conditional : GuardManyChains.Instance := (ban secondPair :: (gate 0 1 4 ++ exteriorGate),partition)

def indispensable : GuardManyChains.Instance := (gate 0 1 4 ++ exteriorGate,partition)

private def onlyEarly (v : Nat) : Bool := v == 1 || v == 2 || v == 4 || v == 5 || v == 6
private def onlyLate (v : Nat) : Bool := v == 1 || v == 3 || v == 4
private def onlyMiddle (v : Nat) : Bool := v == 1 || v == 4 || v == 6

theorem shaped_controls : GuardManyChains.Shape conditional ∧ GuardManyChains.Shape indispensable := by
  exact ⟨(GuardManyChains.shapeCheck_exact _).mp (by decide +kernel),(GuardManyChains.shapeCheck_exact _).mp (by decide +kernel)⟩

theorem neither_fixed_endpoint_suffices :
    conditional.1.eval onlyEarly = true ∧ conditional.1.eval onlyLate = true ∧
    (ban firstPair).eval onlyEarly = false ∧ (ban firstPair).eval onlyLate = false ∧
    (sectionAt (conditional.1,firstPair) false false).eval onlyEarly = false ∧
    (sectionAt (conditional.1,firstPair) true true).eval onlyLate = false := by
  decide +kernel

theorem middle_only_exterior : indispensable.1.eval onlyMiddle = true ∧
    (ban firstPair).eval onlyMiddle = false ∧
    (sectionAt (indispensable.1,firstPair) true true).eval onlyMiddle = false ∧
    (sectionAt (indispensable.1,firstPair) false false).eval onlyMiddle = false := by
  decide +kernel

theorem context_changes_removability :
    removable (conditional.1,firstPair) = true ∧ removable (indispensable.1,firstPair) = false := by
  decide +kernel

theorem conditional_normalizes : normalize conditional = ban firstPair :: conditional.1 := by
  have listed : schedule conditional = [firstPair,secondPair,firstPair,secondPair] := by decide +kernel
  have missing : ban firstPair ∉ conditional.1 := by decide +kernel
  have existing : ban secondPair ∈ conditional.1 := by decide +kernel
  simp [normalize,listed,add,missing,existing,context_changes_removability.1]

theorem conditional_decided : solve conditional = some true := by
  let f : CNF Nat := ban firstPair :: conditional.1
  have widths : ∀ r ∈ f,r.length ≤ 3 := by decide +kernel
  have prefixRows : ∀ r ∈ f,r.length = 3 → r.take 2 ∈ f := by decide +kernel
  have ready := binary_finish_from_prefixes f widths (fun a b c used => prefixRows [a,b,c] used rfl)
  have accepted : (solve conditional).isSome = true := by
    unfold solve
    rw [conditional_normalizes]
    exact ready
  obtain ⟨b,result⟩ := Option.isSome_iff_exists.mp accepted
  exact ((solve_exact result).mpr ⟨onlyEarly,neither_fixed_endpoint_suffices.1⟩) ▸ result

theorem indispensable_normalizes_to_self : normalize indispensable = indispensable.1 := by
  have listed : schedule indispensable = [firstPair,secondPair,firstPair,secondPair] := by decide +kernel
  have blocked : removable (indispensable.1,secondPair) = false := by decide +kernel
  simp [normalize,listed,add,context_changes_removability.2,blocked]

def cascade : GuardManyChains.Instance :=
  ([(7,false)] :: gate 0 1 4 ++ gate 5 6 7,partition ++ [[(7,true)]])

def oneSweep : CNF Nat := (candidates cascade).foldl add cascade.1

/-- info: (false, true, true) -/
#guard_msgs in
#eval (oneSweep.contains (ban firstPair),oneSweep.contains (ban secondPair),
  (normalize cascade).contains (ban firstPair))

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.Examples
