import ResidualSignedTwoSlackNative
import ResidualSignedSingleSlackBarrier

namespace CanonicalResidual.SignedKernelAutarky.TwoSlack

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SingleSlack (hardImage hardImage_no_direction hardImage_sat hardImage_width)
open CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier.GraphImage.Recovery (flip)

theorem hardImage_unmarked (f : CNF Nat) (reserved : List Nat) : marked (hardImage f,reserved) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro v hv
  obtain ⟨x,ok,nonzero⟩ := (marked_exact _ _).mp hv
  have inside : v ∈ columns (hardImage f,reserved) := by
    by_contra absent
    exact nonzero (interpret_outside _ _ absent)
  exact nonzero (hardImage_no_direction (admissible_nonnegative ok) v
    (CNF.mem_distinctVars.mp (List.mem_filter.mp inside).1))

theorem hardImage_fixed (f : CNF Nat) (reserved : List Nat) : erase (hardImage f,reserved) = hardImage f := by
  simp [erase,hardImage_unmarked]

private theorem hardImage_poly : ComputableInPolyTime hardImage encCNF encCNF := by
  let L := BatchBinary.encLit
  have flipPoly : ComputableInPolyTime flip L L := (fst encNat encBool).prod (bool_not.comp (snd encNat encBool))
  have copy := map (map flipPoly)
  exact (listAppend' id' copy).comp DenseLinearPadding.pad_poly

def FixedSAT : Set (CNF Nat) := {f | marked (f,[]) = [] ∧ f ∈ ThreeSAT}

theorem fixed_complete : NPComplete encCNF FixedSAT := by
  let guard (f : CNF Nat) := (marked (f,[])).isEmpty
  have guardPoly : ComputableInPolyTime guard encCNF encBool :=
    (listIsEmpty' encNat).comp (marked_poly.comp (id'.prod (const [])))
  have memNP : FixedSAT ∈ NP encCNF := mem_NP_of_guard (c := guard) guardPoly ThreeSAT_npComplete.1
    (fun f => by simp [guard,FixedSAT])
  have hard : NPHard encCNF FixedSAT := NAEThreeSAT_npHard.trans ⟨hardImage,hardImage_poly,fun f => by
    change ((∀ c ∈ f,c.length ≤ 3) ∧ f.NAESatisfiable) ↔
      marked (hardImage f,[]) = [] ∧ ((∀ c ∈ hardImage f,c.length ≤ 3) ∧ (hardImage f).Satisfiable)
    simp [hardImage_unmarked,hardImage_width,hardImage_sat]⟩
  exact ⟨memNP,hard⟩

#print axioms hardImage_fixed
#print axioms fixed_complete

end CanonicalResidual.SignedKernelAutarky.TwoSlack
