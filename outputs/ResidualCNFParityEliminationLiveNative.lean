import ResidualCNFParityEliminationLive
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort

/-! Charge backward closure and deletion on the binary input. -/
namespace CanonicalResidual.ParityElimination

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev encNames := encList encNat

theorem reverseOrder_poly : ComputableInPolyTime reverseOrder encDefinitions encDefinitions := by
  let ctx := encPair encDefinitions encBinding
  exact insertionSortWithInput (r := fun (_ : List Binding) (a b : Binding) => b.1 ≤ a.1) id'
    (binary_le' (snd ctx encBinding).fst' (fst ctx encBinding).snd'.fst')

theorem markInputs_poly : ComputableInPolyTime (fun p : List Nat × Binding => markInputs p.1 p.2)
    (encPair encNames encBinding) encNames := by
  let names := fst encNames encBinding
  let b := snd encNames encBinding
  exact (contains names b.fst').ite (cons' b.snd'.fst' (cons' b.snd'.snd' names)) names

private theorem markInputs_bits (names : List Nat) (d : Binding) :
    (encNames (markInputs names d)).length ≤ (encNames names).length + (4*(encBinding d).length+2) := by
  have a := (length_le_encPair_left encNat encNat d.2).trans
    (length_le_encPair_right encNat (encPair encNat encNat) d)
  have b := (length_le_encPair_right encNat encNat d.2).trans
    (length_le_encPair_right encNat (encPair encNat encNat) d)
  change (encNat d.2.1).length ≤ (encBinding d).length at a
  change (encNat d.2.2).length ≤ (encBinding d).length at b
  unfold markInputs
  split
  · simp only [encNames,encList_cons,List.length_append,length_frame]
    omega
  · omega

set_option maxHeartbeats 650000 in
theorem neededNames_poly :
    ComputableInPolyTime (fun p : List Binding × List Nat => neededNames p.1 p.2)
      (encPair encDefinitions encNames) encNames := by
  let defs := fst encDefinitions encNames
  let names := snd encDefinitions encNames
  let nested := fst (encPair encBool encNames) encBinding
  have compare := markInputs_poly.comp (nested.snd'.prod (snd (encPair encBool encNames) encBinding))
  have growth := ((PolyBounded.const 4).mul defs.polyBounded_length).add (PolyBounded.const 2)
  exact foldlWith_of_bounded_growth (step := fun _ => markInputs) (const false)
    (reverseOrder_poly.comp defs) names compare growth
    (fun p state binding used => by
      have inInput := (mem_reverseOrder p.1 binding).mp used
      have frame := length_encList_sublist encBinding (List.singleton_sublist.mpr inInput)
      rw [encList_cons,List.length_append,length_frame,encList_nil,List.length_nil,Nat.add_zero] at frame
      have localBound : (encBinding binding).length ≤ (encDefinitions p.1).length := by
        change _ ≤ (encList encBinding p.1).length
        omega
      exact (markInputs_bits state binding).trans (by
        change _ ≤ _ + (4*(encDefinitions p.1).length+2)
        omega))

set_option maxHeartbeats 650000 in
theorem hiddenDefinitions_poly :
    ComputableInPolyTime (fun p : List Binding × CNF Nat => hiddenDefinitions p.1 p.2)
      encProject encDefinitions := by
  let defs := fst encDefinitions encCNF
  have base := (CNF.computableInPolyTime_vars encNat).comp strip_poly
  have marked := neededNames_poly.comp (defs.prod base)
  let b := snd encNames encBinding
  have remove := bool_not.comp (contains (fst encNames encBinding) b.fst')
  exact filterWith remove marked defs

set_option maxHeartbeats 1300000 in
theorem dropUnused_poly : ComputableInPolyTime dropUnused encCNF encCNF := by
  let raw := id' (encIn := encCNF)
  have hidden := hiddenDefinitions_poly.comp (discover_poly.prod raw)
  have input : ComputableInPolyTime (fun f => (hiddenDefinitions (discover f) f,f)) encCNF encProject :=
    hidden.prod raw
  exact (dropAcyclic_poly.comp input).of_enc_eq (fun _ => rfl)

theorem dropUnused_bits (f : CNF Nat) : (encCNF (dropUnused f)).length ≤ (encCNF f).length :=
  length_encList_sublist BatchBinary.encRow (dropUnused_sublist f)

end CanonicalResidual.ParityElimination

#print axioms CanonicalResidual.ParityElimination.neededNames_poly
#print axioms CanonicalResidual.ParityElimination.dropUnused_poly
