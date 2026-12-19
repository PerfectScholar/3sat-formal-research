import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmOffsetHybridNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

def normalizedHybridSample (rs : Ramps) (bs : Charges) : Option Bool :=
  let core := coreBlock rs bs
  if zeroCoreGate rs bs && gapWindowGate rs core then
    match offsetHybridSample rs core with
    | some b=>some b
    | none=>offsetHybridSample rs bs
  else some false

theorem normalized_hybrid_sample_exact {rs : Ramps} {bs : Charges} {o : Bool}
    (unique : (bs.map Prod.fst).Nodup) (hit : normalizedHybridSample rs bs=some o) :
    o=true↔SampleFits rs bs := by
  let core := coreBlock rs bs
  have gate := zero_core_gate_exact (rs:=rs) unique
  by_cases passed : zeroCoreGate rs bs && gapWindowGate rs core
  · have yes : zeroCoreGate rs bs=true ∧ gapWindowGate rs core=true := by
      simpa only [Bool.and_eq_true] using passed
    cases h : offsetHybridSample rs core with
    | none =>
      exact offset_hybrid_sample_exact unique (by simpa [normalizedHybridSample,core,passed,h] using hit)
    | some b =>
      have eq : b=o := by simpa [normalizedHybridSample,core,passed,h] using hit
      rw [← eq,offset_hybrid_sample_exact (core_block_labels_nodup unique) h,gate]
      exact ⟨fun fit=>⟨yes.1,fit⟩,And.right⟩
  · have eq : false=o := by simpa [normalizedHybridSample,core,passed] using hit
    rw [← eq]
    exact ⟨fun no=>by contradiction,fun fit=>False.elim (passed (by
      simp only [Bool.and_eq_true]
      exact ⟨(gate.mp fit).1,gap_window_gate_necessary (gate.mp fit).2 (core_block_labels_nodup unique)⟩))⟩

theorem normalized_hybrid_preserves {rs : Ramps} {bs : Charges} {o : Bool}
    (unique : (bs.map Prod.fst).Nodup) (hit : offsetHybridSample rs bs=some o) :
    normalizedHybridSample rs bs=some o := by
  let core := coreBlock rs bs
  by_cases passed : zeroCoreGate rs bs && gapWindowGate rs core
  · cases h : offsetHybridSample rs core with
    | none => simpa [normalizedHybridSample,core,passed,h] using hit
    | some b =>
      have proof : normalizedHybridSample rs bs=some b := by simp [normalizedHybridSample,core,passed,h]
      have a := offset_hybrid_sample_exact unique hit
      have c := normalized_hybrid_sample_exact unique proof
      have eq : b=o := by cases b <;> cases o <;> simp_all
      simpa [eq] using proof
  · have proof : normalizedHybridSample rs bs=some false := by simp [normalizedHybridSample,core,passed]
    have a := offset_hybrid_sample_exact unique hit
    have c := normalized_hybrid_sample_exact unique proof
    have eq : false=o := by cases o <;> simp_all
    rwa [eq] at proof

private abbrev N := encNat
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev D := encPair N I
private abbrev Ds := encList D
private abbrev R := encList (encPair N N)
private abbrev A := encPair R Ds
private abbrev OB := encOption B

theorem normalized_hybrid_sample_poly :
    ComputableInPolyTime (fun p : Ramps×Charges=>normalizedHybridSample p.1 p.2) A OB := by
  let core := core_block_poly
  let rs := fst R Ds
  let gate := bool_and' zero_core_gate_poly (gap_window_gate_poly.comp (rs.prod core))
  let first := offset_hybrid_sample_poly.comp (rs.prod core)
  let y := (optionSome B).comp (snd A B)
  let decide := optionElimWithInput (body := fun (_ : Ramps×Charges) b=>some b) first offset_hybrid_sample_poly y
  exact (gate.ite decide (const (some false))).of_enc_eq (fun p=>by
    unfold normalizedHybridSample
    change OB (if (zeroCoreGate p.1 p.2 && gapWindowGate p.1 (coreBlock p.1 p.2)) then
      match offsetHybridSample p.1 (coreBlock p.1 p.2) with
      | some b=>some b
      | none=>offsetHybridSample p.1 p.2
      else some false) =
      OB (if (zeroCoreGate p.1 p.2 && gapWindowGate p.1 (coreBlock p.1 p.2)) then
        (offsetHybridSample p.1 (coreBlock p.1 p.2)).elim (offsetHybridSample p.1 p.2) some else some false)
    cases (zeroCoreGate p.1 p.2 && gapWindowGate p.1 (coreBlock p.1 p.2)) <;>
      cases offsetHybridSample p.1 (coreBlock p.1 p.2) <;> rfl)

#print axioms normalized_hybrid_sample_exact
#print axioms normalized_hybrid_preserves
#print axioms normalized_hybrid_sample_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

