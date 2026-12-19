import ResidualUnitBankAdaptiveSharedGateMajorityPocketSparseClosure

namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor.SparseClosure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 660000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev C := encCNF
private abbrev B := encBool
private abbrev K := encList N
private abbrev L := BatchBinary.encLit
private abbrev Q := encPair K C

theorem scheduled_poly : ComputableInPolyTime (fun p : List Nat × CNF Nat => scheduled p.1 p.2) Q K := by
  exact filterWithInput (test := fun (p : List Nat × CNF Nat) v => !p.1.contains v)
    (PrivatePairBatch.schedule_poly.comp (snd K C))
    (bool_not.comp (contains (fst Q N).fst' (snd Q N)))

theorem sweep_poly : ComputableInPolyTime (fun p : List Nat × CNF Nat => sweep p.1 p.2) Q C :=
  PrivatePairBatch.process_poly.comp ((snd K C).prod scheduled_poly)

theorem sweep_encoding (ps : List Nat) (f : CNF Nat) : (C (sweep ps f)).length ≤ (C f).length :=
  PrivatePairBatch.process_encoding _ _

theorem close_poly : ComputableInPolyTime close Q C := by
  have fuel := (length_list N).comp ((CNF.computableInPolyTime_distinctVars N).comp (snd K C))
  have advance : ComputableInPolyTime (fun p : (List Nat × CNF Nat) × CNF Nat => sweep p.1.1 p.2)
      (encPair Q C) C := sweep_poly.comp ((fst Q C).fst'.prod (snd Q C))
  exact iterateWithInput_of_bounded_growth (step := fun (p : List Nat × CNF Nat) f => sweep p.1 f) fuel (snd K C) advance
    (growth := fun _ => 0) ⟨.const 0,fun p f => by simpa only [Nat.add_zero] using sweep_encoding p.1 f⟩

theorem answer_poly : ComputableInPolyTime answer (encPair C (encPair L L)) (encOption B) := by
  have clean := close_poly.comp ((const ([] : List Nat)).prod PairCofactor.cofactor_poly)
  exact BinaryTorsoPath.Mixed.orElse_poly (PairCofactor.run_poly.comp clean) Contraction.answer_poly

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor.SparseClosure
