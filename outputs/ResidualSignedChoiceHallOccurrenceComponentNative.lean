import ResidualSignedChoiceHallOccurrenceComponentBarrier

namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.OccurrenceComponentCount

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ProjectionWidth.ChoiceHelly.ExistenceBarrier (pad)
open PairSaturation (options)

set_option maxHeartbeats 1400000

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev Q := encSignQuery

private theorem pad_poly : ComputableInPolyTime pad R R := by
  have head := headD (encA := L) (encL := R) ((0,false) : Literal Nat)
  have one := cons' head id'
  have two := cons' head one
  let size := length_list L
  have run := (beq size (const 1)).ite two ((beq size (const 2)).ite one id')
  exact run.of_enc_eq (fun r => by simp [pad,beq_iff_eq])

theorem normalize_poly : ComputableInPolyTime normalize C C :=
  (map pad_poly).comp OccurrenceBarrier.Connected.paddedInput_poly

theorem image_poly : ComputableInPolyTime image C Q :=
  OccurrenceBarrier.fromThreeSAT_poly.comp normalize_poly

theorem P_eq_NP_of_tightClosure_fixed_solver (ask : SignQuery → Bool)
    (runtime : ComputableInPolyTime ask Q B)
    (correct : ∀ q, OccurrenceBarrier.TwoSlots q → (∀ i b,options q i b ⊆ q.2.1.toFinset) →
      TightClosure.run q = none → (ask q = true ↔ Feasible q.2.1.toFinset (options q)))
    {Input : Type} (inEncoding : Input ↪ List Bool) : P inEncoding = NP inEncoding := by
  let decideWidth (f : CNF Nat) := f.all (fun c => decide (c.length ≤ 3))
  let solve (f : CNF Nat) := if decideWidth f then ask (image f) else false
  have checked : ComputableInPolyTime decideWidth C B := allWithInput
    (test := fun (_ : CNF Nat) (r : Clause Nat) => decide (r.length ≤ 3)) id'
    (unary_le' ((length_list L).comp (snd C R)) (const 3))
  have program : ComputableInPolyTime solve C B := checked.ite (runtime.comp image_poly) (const false)
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider solve program _ inEncoding
  intro f
  have shape : decideWidth f = true ↔ ∀ c ∈ f,c.length ≤ 3 := by simp [decideWidth,List.all_eq_true]
  change solve f = true ↔ (∀ c ∈ f,c.length ≤ 3) ∧ f.Satisfiable
  rw [← shape]
  by_cases yes : decideWidth f = true
  · rw [show solve f = ask (image f) from ite_eq_left yes,yes]
    have result := (correct _ (image_twoSlots f) (raw_all_required (normalize f)) (image_fixed (shape.mp yes))).trans
      (image_exact f)
    exact ⟨fun accepted => ⟨rfl,result.mp accepted⟩,fun ⟨_,sat⟩ => result.mpr sat⟩
  · rw [show solve f = false from ite_eq_right yes]
    simp only [yes,false_and,Bool.false_eq_true]

theorem image_comparison :
    let positive := OccurrenceBarrier.Connected.twoPositiveRows
    let negative := OccurrenceBarrier.Connected.oppositeRows
    TightClosure.run (image positive) = none ∧ TightClosure.run (image negative) = none ∧
    Feasible (image positive).2.1.toFinset (options (image positive)) ∧
    ¬ Feasible (image negative).2.1.toFinset (options (image negative)) := by
  refine ⟨image_fixed (by simp [OccurrenceBarrier.Connected.twoPositiveRows]),
    image_fixed (by simp [OccurrenceBarrier.Connected.oppositeRows]),(image_exact _).mpr ?_,?_⟩
  · exact ⟨fun _ => true,by decide +kernel⟩
  · rw [image_exact]
    rintro ⟨a,yes⟩
    cases h : a 2 <;> simp [OccurrenceBarrier.Connected.oppositeRows,h] at yes

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.OccurrenceComponentCount
