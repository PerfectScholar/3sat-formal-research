import ResidualSignedChoiceHallConnectedBarrier

namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.OccurrenceBarrier.Connected

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1250000

private abbrev N := encNat
private abbrev B := encBool
private abbrev V := encList N
private abbrev M := encPair V V
private abbrev Ms := encList M
private abbrev P := encSignQuery
private abbrev C := encCNF

theorem addSlot_poly : ComputableInPolyTime (fun p : Nat × List Nat => addSlot p.1 p.2) (encPair N V) V := by
  let slot := fst N V
  let menu := snd N V
  have count := (length_list N).comp ((AutarkyProfile.dedup_poly N).comp menu)
  have decideSlot := (unary_le' count (const 1)).ite (cons' slot menu) menu
  apply decideSlot.of_enc_eq
  intro p
  by_cases short : p.2.dedup.length ≤ 1 <;> simp [addSlot,short]

theorem attach_poly : ComputableInPolyTime attach P P := by
  let q := fst P M
  let row := snd P M
  let keep := snd V (encPair V Ms)
  have h := unary_to_binary.comp ((length_list N).comp keep.fst')
  have both : ComputableInPolyTime (fun p : SignQuery × (List Nat × List Nat) =>
      (addSlot p.1.2.1.length p.2.1,addSlot p.1.2.1.length p.2.2)) (encPair P M) M :=
    (addSlot_poly.comp ((h.comp q).prod row.fst')).prod (addSlot_poly.comp ((h.comp q).prod row.snd'))
  have placed := mapWithInput
    (f := fun (p : SignQuery) (row : List Nat × List Nat) =>
      (addSlot p.2.1.length row.1,addSlot p.2.1.length row.2)) keep.snd' both
  exact (cons' h (fst V (encPair V Ms))).prod (keep.fst'.prod placed)

theorem nonemptyInput_poly : ComputableInPolyTime nonemptyInput C C := by
  let R := encClause N
  have isEmpty : ComputableInPolyTime List.isEmpty R B :=
    (beq (id' (encIn := R)) (const [])).of_enc_eq (fun r => by cases r <;> rfl)
  have empty := anyWithInput (test := fun (_ : CNF Nat) (r : Clause Nat) => r.isEmpty) id'
    (isEmpty.comp (snd C R))
  exact empty.ite (const [[(0,false)],[(0,true)]]) id'

theorem paddedInput_poly : ComputableInPolyTime paddedInput C C := cons' (const taut) nonemptyInput_poly

theorem connectedImage_poly : ComputableInPolyTime connectedImage C P :=
  attach_poly.comp (fromThreeSAT_poly.comp paddedInput_poly)

theorem P_eq_NP_of_component_fixed_solver (ask : SignQuery → Bool)
    (runtime : ComputableInPolyTime ask P B)
    (correct : ∀ q, TwoSlots q → DeficitComponents.run q = none →
      (ask q = true ↔ Feasible q.2.1.toFinset (PairSaturation.options q)))
    {Input : Type} (inEncoding : Input ↪ List Bool) : Cslib.Complexity.P inEncoding = NP inEncoding := by
  let solve (f : CNF Nat) := if f.all (fun c => decide (c.length ≤ 3)) then ask (connectedImage f) else false
  let R := encClause N
  have narrow : ComputableInPolyTime (fun f : CNF Nat => f.all (fun c => decide (c.length ≤ 3))) C B :=
    allWithInput (test := fun (_ : CNF Nat) (row : Clause Nat) => decide (row.length ≤ 3)) id'
      (unary_le' ((length_list (encPair N B)).comp (snd C R)) (const 3))
  have program : ComputableInPolyTime solve C B := narrow.ite (runtime.comp connectedImage_poly) (const false)
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider solve program _ inEncoding
  intro f
  have checked : f.all (fun c => decide (c.length ≤ 3)) = true ↔ ∀ c ∈ f,c.length ≤ 3 := by
    simp [List.all_eq_true]
  change solve f = true ↔ (∀ c ∈ f,c.length ≤ 3) ∧ f.Satisfiable
  rw [← checked]
  by_cases yes : f.all (fun c => decide (c.length ≤ 3)) = true
  · rw [show solve f = ask (connectedImage f) from ite_eq_left yes,yes]
    have result := (correct _ (connectedImage_twoSlots f) (connectedImage_fixed f)).trans (connectedImage_exact f)
    exact ⟨fun accepted => ⟨rfl,result.mp accepted⟩,fun ⟨_,sat⟩ => result.mpr sat⟩
  · rw [show solve f = false from ite_eq_right yes]
    simp only [yes,false_and,Bool.false_eq_true]

def twoPositiveRows : CNF Nat := [[(2,true)],[(2,true)]]

def oppositeRows : CNF Nat := [[(2,true)],[(2,false)]]

theorem fixed_comparison :
    DeficitComponents.run (connectedImage twoPositiveRows) = none ∧
    DeficitComponents.run (connectedImage oppositeRows) = none ∧
    Feasible (connectedImage twoPositiveRows).2.1.toFinset (PairSaturation.options (connectedImage twoPositiveRows)) ∧
    ¬ Feasible (connectedImage oppositeRows).2.1.toFinset (PairSaturation.options (connectedImage oppositeRows)) := by
  refine ⟨connectedImage_fixed _,connectedImage_fixed _,(connectedImage_exact _).mpr ?_,?_⟩
  · exact ⟨fun _ => true,by decide +kernel⟩
  · rw [connectedImage_exact]
    rintro ⟨a,yes⟩
    cases h : a 2 <;> simp [oppositeRows,h] at yes

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.OccurrenceBarrier.Connected
