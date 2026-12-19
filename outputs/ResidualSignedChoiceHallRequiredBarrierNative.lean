import ResidualSignedChoiceHallRequiredBarrier

namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.RequiredLock

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open OccurrenceBarrier (TwoSlots)
open PairSaturation (options)

set_option maxHeartbeats 1400000

private abbrev N := encNat
private abbrev B := encBool
private abbrev V := encList N
private abbrev M := encPair V V
private abbrev Ms := encList M
private abbrev T := encPair N N
private abbrev Q := encSignQuery
private abbrev C := encCNF

theorem lock_poly : ComputableInPolyTime (fun p : SignQuery × (Nat × Nat) => lock p.1 p.2.1 p.2.2) (encPair Q T) Q := by
  let q := fst Q T
  let h := (snd Q T).fst'
  let z := (snd Q T).snd'
  let names := cons' h (cons' z (const (encOut := V) []))
  let row := names.prod names
  let rest := q.snd'.snd'
  exact (cons' h (cons' z q.fst')).prod ((cons' h (cons' z q.snd'.fst')).prod
    (listAppend' rest (cons' row (cons' row (const (encOut := Ms) [])))))

attribute [local irreducible] OccurrenceBarrier.Connected.connectedImage

private theorem hub_poly : ComputableInPolyTime hub C N := by
  unfold hub
  have read : ComputableInPolyTime (fun q : SignQuery => q.2.1) Q V := (snd V (encPair V Ms)).fst'
  exact unary_to_binary.comp ((length_list N).comp (read.comp OccurrenceBarrier.Connected.connectedImage_poly))

attribute [local irreducible] hub

theorem hardImage_poly : ComputableInPolyTime hardImage C Q := by
  have prep := OccurrenceBarrier.Connected.connectedImage_poly.prod (hub_poly.prod (binary_add' hub_poly (const 1)))
  have composed := lock_poly.comp prep
  exact composed.of_enc_eq (fun _ => rfl)

theorem P_eq_NP_of_required_fixed_solver (ask : SignQuery → Bool)
    (runtime : ComputableInPolyTime ask Q B)
    (correct : ∀ q, TwoSlots q → (∀ i b,options q i b ⊆ q.2.1.toFinset) →
      OptionalSeparator.run q = none → (ask q = true ↔ Feasible q.2.1.toFinset (options q)))
    {Input : Type} (inEncoding : Input ↪ List Bool) : P inEncoding = NP inEncoding := by
  let solve (f : CNF Nat) := if f.all (fun c => decide (c.length ≤ 3)) then ask (hardImage f) else false
  let R := encClause N
  have narrow : ComputableInPolyTime (fun f : CNF Nat => f.all (fun c => decide (c.length ≤ 3))) C B :=
    allWithInput (test := fun (_ : CNF Nat) (row : Clause Nat) => decide (row.length ≤ 3)) id'
      (unary_le' ((length_list (encPair N B)).comp (snd C R)) (const 3))
  have program : ComputableInPolyTime solve C B := narrow.ite (runtime.comp hardImage_poly) (const false)
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider solve program _ inEncoding
  intro f
  have checked : f.all (fun c => decide (c.length ≤ 3)) = true ↔ ∀ c ∈ f,c.length ≤ 3 := by simp [List.all_eq_true]
  change solve f = true ↔ (∀ c ∈ f,c.length ≤ 3) ∧ f.Satisfiable
  rw [← checked]
  by_cases yes : f.all (fun c => decide (c.length ≤ 3)) = true
  · rw [show solve f = ask (hardImage f) from ite_eq_left yes,yes]
    have result := (correct _ (hardImage_twoSlots f) (hardImage_all_required f) (hardImage_fixed f)).trans (hardImage_exact f)
    exact ⟨fun accepted => ⟨rfl,result.mp accepted⟩,fun ⟨_,sat⟩ => result.mpr sat⟩
  · rw [show solve f = false from ite_eq_right yes]
    simp only [yes,false_and,Bool.false_eq_true]

theorem mandatory_examples :
    let positive := OccurrenceBarrier.Connected.twoPositiveRows
    let negative := OccurrenceBarrier.Connected.oppositeRows
    OptionalSeparator.run (hardImage positive) = none ∧ OptionalSeparator.run (hardImage negative) = none ∧
    Feasible (hardImage positive).2.1.toFinset (options (hardImage positive)) ∧
    ¬ Feasible (hardImage negative).2.1.toFinset (options (hardImage negative)) := by
  refine ⟨hardImage_fixed _,hardImage_fixed _,(hardImage_exact _).mpr ?_,?_⟩
  · exact ⟨fun _ => true,by decide +kernel⟩
  · rw [hardImage_exact]
    rintro ⟨a,yes⟩
    cases h : a 2 <;> simp [OccurrenceBarrier.Connected.oppositeRows,h] at yes

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.RequiredLock
