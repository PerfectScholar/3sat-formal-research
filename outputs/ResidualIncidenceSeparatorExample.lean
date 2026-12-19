import ResidualIncidenceSeparator
import ResidualSeparatorJoinedBackground

namespace CanonicalResidual.FourCube.Separator.Examples

open Cslib.Logic.PL ProjectionWidth
open BoundaryStates (Fits MajorityClosed majority)

private def rawPart (x y : Bool) (t : Clause Nat) : CNF Nat := t.map fun l => [(4,!x),(5,!y),l]

private def raw (sign : Bool) : CNF Nat :=
  let p := connected sign
  let t := p.2.2
  rawPart false false t.1 ++ rawPart false true t.2.1 ++
    rawPart true false t.2.2.1 ++ rawPart true true t.2.2.2 ++ p.1 ++ p.2.1

set_option maxRecDepth 18000 in
theorem raw_extracts (sign : Bool) : IncidenceGuarded.query (raw sign,4,5) = connected sign := by
  cases sign <;> rfl

private theorem raw_ready : IncidenceSaturated.ready (raw true,4,5) = true := by decide +kernel

theorem raw_old_projection_declines : IncidenceComponentFrames.compile (raw true,4,5) = none := by
  simp [IncidenceComponentFrames.compile,raw_ready,raw_extracts,ComponentFrames.synth,ComponentFrames.attempt,prior_over_budget]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5500000 in
private theorem only_two_name_zone : (IncidenceAutarky.zones (raw true)).filter
    (fun ns => ns.length == 2) = [[4,5]] := by
  decide +kernel

theorem raw_old_binary_declines : IncidenceComponentFrames.binary (raw true) = none := by
  apply List.findSome?_eq_none_iff.mpr
  intro ns listed
  by_cases pair : ns.length = 2
  · have found : ns ∈ (IncidenceAutarky.zones (raw true)).filter (fun ns => ns.length == 2) :=
      List.mem_filter.mpr ⟨listed,by simpa only [beq_iff_eq] using pair⟩
    have eq := List.mem_singleton.mp (only_two_name_zone ▸ found)
    subst ns
    simp [IncidenceComponentFrames.entry,raw_old_projection_declines]
  · simp [IncidenceComponentFrames.entry,pair]

private def high (bits : List Nat) (v : Nat) : Bool := decide (9 ≤ v) || bits.contains v

theorem raw_recovers : IncidenceSeparator.binary (raw true) = some true := by
  obtain ⟨g,compiled⟩ := positive_compiled
  have reduced : IncidenceSeparator.compile (raw true,4,5) =
      some (IncidenceGuarded.fix (raw true,4,5) g) := by
    simp [IncidenceSeparator.compile,raw_ready,raw_extracts,compiled]
  have zone : [4,5] ∈ IncidenceAutarky.zones (raw true) := by decide +kernel
  have worked : IncidenceSeparator.entry (raw true,[4,5]) =
      some (Cslib.Complexity.TwoSAT.solve (IncidenceGuarded.fix (raw true,4,5) g)) := by
    change (IncidenceSeparator.compile (raw true,4,5)).map Cslib.Complexity.TwoSAT.solve = _
    rw [reduced]
    rfl
  have sat : (raw true).Satisfiable := ⟨high [0,1,4,6],by decide +kernel⟩
  have result := (IncidenceSeparator.entry_exact (p := (raw true,[4,5])) worked).mpr sat
  exact IncidenceSeparator.binary_of_entry zone (by simpa only [result] using worked)

theorem raw_staged : IncidenceSeparator.probe 1 (raw true) = some true :=
  IncidenceSeparator.probe_of_binary raw_recovers

private def holdsTest (q : Guarded.Query) (a : Nat → Bool) : Bool :=
  q.1.eval a && q.2.1.eval a && (terms q.2.2).any (fun t => t.all (Literal.eval a))

private theorem holdsTest_iff (q : Guarded.Query) (a : Nat → Bool) :
    holdsTest q a = true ↔ Guarded.Holds q a := by
  have test (t : Clause Nat) : t.all (Literal.eval a) = true ↔ Fits a t := by
    simp [Fits,List.all_eq_true,Literal.eval_eq_true_iff]
  simp only [holdsTest,Guarded.Holds,Models,Bool.and_eq_true,List.any_eq_true,test,and_assoc]

private theorem flipped_not_majority : ¬ MajorityClosed (Guarded.Holds (connected false)) := by
  intro closed
  let a := high [0,1,6]
  let b := high [2,6]
  let c := high [0,3,6]
  have found := closed a b c ((holdsTest_iff ..).mp (by decide +kernel))
    ((holdsTest_iff ..).mp (by decide +kernel)) ((holdsTest_iff ..).mp (by decide +kernel))
  have wrong : holdsTest (connected false) (fun v => majority (a v) (b v) (c v)) = false := by
    decide +kernel
  exact Bool.false_ne_true (wrong.symm.trans ((holdsTest_iff ..).mpr found))

theorem flipped_declines : synth (connected false) = none := by
  cases h : synth (connected false) with
  | none => rfl
  | some g =>
    obtain ⟨thin,meaning⟩ := synth_exact h
    apply (flipped_not_majority ?_).elim
    intro a b c ha hb hc
    exact (meaning _).mp (BinaryCoreSummary.widthTwo_majority _ thin a b c
      ((meaning _).mpr ha) ((meaning _).mpr hb) ((meaning _).mpr hc))

theorem flipped_no_binary (g : CNF Nat) (thin : Context.Binary g) :
    ¬ ∀ a,GuardedCoreProjection.Projects g (Guarded.scope (connected false)) a ↔ Guarded.Holds (connected false) a :=
  decline_no_binary (connected_ready false) flipped_declines g thin

end CanonicalResidual.FourCube.Separator.Examples
