import ResidualIncidenceRecursiveSeparator
import ResidualRecursiveSeparatorTwoHubs

namespace CanonicalResidual.FourCube.RecursiveSeparator.Examples

open Cslib.Logic.PL ProjectionWidth

private theorem present_root : ComponentFrames.frame doubleJoined ∈ ComponentFrames.parts doubleJoined := by
  have joined : connectedBy (ComponentFrames.frame doubleJoined) 7 = true := by decide +kernel
  have ne : ComponentFrames.noEmpty (ComponentFrames.frame doubleJoined) = true := by decide +kernel
  exact (single_part joined ne _).mpr rfl

private theorem former_plan_none : Separator.plan (ComponentFrames.frame doubleJoined) = none := by
  have no : PackedCover.room (ComponentFrames.localInput (ComponentFrames.frame doubleJoined)) = false := by
    decide +kernel
  simp [Separator.plan,no,single_cut_unavailable]

private theorem former_reject {q : Guarded.Query} {p : Unate.Phases}
    (member : p ∈ ComponentFrames.parts q) (no : Separator.plan p = none) : Separator.synth q = none := by
  have fails : Separator.test (q,Separator.plans q) ≠ true := by
    intro e
    have each : (Separator.plans q).all Option.isSome = true :=
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp e).2).2
    have listed : Separator.plan p ∈ Separator.plans q := List.mem_map_of_mem member
    have impossible := List.all_eq_true.mp each _ listed
    simp [no] at impossible
  simp [Separator.synth,Separator.attempt,fails]

private theorem former_search_fails : Separator.synth doubleJoined = none :=
  former_reject present_root former_plan_none

private def rawPart (x y : Bool) (t : Clause Nat) : CNF Nat := t.map fun l => [(4,!x),(5,!y),l]

private def raw : CNF Nat :=
  let t := doubleJoined.2.2
  rawPart false false t.1 ++ rawPart false true t.2.1 ++
    rawPart true false t.2.2.1 ++ rawPart true true t.2.2.2 ++ doubleJoined.1 ++ doubleJoined.2.1

set_option maxRecDepth 20000 in
theorem raw_extracts : IncidenceGuarded.query (raw,4,5) = doubleJoined := by rfl

private theorem raw_ready : IncidenceSaturated.ready (raw,4,5) = true := by decide +kernel

theorem raw_old_pair_declines : IncidenceSeparator.compile (raw,4,5) = none := by
  simp [IncidenceSeparator.compile,raw_ready,raw_extracts,former_search_fails]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem only_incidence_pair : (IncidenceAutarky.zones raw).filter
    (fun ns => ns.length == 2) = [[4,5]] := by
  decide +kernel

theorem raw_old_binary_declines : IncidenceSeparator.binary raw = none := by
  apply List.findSome?_eq_none_iff.mpr
  intro ns listed
  by_cases pair : ns.length = 2
  · have found : ns ∈ (IncidenceAutarky.zones raw).filter (fun ns => ns.length == 2) :=
      List.mem_filter.mpr ⟨listed,by simpa only [beq_iff_eq] using pair⟩
    have eq := List.mem_singleton.mp (only_incidence_pair ▸ found)
    subst ns
    simp [IncidenceSeparator.entry,raw_old_pair_declines]
  · simp [IncidenceSeparator.entry,pair]

private def high (bits : List Nat) (v : Nat) : Bool := decide (9 ≤ v) || bits.contains v

theorem raw_recovers : IncidenceRecursiveSeparator.binary 2 raw = some true := by
  obtain ⟨g,compiled⟩ := depth_two_compiles
  have reduced : IncidenceRecursiveSeparator.compile 2 (raw,4,5) =
      some (IncidenceGuarded.fix (raw,4,5) g) := by
    simp [IncidenceRecursiveSeparator.compile,raw_ready,raw_extracts,compiled]
  have zone : [4,5] ∈ IncidenceAutarky.zones raw := by decide +kernel
  have worked : IncidenceRecursiveSeparator.entry 2 (raw,[4,5]) =
      some (Cslib.Complexity.TwoSAT.solve (IncidenceGuarded.fix (raw,4,5) g)) := by
    change (IncidenceRecursiveSeparator.compile 2 (raw,4,5)).map Cslib.Complexity.TwoSAT.solve = _
    rw [reduced]
    rfl
  have sat : raw.Satisfiable := ⟨high [0,1,4,6,7],by decide +kernel⟩
  have result := (IncidenceRecursiveSeparator.entry_exact (p := (raw,[4,5])) worked).mpr sat
  exact IncidenceRecursiveSeparator.binary_of_entry zone (by simpa only [result] using worked)

theorem raw_staged : IncidenceRecursiveSeparator.probe 2 1 raw = some true :=
  IncidenceRecursiveSeparator.probe_of_binary raw_recovers

end CanonicalResidual.FourCube.RecursiveSeparator.Examples
