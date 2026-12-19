import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityBatch
import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityExamples

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Batch

open SignedSharing (Form Triple)
open Ports.Closure (cleaned cleanStep tautology)

def exchanged (r : Triple) : Triple := (r.2.1,r.1,r.2.2)

def reciprocalFamily (ws : List Triple) : Form := ws.flatMap fun r => [r,exchanged r]

theorem reciprocal_family_one_round (ws : List Triple) (pins : Nat × Nat)
    (distinct : ∀ r ∈ ws,r.1 ≠ r.2.1) : (step (reciprocalFamily ws,pins)).1 = [] := by
  let f := reciprocalFamily ws
  let q : Query := (f,pins)
  let ρ := representative (learned f)
  have learnedPair (r : Triple) (used : r ∈ ws) : ρ r.1 = ρ r.2.1 := by
    have localR : r ∈ f := List.mem_flatMap.mpr ⟨r,used,by simp⟩
    have localS : exchanged r ∈ f := List.mem_flatMap.mpr ⟨r,used,by simp⟩
    have w : Wires.wire r (exchanged r) = true := by
      apply (Wires.wire_exact ..).mpr
      exact ⟨distinct r used,r.2.2,by simp [exchanged,Wires.tailOf],by simp [exchanged,Wires.tailOf]⟩
    have known := recognizes_wire localR localS w
    have source : r.1 ∈ Pivot.names f := List.mem_flatMap.mpr ⟨r,localR,by simp [Pivot.rowNames]⟩
    have target : r.2.1 ∈ targets f r.1 := List.mem_dedup.mpr (List.mem_flatMap.mpr
      ⟨r,List.mem_filter.mpr ⟨localR,by simp [Pivot.mentions]⟩,by simp [Pivot.rowNames]⟩)
    have listed : (r.1,r.2.1) ∈ learned f :=
      learned_exact.mpr ⟨source,target,distinct r used,known⟩
    exact (representative_exact ..).mpr (Relation.ReflTransGen.single (Or.inl listed))
  have dropped : cleaned (together q).1 = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro image listed
    obtain ⟨raw,keep⟩ := List.mem_filter.mp listed
    obtain ⟨s,inRaw,rfl⟩ := List.mem_map.mp raw
    obtain ⟨r,hr,hs⟩ := List.mem_flatMap.mp inRaw
    have same := learnedPair r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    have trivial : tautology (Pivot.rename ρ s) = true := by
      rcases hs with rfl | rfl
      · exact (tautology_exact ..).mpr (Or.inl same)
      · exact (tautology_exact ..).mpr (Or.inl same.symm)
    change !tautology (Pivot.rename ρ s) = true at keep
    simp [trivial] at keep
  change (step q).1 = []
  by_cases empty : q.1 = []
  · cases h : select q with
    | none => simp [step,h,empty]
    | some out => have short := select_shrinks h; rw [empty] at short; simp at short
  · have nonempty : 0 < (together q).1.length := by
      simpa [together,renameQuery,List.length_pos_iff] using empty
    have h : select q = some ([],(together q).2) := by
      simp [select,cleanStep,dropped,nonempty]
    simp [step,h]

def independent : Query := ([(0,1,2),(1,0,2),(3,4,5),(4,3,5)],0,4)

set_option maxHeartbeats 7000000 in
theorem independent_comparison :
    (step independent).1 = [] ∧ (IncidentEquality.step independent).1 ≠ [] := by
  refine ⟨reciprocal_family_one_round [(0,1,2),(3,4,5)] (0,4) (by
    intro r listed
    simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
    rcases listed with rfl | rfl <;> decide),?_⟩
  decide +kernel

def cascade : Query := ([(0,1,2),(1,0,2),(0,2,3),(3,1,2)],0,3)

def recentered : Query := ([(0,1,2),(1,0,2),(0,2,3),(1,3,2)],0,3)

def afterCascade : Query := ([(0,2,3),(3,0,2)],0,3)

def afterRecentered : Query := ([(0,2,3),(0,3,2)],0,3)

theorem cascade_same_support :
    cascade.1.map (fun r => (Pivot.rowNames r).toFinset) =
      recentered.1.map (fun r => (Pivot.rowNames r).toFinset) := by
  decide +kernel

set_option maxHeartbeats 7500000 in
theorem cascade_initial_separation :
    representative (learned cascade.1) 0 = representative (learned cascade.1) 1 ∧
    representative (learned cascade.1) 0 ≠ representative (learned cascade.1) 3 ∧
    representative (learned recentered.1) 0 = representative (learned recentered.1) 1 ∧
    representative (learned recentered.1) 0 ≠ representative (learned recentered.1) 3 := by
  decide +kernel

set_option maxHeartbeats 7500000 in
theorem cascade_first_round :
    select cascade = some afterCascade ∧ select recentered = some afterRecentered := by
  decide +kernel

set_option maxHeartbeats 7500000 in
theorem cascade_second_round :
    (0,3) ∈ learned afterCascade.1 ∧ select afterCascade = some ([],0,0) ∧ select afterRecentered = none := by
  decide +kernel

theorem cascade_opposite_answers : ¬ Pinned cascade ∧ Pinned recentered := by
  constructor
  · intro source
    obtain ⟨ρ,r⟩ := select_reduces cascade_first_round.1
    obtain ⟨σ,s⟩ := select_reduces cascade_second_round.2.1
    have same := core_after_reduction (r.trans s)
    have model := (core_pinned cascade).mpr source
    have alt : IncidentEquality.core (([],0,0) : Query) = ([],0,0) := rfl
    rw [core_eq,← same,alt] at model
    obtain ⟨a,_,hi,lo⟩ := model
    exact Bool.noConfusion (hi.symm.trans lo)
  · let a (x : Nat) : Bool := x == 0 || x == 1 || x == 2
    refine ⟨a,?_,rfl,rfl⟩
    intro t used
    simp only [recentered,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inl rfl
    · exact .inl rfl
    · exact .inr rfl

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Batch
