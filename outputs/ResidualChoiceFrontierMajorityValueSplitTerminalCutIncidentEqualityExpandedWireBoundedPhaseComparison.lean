import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityExpandedWireBoundedPhaseCover
import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityExpandedWireRegularScopePeel

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage.RegularScope

open SignedSharing (Form rowHolds)
open SingleScope (coreName)

private theorem auxiliary_tag (n : Nat) (k : Tag) (lo : k ≠ 0) (hi : k ≠ 1) :
    name n k ∈ privateNames n := by
  have choices : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by
    fin_cases k <;> decide
  rcases (choices.resolve_left lo).resolve_left hi with rfl | rfl | rfl | rfl <;>
    change _ ∈ [name n 2,name n 3,name n 4,name n 5] <;> simp

private theorem relabelled_connector_value {ρ : Nat → Nat} (inj : Function.Injective ρ) (n : Nat) :
    Pinned (relabelQuery ρ (connector n,0,coreName n)) := by
  obtain ⟨a,model,terminal,hub⟩ := connector_all_phases n false true
  let b : Nat → Bool := a ∘ Function.invFun ρ
  have decoded : b ∘ ρ = a := funext fun x => congrArg a (Function.leftInverse_invFun inj x)
  refine ⟨b,?_,(congrFun decoded 0).trans hub,(congrFun decoded (coreName n)).trans terminal⟩
  intro r h
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
  change rowHolds t (b ∘ ρ)
  rw [decoded]
  exact model t ht

theorem relabelled_connector_pair_erases {ρ : Nat → Nat} (inj : Function.Injective ρ) (n : Nat) :
    let q := relabelQuery ρ (connector n,0,coreName n)
    ∃ out, Ports.BoundedPhase.pairProposal 4 q q.2 = some out ∧
      out.2 = q.2 ∧ out.1.Sublist q.1 ∧ out.1.length < q.1.length := by
  let q := relabelQuery ρ (connector n,0,coreName n)
  have pinned := relabelled_connector_value inj n
  have subPinned (inside : List Nat) : Pinned (Ports.body q.1 inside,q.2) := by
    obtain ⟨a,model,lo,hi⟩ := pinned
    exact ⟨a,fun r hr => model r (List.mem_filter.mp hr).1,lo,hi⟩
  have noFailure (c : List Nat) (h : c ∈ Ports.Bundle.withinPins q q.2) :
      Ports.BoundedPhase.inspect 4 q q.2 c ≠ some false :=
    fun fail => (Ports.BoundedPhase.inspect_negative h fail).2 (subPinned c)
  have owned (c : List Nat) (part : c ∈ Ports.parts q.1 q.2) : c ⊆ (privateNames n).map ρ := by
    intro x live
    obtain ⟨active,lo,hi⟩ := Ports.parts_interior part live
    obtain ⟨r,hr,hx⟩ := List.mem_flatMap.mp active
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
    change x ∈ Names (Pivot.rename ρ t) at hx
    rw [names_rename] at hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    obtain ⟨p,_,rfl⟩ := connector_mem.mp ht
    rw [placement_names] at hy
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hy
    exact List.mem_map_of_mem (auxiliary_tag n k (fun eq => lo (by rw [eq]; rfl))
      (fun eq => hi (by rw [eq]; rfl)))
  let seed := ρ (name n 2)
  obtain ⟨r,hr,_,_,_,visible,_⟩ := connector_repeats n 2
  have row : Pivot.rename ρ r ∈ q.1 := List.mem_map_of_mem hr
  have onRow : seed ∈ Names (Pivot.rename ρ r) := List.mem_map_of_mem visible
  have notLeft : seed ≠ q.2.1 := by
    intro hit
    have h : name n 2 = name n 0 := inj hit
    have impossible := name_injective n h
    exact (by decide : (2 : Tag) ≠ 0) impossible
  have notRight : seed ≠ q.2.2 := fun hit => aux_avoids_core (by decide : 2 ≤ (2 : Tag).val) (inj hit)
  obtain ⟨c,part,seedIn⟩ := Ports.part_of_name (Ports.mem_interiorNames.mpr
    ⟨List.mem_flatMap.mpr ⟨_,row,onRow⟩,notLeft,notRight⟩)
  have allowed := Ports.Bundle.withinPins_exact.mpr
    ⟨part,fun h => (Ports.parts_interior part h).2.1 rfl,fun h => (Ports.parts_interior part h).2.2 rfl⟩
  have bounded : c.dedup.length ≤ 4 := by
    have small := List.Nodup.length_le_of_subset (List.nodup_dedup c)
      (fun x hx => owned c part (List.mem_dedup.mp hx))
    exact small
  have present : Ports.body q.1 c ≠ [] := by
    have inside : Pivot.rename ρ r ∈ Ports.body q.1 c :=
      List.mem_filter.mpr ⟨row,(Ports.touches_exact ..).mpr ⟨seed,onRow,seedIn⟩⟩
    intro h
    rw [h] at inside
    exact List.not_mem_nil inside
  have verdict := Ports.BoundedPhase.inspect_positive_of_model present bounded
    (Ports.parts_closed part) (.inr (subPinned c))
  let scopes := Ports.Bundle.withinPins q q.2
  have noBlock : Ports.BoundedPhase.blocked (Ports.BoundedPhase.assess 4 q q.2 scopes) = false :=
    Bool.eq_false_iff.mpr fun b => by
      obtain ⟨i,inScope,neg⟩ := (Ports.BoundedPhase.blocked_exact 4 q q.2 scopes).mp b
      exact noFailure i inScope neg
  cases h : Ports.BoundedPhase.pairProposal 4 q q.2 with
  | none =>
    have ticket : (c,Ports.BoundedPhase.inspect 4 q q.2 c) ∈ Ports.BoundedPhase.assess 4 q q.2 scopes :=
      List.mem_map_of_mem allowed
    change Ports.BoundedPhase.action q q.2 scopes.flatten
      (Ports.BoundedPhase.assess 4 q q.2 scopes) = none at h
    rw [Ports.BoundedPhase.action,noBlock] at h
    have off := (Ports.Closure.firstAvailable_none _).mp h _
      (List.mem_map_of_mem (f := Ports.BoundedPhase.feasibleProposal q q.2) ticket)
    simp [Ports.BoundedPhase.feasibleProposal,verdict] at off
  | some out =>
    obtain ⟨i,inScope,b,test,rfl⟩ := Ports.BoundedPhase.pair_cases h
    cases b
    · exact (noFailure i inScope test).elim
    · exact ⟨Ports.Closure.summarized q q.2 (Ports.Bundle.selectedInside i (Ports.Bundle.gathered q q.2) true) true,
        h,rfl,Ports.Closure.exterior_sublist _ _,Ports.BoundedPhase.pair_shrinks h⟩

theorem connector_below_bound_is_undecided :
    let q : Query := (connector 0,0,coreName 0)
    Ports.BoundedPhase.inspect 3 q q.2 (privateNames 0) = none ∧
      Pinned (Ports.body q.1 (privateNames 0),q.2) := by
  constructor
  · decide +kernel
  · obtain ⟨a,model,terminal,hub⟩ := connector_all_phases 0 false true
    exact ⟨a,fun r hr => model r (List.mem_filter.mp hr).1,hub,terminal⟩

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage.RegularScope
