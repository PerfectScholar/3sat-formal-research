import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityExpandedWireBoundedPhaseCover
import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityLinearProbeBatch

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage.PhaseBatch

open SignedSharing (Form Triple Source complement_source)
open Ports (Ends)

def orderedPairs (q : Query) : List Ends :=
  (Ports.BoundedFree.portPairs q).filter fun p => Decidable.decide (p.1 < p.2)

def blockedAt (limit : Nat) (q : Query) (ports : Ends) : Bool :=
  Ports.BoundedPhase.blocked (Ports.BoundedPhase.assess limit q ports (Ports.Bundle.withinPins q ports))

def edges (limit : Nat) (q : Query) : Merge.Edges := (orderedPairs q).filter (blockedAt limit q)

theorem orderedPairs_nodup (q : Query) : (orderedPairs q).Nodup := by
  have each : (Ports.Closure.keys q).Nodup := List.nodup_dedup _
  have all : (Ports.BoundedFree.portPairs q).Nodup := each.product each
  exact List.Nodup.filter _ all

theorem edges_exact {limit : Nat} {q : Query} {p : Ends} :
    p ∈ edges limit q ↔ p.1 ∈ Ports.Closure.keys q ∧ p.2 ∈ Ports.Closure.keys q ∧ p.1 < p.2 ∧
      ∃ c ∈ Ports.Bundle.withinPins q p, Ports.BoundedPhase.inspect limit q p c = some false := by
  constructor
  · intro h
    obtain ⟨listed,blocked⟩ := List.mem_filter.mp h
    obtain ⟨keys,ordered⟩ := List.mem_filter.mp listed
    obtain ⟨l,r⟩ := Ports.BoundedFree.portPairs_exact.mp keys
    exact ⟨l,r,of_decide_eq_true ordered,(Ports.BoundedPhase.blocked_exact ..).mp blocked⟩
  · rintro ⟨l,r,ordered,c,listed,bad⟩
    exact List.mem_filter.mpr ⟨List.mem_filter.mpr
      ⟨Ports.BoundedFree.portPairs_exact.mpr ⟨l,r⟩,decide_eq_true ordered⟩,
      (Ports.BoundedPhase.blocked_exact ..).mpr ⟨c,listed,bad⟩⟩

theorem edges_sound {limit : Nat} {q : Query} {a : Nat → Bool} (model : Source q.1 a) :
    Anchors.Respect (edges limit q) a := by
  intro p hit
  obtain ⟨_,_,_,c,part,negative⟩ := edges_exact.mp hit
  have localModel : Source (Ports.body q.1 c) a := fun r hr => model r (List.mem_filter.mp hr).1
  exact ((Ports.boundary_exact _ p a).mp ⟨a,localModel,rfl,rfl⟩).resolve_right
    (Ports.BoundedPhase.inspect_negative part negative).2

theorem components_swap (q : Query) (p : Ends) :
    Ports.Bundle.withinPins q (p.2,p.1) = Ports.Bundle.withinPins q p := by
  have graph : Ports.interiorGraph q.1 (p.2,p.1) = Ports.interiorGraph q.1 p := by
    simp [Ports.interiorGraph,Branch.withoutVertex,List.filter_filter,Bool.and_comm]
  have names : Ports.interiorNames q.1 (p.2,p.1) = Ports.interiorNames q.1 p := by
    simp [Ports.interiorNames,Ports.isPort,Bool.or_comm]
  simp only [Ports.Bundle.withinPins,Ports.parts,graph,names]

theorem negative_swap {limit : Nat} {q : Query} {p : Ends} {c : List Nat}
    (part : c ∈ Ports.Bundle.withinPins q p) (found : Ports.BoundedPhase.inspect limit q p c = some false) :
    Ports.BoundedPhase.inspect limit q (p.2,p.1) c = some false := by
  obtain ⟨nonempty,small,_⟩ := Ports.BoundedPhase.inspect_facts found
  obtain ⟨apart,notPossible⟩ := Ports.BoundedPhase.inspect_negative part found
  apply Ports.BoundedPhase.inspect_negative_of_no_model apart.symm nonempty small
  rintro ⟨a,model,lo,hi⟩
  exact notPossible ⟨fun x => !(a x),complement_source model,congrArg Bool.not hi,congrArg Bool.not lo⟩

def representative (limit : Nat) (q : Query) : Nat → Nat := Batch.representative (edges limit q)

def contract (limit : Nat) (q : Query) : Query := Batch.renameQuery q (Batch.aliases (edges limit q))

theorem contract_pinned (limit : Nat) (q : Query) : Pinned (contract limit q) ↔ Pinned q :=
  rename_pinned q _ (fun _ model => edges_sound model)

theorem witness_aliases {limit : Nat} {q : Query} {p : Ends} {c : List Nat}
    (part : c ∈ Ports.Bundle.withinPins q p) (found : Ports.BoundedPhase.inspect limit q p c = some false) :
    representative limit q p.1 = representative limit q p.2 := by
  obtain ⟨apart,noModel⟩ := Ports.BoundedPhase.inspect_negative part found
  have occurs := forced_names_live apart (fun a works =>
    ((Ports.boundary_exact _ p a).mp ⟨a,works,rfl,rfl⟩).resolve_right noModel)
  have key (x : Nat) (used : x ∈ Pivot.names (Ports.body q.1 c)) : x ∈ Ports.Closure.keys q := by
    obtain ⟨row,ready,visible⟩ := List.mem_flatMap.mp used
    exact List.mem_dedup.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨row,(List.mem_filter.mp ready).1,visible⟩)))
  apply (Batch.representative_exact ..).mpr
  apply Relation.ReflTransGen.single
  rcases lt_or_gt_of_ne apart with ascending | descending
  · exact Or.inl (edges_exact.mpr ⟨key _ occurs.1,key _ occurs.2,ascending,c,part,found⟩)
  · refine Or.inr ((edges_exact (p := (p.2,p.1))).mpr
      ⟨key _ occurs.2,key _ occurs.1,descending,c,?_,negative_swap part found⟩)
    rw [components_swap]
    exact part

set_option maxHeartbeats 1500000 in
theorem all_wires_merged {depth : Nat} (g : OrientedWire depth) (q : Query) {w : NAE.Wire}
    (used : w ∈ NAE.wires (labels q.1)) {ρ : Nat → Nat} (inj : Function.Injective ρ) :
    let image := relabelQuery ρ (wireTransform g q)
    let rename := representative (templateInterior g).length image
    rename (ρ (NAE.rootName w.2)) = rename (ρ (NAE.slotName w.1)) := by
  obtain ⟨_,allowed,_,blocked⟩ := wire_bounded_negative g q used inj
  exact witness_aliases (q := relabelQuery ρ (wireTransform g q))
    (p := (ρ (wirePorts w).1,ρ (wirePorts w).2)) allowed blocked

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage.PhaseBatch
