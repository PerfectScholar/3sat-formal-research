import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityRelayProjection

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Relay

open SignedSharing (Form Triple)
open Batch.DepthChain (vertex auxiliary previous upper lower rows mem_rows)
open Ports.Closure (cleaned tautology)

private theorem chain_arc {f : Form} {k n i : Nat} (included : rows k n ⊆ f)
    (lo : k ≤ i) (hi : i < k+n) : (previous k i,vertex i) ∈ transitions f 0 := by
  have ahead : upper i ∈ f := included (mem_rows.mpr ⟨i,lo,hi,Or.inl rfl⟩)
  have behind : lower k i ∈ f := included (mem_rows.mpr ⟨i,lo,hi,Or.inr rfl⟩)
  have link : (previous k i,vertex i) ∈ conditionalAt f 0 :=
    conditional_exact.mpr ⟨auxiliary i,Or.inl ahead,Or.inl behind⟩
  exact List.mem_cons_of_mem _ (List.mem_append_right _ link)

theorem chain_walk {f : Form} {k n i : Nat} (included : rows k n ⊆ f) (lo : k ≤ i) (hi : i < k+n) :
    DirectedWalk (transitions f 0) 0 (vertex i) := by
  have dist (d : Nat) (inside : d < n) : DirectedWalk (transitions f 0) 0 (vertex (k+d)) := by
    induction d with
    | zero =>
      have edge := chain_arc included (i := k) (by omega) (by omega)
      have root : previous k k = 0 := by simp [previous]
      change DirectedWalk (transitions f 0) 0 (vertex k)
      exact Relation.ReflTransGen.single (root ▸ edge)
    | succ d ih =>
      have edge := chain_arc included (i := k+(d+1)) (by omega) (by omega)
      have index : k+(d+1)-1 = k+d := by omega
      have prior : previous k (k+(d+1)) = vertex (k+d) := by simp [previous,index]
      exact (ih (by omega)).tail (prior ▸ edge)
  have split : k+(i-k) = i := by omega
  exact split ▸ dist (i-k) (by omega)

theorem chain_found {f : Form} {k n i : Nat} (included : rows k n ⊆ f) (lo : k ≤ i) (hi : i < k+n) :
    (0,vertex i) ∈ proposals f := by
  have member : upper i ∈ f := included (mem_rows.mpr ⟨i,lo,hi,Or.inl rfl⟩)
  have zero : (0 : Nat) ∈ Pivot.names f := List.mem_flatMap.mpr ⟨upper i,member,by simp [upper,Pivot.rowNames]⟩
  have apart : 0 ≠ vertex i := by unfold vertex; omega
  exact proposals_exact.mpr ⟨zero,apart,chain_walk included lo hi⟩

theorem chain_relabels {f : Form} {k n i : Nat} (included : rows k n ⊆ f) (lo : k ≤ i) (hi : i < k+n) :
    Batch.representative (proposals f) (vertex i) = 0 := by
  have path : Merge.Walk (proposals f) (vertex i) 0 :=
    Relation.ReflTransGen.single (Or.inr (chain_found included lo hi))
  exact Nat.eq_zero_of_le_zero (Batch.representative_min _ path)

theorem chain_prepared {f : Form} {k n : Nat} (support : ∀ r, r ∈ f ↔ r ∈ rows k (n+1)) :
    prepare (f,0,vertex (k+n)) = ([],0,0) := by
  let ρ := Batch.representative (proposals f)
  have included : rows k (n+1) ⊆ f := fun _ h => (support _).mpr h
  have zero : ρ 0 = 0 := Nat.eq_zero_of_le_zero
    (Batch.representative_min _ (show Merge.Walk (proposals f) 0 0 from .refl))
  have last : ρ (vertex (k+n)) = 0 := chain_relabels included (by omega) (by omega)
  have clear : cleaned (f.map (Pivot.rename ρ)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro t mt
    obtain ⟨listItem,isKept⟩ := List.mem_filter.mp mt
    obtain ⟨r,used,rfl⟩ := List.mem_map.mp listItem
    obtain ⟨i,lo,hi,kind⟩ := mem_rows.mp ((support r).mp used)
    have nameEq : ρ (vertex i) = 0 := chain_relabels included lo hi
    have taut : tautology (Pivot.rename ρ r) = true := by
      rcases kind with rfl | rfl
      · exact (tautology_exact ..).mpr (Or.inr (zero.trans nameEq.symm))
      · have prevEq : ρ (previous k i) = 0 := by
          by_cases start : i = k
          · simpa only [previous,start,ite_true] using zero
          · have earlier : ρ (vertex (i-1)) = 0 := chain_relabels included (by omega) (by omega)
            simpa only [previous,start,ite_false] using earlier
        exact (tautology_exact ..).mpr (Or.inl (nameEq.trans prevEq.symm))
    change (!tautology (Pivot.rename ρ r)) = true at isKept
    simp [taut] at isKept
  change (cleaned (f.map (Pivot.rename ρ)),ρ 0,ρ (vertex (k+n))) = ([],0,0)
  rw [clear,zero,last]

theorem chain_rejected_before_batch {f : Form} {k n : Nat} (same : ∀ r,r ∈ f ↔ r ∈ rows k (n+1)) :
    solve (f,0,vertex (k+n)) = some false := by
  have complete : execute (f,0,vertex (k+n)) = ([],0,0) := by
    rw [execute,chain_prepared same]
    rfl
  have wireCore : Wires.core (([],0,0) : Query) = ([],0,0) := rfl
  have conn : Merge.connected (Anchors.saturated (([],0,0) : Query)) 0 0 = true :=
    (Merge.connected_exact ..).mpr .refl
  have stop : Wires.decide (([],0,0) : Query) = some false := by
    rw [Wires.decide,wireCore]
    simp [Anchors.decide,conn]
  rw [solve,complete]
  simp [Wires.solve,stop]

theorem control_pins_separated :
    Batch.representative (proposals Batch.recentered.1) 0 ≠
      Batch.representative (proposals Batch.recentered.1) 3 := by
  intro joined
  have path := (Batch.representative_exact ..).mp joined
  obtain ⟨a,source,yes,no⟩ := Batch.cascade_opposite_answers.2
  have links (u v : Nat) (edge : Merge.Arc (proposals Batch.recentered.1) u v) : a u = a v :=
    edge.elim (fun h => proposals_sound h source) (fun h => (proposals_sound h source).symm)
  have same := Merge.walk_eq a links path
  exact Bool.noConfusion (yes.symm.trans (same.trans no))

def switched : Query := ([(0,2,1),(1,0,2),(0,4,3),(3,1,4),(1,6,5),(5,3,6)],0,5)

def switchedControl : Query := ([(0,2,1),(1,0,2),(0,4,3),(3,1,4),(1,6,5),(3,5,6)],0,5)

theorem switched_same_support :
    switched.1.map (fun r => (Pivot.rowNames r).toFinset) =
      switchedControl.1.map (fun r => (Pivot.rowNames r).toFinset) := by
  decide +kernel

set_option maxHeartbeats 11000000 in
theorem switched_root_boundary :
    (0,3) ∈ proposals switched.1 ∧ (1,3) ∉ proposals switched.1 ∧
      (3,5) ∈ conditionalAt switched.1 1 ∧ (1,5) ∉ proposals switched.1 := by
  decide +kernel

set_option maxHeartbeats 11000000 in
theorem switched_first_pass :
    prepare switched = ([(0,6,5),(5,0,6)],0,5) ∧
      prepare switchedControl = ([(0,6,5),(0,5,6)],0,5) := by
  decide +kernel

theorem switched_after_pass :
    Batch.select (prepare switched) = some ([],0,0) ∧ Batch.select (prepare switchedControl) = none := by
  rw [switched_first_pass.1,switched_first_pass.2]
  decide +kernel


end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Relay
