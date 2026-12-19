import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityExpandedWirePrivateFree
import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityExpandedWireRegularPivotBoundary

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage.RegularScope

open SignedSharing (Form Triple Source rowHolds)
open SingleScope (coreName regionQuery)

private def privateTags : List Tag := [2,3,4,5]

private theorem privateTags_exact (k : Tag) : k ∈ privateTags ↔ 2 ≤ k.val := by
  fin_cases k <;> decide

private theorem tag_cases (k : Tag) : k = 0 ∨ k = 1 ∨ k ∈ privateTags := by
  fin_cases k <;> decide

def privateNames (n : Nat) : List Nat := privateTags.map (name n)

def connectedQuery (q : Query) : Query := (localRows q,coreName q.2.1,coreName q.2.2)

private theorem outside_private {n a : Nat} {x : Nat} (owned : x ∈ privateNames n) : x ≠ 0 ∧ x ≠ coreName a := by
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp owned
  have aux := (privateTags_exact k).mp hk
  refine ⟨?_,aux_avoids_core aux⟩
  intro eq
  have same : k = 0 := name_injective n (eq.trans (name_hub n).symm)
  subst k
  contradiction

theorem row_touched_by_private {q : Query} {n : Nat} {r : Triple} (used : r ∈ localRows q)
    {x : Nat} (here : x ∈ Names r) (owned : x ∈ privateNames n) : r ∈ connector n := by
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp owned
  have aux := (privateTags_exact k).mp hk
  rcases List.mem_append.mp used with base | attached
  · obtain ⟨t,_,rfl⟩ := List.mem_map.mp base
    rw [names_rename] at here
    obtain ⟨v,_,h⟩ := List.mem_map.mp here
    exact (aux_avoids_core aux h.symm).elim
  · obtain ⟨m,_,mt⟩ := List.mem_flatMap.mp attached
    obtain ⟨p,_,rfl⟩ := connector_mem.mp mt
    rw [placement_names] at here
    obtain ⟨j,_,h⟩ := List.mem_map.mp here
    obtain ⟨same,edge | owner⟩ := name_eq h
    · have z : k = 0 := same.symm.trans edge
      have zero := congrArg Fin.val z
      change k.val = 0 at zero
      omega
    · exact owner ▸ mt

theorem connector_isolated (q : Query) (n : Nat) :
    IsolatedNames (connectedQuery q) (0,coreName n) (· ∈ privateNames n) := by
  refine ⟨fun _ h => outside_private h,fun _ h => ⟨(outside_private h).2,(outside_private h).2⟩,?_⟩
  intro r used x hx owned y hy
  obtain ⟨p,_,rfl⟩ := connector_mem.mp (row_touched_by_private used hx owned)
  rw [placement_names] at hy
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hy
  rcases tag_cases k with rfl | rfl | aux
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)
  · exact .inl (List.mem_map_of_mem aux)

theorem renamed_private_progress (q : Query) (n : Nat) {ρ : Nat → Nat} (inj : Function.Injective ρ)
    {current : Query} (sub : current.1 ⊆ (relabelQuery ρ (connectedQuery q)).1)
    (pins : current.2 = (relabelQuery ρ (connectedQuery q)).2)
    {x : Nat} (owned : x ∈ (privateNames n).map ρ) (live : x ∈ Pivot.names current.1) :
    ∃ out, Ports.BoundedFree.select 4 current = some out := by
  let marked := (privateNames n).map ρ
  let ends : Ports.Ends := (ρ 0,ρ (coreName n))
  have whole := (connector_isolated q n).relabel inj
  have region : IsolatedNames current ends (· ∈ marked) := by
    refine ⟨fun x hx => whole.offPorts x (List.mem_map.mp hx),?_,?_⟩
    · intro x hx
      rw [pins]
      exact whole.offPins x (List.mem_map.mp hx)
    · intro r used x hx privateX y hy
      exact (whole.closed r (sub used) x hx (List.mem_map.mp privateX) y hy).imp List.mem_map.mpr id
  have rooms : marked.length ≤ 4 := by simp [marked,privateNames,privateTags]
  apply isolated_free_progress region rooms (.inr ?_) owned live
  obtain ⟨a,model,terminal,hub⟩ := connector_all_phases n false true
  let b : Nat → Bool := a ∘ Function.invFun ρ
  have decoded : b ∘ ρ = a := funext fun v => congrArg a (Function.leftInverse_invFun inj v)
  have decode (v : Nat) : b (ρ v) = a v := congrFun decoded v
  refine ⟨b,?_,(decode _).trans hub,(decode _).trans terminal⟩
  intro r used
  obtain ⟨listed,hit⟩ := List.mem_filter.mp used
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (sub listed)
  obtain ⟨y,hy,known⟩ := (Ports.touches_exact ..).mp hit
  change y ∈ Names (Pivot.rename ρ t) at hy
  rw [names_rename] at hy
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
  obtain ⟨u,hu,eq⟩ := List.mem_map.mp known
  have hPrivate : v ∈ privateNames n := inj eq ▸ hu
  change rowHolds t (b ∘ ρ)
  rw [decoded]
  exact model t (row_touched_by_private ht hv hPrivate)

theorem renamed_core_removes_private (q : Query) (n : Nat) {ρ : Nat → Nat} (inj : Function.Injective ρ)
    {x : Nat} (owned : x ∈ (privateNames n).map ρ) :
    x ∉ Pivot.names (Ports.BoundedFree.core 4 (relabelQuery ρ (connectedQuery q))).1 := by
  intro live
  let initial := relabelQuery ρ (connectedQuery q)
  obtain ⟨_,retained,pins⟩ := Ports.BoundedFree.core_spec 4 initial
  obtain ⟨out,hit⟩ := renamed_private_progress q n inj retained.subset pins owned live
  rw [Ports.BoundedFree.core_fixed] at hit
  cases hit

theorem renamed_core_retains_only_source (q : Query) {ρ : Nat → Nat} (inj : Function.Injective ρ) :
    (Ports.BoundedFree.core 4 (relabelQuery ρ (connectedQuery q))).1.Sublist
      (q.1.map (Pivot.rename (ρ ∘ coreName))) := by
  let base := q.1.map (Pivot.rename (ρ ∘ coreName))
  let attachments := ((Ports.Closure.keys q).flatMap connector).map (Pivot.rename ρ)
  let initial := relabelQuery ρ (connectedQuery q)
  have layout : initial.1 = base ++ attachments := by
    simp only [initial,base,attachments,relabelQuery,connectedQuery,localRows,List.map_append,List.map_map]
    rfl
  have kept := (Ports.BoundedFree.core_spec 4 initial).2.1
  rw [layout] at kept
  obtain ⟨r,s,parts,old,new⟩ := List.sublist_append_iff.mp kept
  have empty : s = [] := by
    by_contra nonempty
    obtain ⟨t,tUsed⟩ := List.exists_mem_of_ne_nil _ nonempty
    have keptT : t ∈ (Ports.BoundedFree.core 4 initial).1 := by
      rw [parts]
      exact List.mem_append_right _ tUsed
    obtain ⟨v,vUsed,rfl⟩ := List.mem_map.mp (new.subset tUsed)
    obtain ⟨n,_,onWire⟩ := List.mem_flatMap.mp vUsed
    obtain ⟨k,aux,visible⟩ := each_row_has_aux onWire
    have inNames : ρ (name n k) ∈ Pivot.names (Ports.BoundedFree.core 4 initial).1 :=
      List.mem_flatMap.mpr ⟨_,keptT,List.mem_map_of_mem visible⟩
    exact renamed_core_removes_private q n inj
      (List.mem_map_of_mem (List.mem_map_of_mem ((privateTags_exact k).mpr aux))) inNames
  rw [empty,List.append_nil] at parts
  rw [parts]
  exact old

theorem peel_renamed_scope (q : Query) (linear : Linear q.1) {ρ : Nat → Nat} (inj : Function.Injective ρ) :
    let initial := relabelQuery ρ (regionQuery (place q))
    let final := Ports.BoundedFree.core 4 initial
    (Pinned final ↔ Pinned initial) ∧ final.2 = initial.2 ∧
      final.1.Sublist (q.1.map (Pivot.rename (ρ ∘ coreName))) := by
  have exactQuery : regionQuery (place q) = connectedQuery q := Prod.ext (scoped_rows_exact q linear) rfl
  rw [exactQuery]
  have spec := Ports.BoundedFree.core_spec 4 (relabelQuery ρ (connectedQuery q))
  exact ⟨spec.1,spec.2.2,renamed_core_retains_only_source q inj⟩

private def connectorControl : Query := (connector 0,0,coreName 0)

theorem connector_cap_three_declines :
    Ports.BoundedFree.proposal 3 connectorControl (0,coreName 0) (privateNames 0) = none := by
  decide +kernel

set_option maxRecDepth 2500 in
theorem connector_cap_four_erases :
    Ports.BoundedFree.proposal 4 connectorControl (0,coreName 0) (privateNames 0) =
      some ([],0,coreName 0) := by
  decide +kernel

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage.RegularScope
