import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityExpandedWireRegions
import ResidualChoiceFrontierMajorityValueSplitTerminalCutPortsBoundedPhaseNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports

theorem selected_parts_phase {f : SignedSharing.Form} {ports : Ends} {scopes : List Names}
    (apart : ports.1 ≠ ports.2) (valid : ∀ c ∈ scopes, c ∈ parts f ports) :
    Pinned (body f scopes.flatten,ports) ↔ ∀ c ∈ scopes, Pinned (body f c,ports) := by
  classical
  constructor
  · rintro ⟨a,works,left,right⟩ c known
    exact ⟨a,fun r hr => works r (Bundle.body_mono (fun _ h => List.mem_flatten.mpr ⟨c,known,h⟩) hr),
      left,right⟩
  · intro localModels
    choose values works first second using localModels
    let owner (x : Nat) := ∃ c ∈ scopes, x ∈ c
    let a (x : Nat) := if h : owner x then values h.choose h.choose_spec.1 x else portValue ports x
    have value {c : Names} (known : c ∈ scopes) {x : Nat} (inside : x ∈ c) : a x = values c known x := by
      have h : owner x := ⟨c,known,inside⟩
      have agree := parts_disjoint (valid _ h.choose_spec.1) (valid _ known) h.choose_spec.2 inside
      simp only [a,dite_eq_left h]
      congr 1
    have left : a ports.1 = true := by
      have outside : ¬ owner ports.1 := fun ⟨c,known,inside⟩ => (parts_interior (valid c known) inside).2.1 rfl
      simp [a,outside,portValue]
    have right : a ports.2 = false := by
      have outside : ¬ owner ports.2 := fun ⟨c,known,inside⟩ => (parts_interior (valid c known) inside).2.2 rfl
      simp [a,outside,portValue,apart.symm]
    refine ⟨a,fun r hr => ?_,left,right⟩
    obtain ⟨source,touch⟩ := List.mem_filter.mp hr
    obtain ⟨x,hx,live⟩ := (touches_exact ..).mp touch
    obtain ⟨c,known,inside⟩ := List.mem_flatten.mp live
    have localRow : r ∈ body f c := List.mem_filter.mpr ⟨source,(touches_exact ..).mpr ⟨x,hx,inside⟩⟩
    apply (row_congr (b := values c known) ?_).mpr (works c known r localRow)
    intro y hy
    rcases parts_closed (valid c known) r localRow y hy with internal | rfl | rfl
    · exact value known internal
    · exact left.trans (first c known).symm
    · exact right.trans (second c known).symm

theorem gathered_phase {q : Query} {ports : Ends} (apart : ports.1 ≠ ports.2) :
    Pinned (body q.1 (Bundle.gathered q ports),ports) ↔
      ∀ c ∈ Bundle.withinPins q ports, Pinned (body q.1 c,ports) :=
  selected_parts_phase apart (fun _ known => (Bundle.withinPins_exact.mp known).1)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage

open Ports (Ends)

theorem isolated_no_model_component {q : Query} {ports : Ends} {owned : List Nat}
    (region : IsolatedNames q ports (· ∈ owned)) (apart : ports.1 ≠ ports.2)
    (failure : ¬ Pinned (Ports.body q.1 owned,ports)) :
    ∃ c ∈ Ports.Bundle.withinPins q ports, c ⊆ owned ∧ ¬ Pinned (Ports.body q.1 c,ports) := by
  classical
  let scopes := (Ports.Bundle.withinPins q ports).filter (fun c => c.all owned.contains)
  have listed {c : List Nat} (hc : c ∈ scopes) :
      c ∈ Ports.Bundle.withinPins q ports ∧ c ⊆ owned := by
    obtain ⟨h,sub⟩ := List.mem_filter.mp hc
    exact ⟨h,fun x hx => List.contains_iff_mem.mp (List.all_eq_true.mp sub x hx)⟩
  have visible (x : Nat) (live : x ∈ Pivot.names q.1) (marked : x ∈ owned) :
      x ∈ scopes.flatten := by
    let c := Ports.flood (Ports.interiorGraph q.1 ports) (Ports.interiorNames q.1 ports) x
    have avail : x ∈ Ports.interiorNames q.1 ports :=
      Ports.mem_interiorNames.mpr ⟨live,(region.offPorts x marked).1,(region.offPorts x marked).2⟩
    have part : c ∈ Ports.parts q.1 ports := Ports.parts_exact.mpr ⟨x,avail,rfl⟩
    have sub : c ⊆ owned := region.flood_subset marked
    have keep : c ∈ Ports.Bundle.withinPins q ports := Ports.Bundle.withinPins_exact.mpr
      ⟨part,fun h => (region.offPins _ (sub h)).1 rfl,fun h => (region.offPins _ (sub h)).2 rfl⟩
    exact List.mem_flatten.mpr ⟨c,List.mem_filter.mpr ⟨keep,List.all_eq_true.mpr
      (fun _ h => List.contains_iff_mem.mpr (sub h))⟩,Ports.flood_exact.mpr ⟨avail,.refl⟩⟩
  have covering : Ports.body q.1 owned ⊆ Ports.body q.1 scopes.flatten := by
    intro r hr
    obtain ⟨source,touch⟩ := List.mem_filter.mp hr
    obtain ⟨x,hx,marked⟩ := (Ports.touches_exact ..).mp touch
    exact List.mem_filter.mpr ⟨source,(Ports.touches_exact ..).mpr
      ⟨x,hx,visible x (List.mem_flatMap.mpr ⟨r,source,hx⟩) marked⟩⟩
  have one : ∃ c ∈ scopes, ¬ Pinned (Ports.body q.1 c,ports) := by
    by_contra! every
    have h := (Ports.selected_parts_phase apart
      (fun _ hc => (Ports.Bundle.withinPins_exact.mp (listed hc).1).1)).mpr every
    obtain ⟨a,works,u,v⟩ := h
    exact failure ⟨a,fun t ht => works t (covering ht),u,v⟩
  obtain ⟨c,hc,miss⟩ := one
  exact ⟨c,(listed hc).1,(listed hc).2,miss⟩

theorem isolated_detects_equality {limit : Nat} {q : Query} {ports : Ends} {owned : List Nat}
    (region : IsolatedNames q ports (· ∈ owned)) (apart : ports.1 ≠ ports.2) (small : owned.length ≤ limit)
    (failure : ¬ Pinned (Ports.body q.1 owned,ports)) :
    ∃ c ∈ Ports.Bundle.withinPins q ports, c ⊆ owned ∧ Ports.BoundedPhase.inspect limit q ports c = some false := by
  obtain ⟨c,part,ownedAll,miss⟩ := isolated_no_model_component region apart failure
  have limitOK : c.dedup.length ≤ limit :=
    (List.Nodup.length_le_of_subset (List.nodup_dedup c) (fun _ mem => ownedAll (List.mem_dedup.mp mem))).trans small
  have live : Ports.body q.1 c ≠ [] := by
    intro eq
    apply miss
    rw [eq]
    refine ⟨Ports.portValue ports,fun r h => (List.not_mem_nil h).elim,?_,?_⟩
    · simp [Ports.portValue]
    · simp [Ports.portValue,apart.symm]
  exact ⟨c,part,ownedAll,Ports.BoundedPhase.inspect_negative_of_no_model apart live limitOK miss⟩

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage
