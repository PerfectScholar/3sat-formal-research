import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityExpandedWireRegions
import ResidualChoiceFrontierMajorityValueSplitTerminalCutPortsBoundedFreeNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage

open Ports (Ends)

private theorem row_name_key {q : Query} {r : SignedSharing.Triple} (hr : r ∈ q.1)
    {x : Nat} (hx : x ∈ Names r) : x ∈ Ports.Closure.keys q :=
  List.mem_dedup.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨r,hr,hx⟩)))

private theorem isolated_diagonal {q : Query} {p : Ends} {owned : List Nat}
    (region : IsolatedNames q p (· ∈ owned)) {z : Nat}
    (off : ∀ x ∈ owned, x ≠ z)
    (visible : ∀ x ∈ Ports.Closure.keys q, (x = p.1 ∨ x = p.2) → x = z) :
    IsolatedNames q (z,z) (· ∈ owned) := by
  refine ⟨fun x hx => ⟨off x hx,off x hx⟩,region.offPins,fun r hr x hx live y hy => ?_⟩
  rcases region.closed r hr x hx live y hy with inside | atPort
  · exact .inl inside
  · exact .inr (.inl (visible y (row_name_key hr hy) atPort))

theorem isolated_active_ports {q : Query} {p : Ends} {owned : List Nat}
    (region : IsolatedNames q p (· ∈ owned)) :
    ∃ cut ∈ Ports.BoundedFree.portPairs q, IsolatedNames q cut (· ∈ owned) ∧ (cut.1 = cut.2 ∨ cut = p) := by
  by_cases left : p.1 ∈ Ports.Closure.keys q
  · by_cases right : p.2 ∈ Ports.Closure.keys q
    · exact ⟨p,Ports.BoundedFree.portPairs_exact.mpr ⟨left,right⟩,region,.inr rfl⟩
    · refine ⟨(p.1,p.1),Ports.BoundedFree.portPairs_exact.mpr ⟨left,left⟩,
        isolated_diagonal region (fun x hx => (region.offPorts x hx).1) ?_,.inl rfl⟩
      intro x hx atPort
      exact atPort.resolve_right (fun same => right (same ▸ hx))
  · by_cases right : p.2 ∈ Ports.Closure.keys q
    · refine ⟨(p.2,p.2),Ports.BoundedFree.portPairs_exact.mpr ⟨right,right⟩,
        isolated_diagonal region (fun x hx => (region.offPorts x hx).2) ?_,.inl rfl⟩
      intro x hx atPort
      exact atPort.resolve_left (fun same => left (same ▸ hx))
    · have pin : q.2.1 ∈ Ports.Closure.keys q := by simp [Ports.Closure.keys]
      refine ⟨(q.2.1,q.2.1),Ports.BoundedFree.portPairs_exact.mpr ⟨pin,pin⟩,
        isolated_diagonal region (fun x hx => (region.offPins x hx).1) ?_,.inl rfl⟩
      intro x hx atPort
      exact (atPort.elim (fun same => left (same ▸ hx)) (fun same => right (same ▸ hx))).elim

theorem isolated_free_progress {limit : Nat} {q : Query} {p : Ends} {owned : List Nat}
    (region : IsolatedNames q p (· ∈ owned)) (small : owned.length ≤ limit)
    (free : p.1 = p.2 ∨ Pinned (Ports.body q.1 owned,p))
    {x : Nat} (marked : x ∈ owned) (active : x ∈ Pivot.names q.1) :
    ∃ out, Ports.BoundedFree.select limit q = some out := by
  obtain ⟨p',keys,split,shape⟩ := isolated_active_ports region
  let inside := Ports.flood (Ports.interiorGraph q.1 p') (Ports.interiorNames q.1 p') x
  have available : x ∈ Ports.interiorNames q.1 p' :=
    Ports.mem_interiorNames.mpr ⟨active,(split.offPorts x marked).1,(split.offPorts x marked).2⟩
  have member : inside ∈ Ports.parts q.1 p' := Ports.parts_exact.mpr ⟨x,available,rfl⟩
  have stays : inside ⊆ owned := split.flood_subset marked
  have scope : inside ∈ Ports.Bundle.withinPins q p' := Ports.Bundle.withinPins_exact.mpr
    ⟨member,fun h => (split.offPins _ (stays h)).1 rfl,fun h => (split.offPins _ (stays h)).2 rfl⟩
  have xIn : x ∈ inside := Ports.flood_exact.mpr ⟨available,.refl⟩
  obtain ⟨r,hr,hx⟩ := List.mem_flatMap.mp active
  have body_r : r ∈ Ports.body q.1 inside :=
    List.mem_filter.mpr ⟨hr,(Ports.touches_exact ..).mpr ⟨x,hx,xIn⟩⟩
  have nonempty : Ports.body q.1 inside ≠ [] := by
    intro eq
    rw [eq] at body_r
    exact List.not_mem_nil body_r
  have withinLimit : inside.dedup.length ≤ limit :=
    (List.Nodup.length_le_of_subset (List.nodup_dedup inside) (fun _ h => stays (List.mem_dedup.mp h))).trans small
  have feasible : p'.1 = p'.2 ∨ Pinned (Ports.body q.1 inside,p') := by
    rcases shape with equal | rfl
    · exact .inl equal
    · refine free.imp id ?_
      rintro ⟨a,model,lo,hi⟩
      exact ⟨a,fun t used => model t (Ports.Bundle.body_mono stays used),lo,hi⟩
  exact Ports.BoundedFree.select_possible keys scope
    (Ports.BoundedFree.proposal_hit nonempty withinLimit feasible (Ports.parts_closed member))

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage
