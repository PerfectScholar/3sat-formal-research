import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityExpandedWirePhaseLocalization
import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityExpandedWireSummaryCover

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage

open SignedSharing (Form Triple Source)
open NAE (Wire)

def templateInterior {limit : Nat} (g : OrientedWire limit) : List Nat :=
  (g.gadget.rows.flatten.filter (fun x => !Ports.isPort (g.gadget.portA,g.gadget.portB) x)).dedup

def wirePrivateNames {limit : Nat} (g : OrientedWire limit) (w : Wire) : List Nat :=
  (templateInterior g).map (NAE.placedName g.gadget w)

private theorem interior_exact {limit : Nat} {g : OrientedWire limit} {x : Nat} :
    x ∈ templateInterior g ↔ x ∈ g.gadget.rows.flatten ∧ x ≠ g.gadget.portA ∧ x ≠ g.gadget.portB := by
  simp [templateInterior,Bool.eq_false_iff,ne_eq,Ports.isPort_exact,not_or]
  constructor
  · rintro ⟨r,hr,hx,lo,hi⟩
    exact ⟨⟨r,hr,hx⟩,lo,hi⟩
  · rintro ⟨⟨r,hr,hx⟩,lo,hi⟩
    exact ⟨r,hr,hx,lo,hi⟩

private theorem private_from_aux {limit : Nat} (g : OrientedWire limit) (w : Wire)
    {row : List Nat} (placed : row ∈ NAE.wireRows g.gadget w) {k : Nat} (seen : NAE.auxName w.1 k ∈ row) :
    NAE.auxName w.1 k ∈ wirePrivateNames g w := by
  obtain ⟨r,used,rfl⟩ := List.mem_map.mp placed
  obtain ⟨v,host,matching⟩ := List.mem_map.mp seen
  have lo : v ≠ g.gadget.portA := by
    intro h
    subst v
    rw [NAE.placed_A] at matching
    exact aux_not_root _ _ _ matching.symm
  have hi : v ≠ g.gadget.portB := by
    intro h
    subst v
    rw [NAE.placed_B] at matching
    exact aux_not_slot _ _ _ matching.symm
  exact List.mem_map.mpr ⟨v,interior_exact.mpr ⟨List.mem_flatten.mpr ⟨r,used,host⟩,lo,hi⟩,matching⟩

private theorem owned_aux {limit : Nat} (g : OrientedWire limit) (w : Wire) {x : Nat}
    (owned : x ∈ wirePrivateNames g w) : ∃ k, x = NAE.auxName w.1 k := by
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp owned
  obtain ⟨_,lo,hi⟩ := interior_exact.mp hv
  exact ⟨v,by simp [NAE.placedName,NAE.wireTag,NAE.auxName,lo,hi]⟩

private theorem aux_visible_is_owned {limit : Nat} (g : OrientedWire limit) (q : Query) {w : Wire}
    (used : w ∈ NAE.wires (labels q.1)) {r : Triple} (listed : r ∈ (wireTransform g q).1) {x : Nat}
    (live : x ∈ Names r) (aux : ∃ k, x = NAE.auxName w.1 k) : x ∈ wirePrivateNames g w := by
  obtain ⟨k,rfl⟩ := aux
  obtain ⟨ns,hns,rfl⟩ := wire_row_at_aux g q used listed live
  rw [names_rowOfNames (NAE.wireRows_shape g.gadget w hns).1] at live
  exact private_from_aux g w hns live

theorem finite_wire_isolated {limit : Nat} (g : OrientedWire limit) (q : Query) {w : Wire}
    (used : w ∈ NAE.wires (labels q.1)) :
    IsolatedNames (wireTransform g q) (wirePorts w) (· ∈ wirePrivateNames g w) := by
  have previous := wire_names_isolated g q used
  refine ⟨fun _ h => previous.offPorts _ (owned_aux g w h),fun _ h => previous.offPins _ (owned_aux g w h),?_⟩
  intro r hr x hx owned y hy
  exact (previous.closed r hr x hx (owned_aux g w owned) y hy).imp
    (aux_visible_is_owned g q used hr hy) id

theorem relabelled_wire_rows_in_private_body {limit : Nat} (g : OrientedWire limit) (q : Query)
    {w : Wire} (used : w ∈ NAE.wires (labels q.1)) (ρ : Nat → Nat) :
    ∀ r ∈ templateRows g, Pivot.rename (ρ ∘ NAE.placedName g.gadget w) r ∈
      Ports.body (relabelQuery ρ (wireTransform g q)).1 ((wirePrivateNames g w).map ρ) := by
  intro r ht
  obtain ⟨raw,hraw,rfl⟩ := List.mem_map.mp ht
  let ns := raw.map (NAE.placedName g.gadget w)
  have generated : ns ∈ NAE.wireRows g.gadget w := List.mem_map_of_mem hraw
  have imageMem : Pivot.rename ρ (rowOfNames ns) ∈ (relabelQuery ρ (wireTransform g q)).1 :=
    List.mem_map_of_mem (List.mem_map_of_mem (List.mem_append_right _ (List.mem_flatMap.mpr ⟨w,used,generated⟩)))
  obtain ⟨k,live⟩ := wire_has_aux g.gadget generated
  have visible : NAE.auxName w.1 k ∈ Names (rowOfNames ns) := by
    rw [names_rowOfNames (NAE.wireRows_shape g.gadget w generated).1]
    exact List.mem_toFinset.mp live
  have owned := private_from_aux g w generated (List.mem_toFinset.mp live)
  have present : Pivot.rename ρ (rowOfNames ns) ∈
      Ports.body (relabelQuery ρ (wireTransform g q)).1 ((wirePrivateNames g w).map ρ) := by
    exact List.mem_filter.mpr ⟨imageMem,(Ports.touches_exact ..).mpr
      ⟨ρ (NAE.auxName w.1 k),by rw [show Pivot.rowNames (Pivot.rename ρ (rowOfNames ns)) =
        (Names (rowOfNames ns)).map ρ from rfl]; exact List.mem_map_of_mem visible,List.mem_map_of_mem owned⟩⟩
  rw [show rowOfNames ns = Pivot.rename (NAE.placedName g.gadget w) (rowOfNames raw) from
    relabel_rowOfNames (g.gadget.rowShape raw hraw).1 _] at present
  exact present

theorem wire_bounded_negative {limit : Nat} (g : OrientedWire limit) (q : Query)
    {w : Wire} (used : w ∈ NAE.wires (labels q.1)) {ρ : Nat → Nat} (inj : Function.Injective ρ) :
    let image := relabelQuery ρ (wireTransform g q)
    let ports := (ρ (wirePorts w).1,ρ (wirePorts w).2)
    ∃ c ∈ Ports.Bundle.withinPins image ports,
      c ⊆ (wirePrivateNames g w).map ρ ∧
        Ports.BoundedPhase.inspect (templateInterior g).length image ports c = some false := by
  let image := relabelQuery ρ (wireTransform g q)
  let ports : Ports.Ends := (ρ (wirePorts w).1,ρ (wirePorts w).2)
  let names := (wirePrivateNames g w).map ρ
  have owned := (finite_wire_isolated g q used).relabel inj
  have meaning (x : Nat) : (∃ z, z ∈ wirePrivateNames g w ∧ ρ z = x) ↔ x ∈ names :=
    List.mem_map.symm
  have isolated : IsolatedNames image ports (· ∈ names) := by
    refine ⟨fun x hx => owned.offPorts x ((meaning x).mpr hx),fun x hx => owned.offPins x ((meaning x).mpr hx),?_⟩
    intro r hr x hx inside y hy
    exact (owned.closed r hr x hx ((meaning x).mpr inside) y hy).imp (meaning y).mp id
  have heard : recognizeWire g (Ports.body image.1 names,ports) = true :=
    recognizeWire_of_embedding (fn := ρ ∘ NAE.placedName g.gadget w)
      (.inl ⟨congrArg ρ (NAE.placed_A g.gadget w),congrArg ρ (NAE.placed_B g.gadget w)⟩)
      (relabelled_wire_rows_in_private_body g q used ρ)
  have missing : ¬ Pinned (Ports.body image.1 names,ports) := by
    rintro ⟨a,model,left,right⟩
    exact Bool.noConfusion (left.symm.trans ((recognizeWire_equal heard model).trans right))
  exact isolated_detects_equality isolated (fun eq => distinct_wire_ports w (inj eq))
    (by simp [wirePrivateNames]) missing

theorem pair_merges_wire {limit : Nat} (g : OrientedWire limit) (q : Query)
    {w : Wire} (used : w ∈ NAE.wires (labels q.1)) {ρ : Nat → Nat} (inj : Function.Injective ρ) :
    let image := relabelQuery ρ (wireTransform g q)
    let ports := (ρ (wirePorts w).1,ρ (wirePorts w).2)
    Ports.BoundedPhase.pairProposal (templateInterior g).length image ports =
      some (Ports.Closure.summarized image ports (Ports.Bundle.gathered image ports) false) := by
  obtain ⟨c,active,_,hit⟩ := wire_bounded_negative g q used inj
  exact Ports.BoundedPhase.pair_forces active hit

theorem bounded_select_hits_wire_image {limit : Nat} (g : OrientedWire limit) (q : Query)
    (present : q.1 ≠ []) {ρ : Nat → Nat} (inj : Function.Injective ρ) :
    ∃ out, Ports.BoundedPhase.select (templateInterior g).length (relabelQuery ρ (wireTransform g q)) = some out := by
  let image := relabelQuery ρ (wireTransform g q)
  obtain ⟨w,used⟩ := wires_of_nonempty present
  let ports : Ports.Ends := (ρ (wirePorts w).1,ρ (wirePorts w).2)
  have apart : ports.1 ≠ ports.2 := fun eq => distinct_wire_ports w (inj eq)
  have known := wire_body_recognized g q used inj (p := ports) (.inl rfl)
  have needs := forced_names_live apart (fun _ model => recognizeWire_equal known model)
  have key (x : Nat) (live : x ∈ Pivot.names (Ports.body image.1 (Ports.Bundle.gathered image ports))) :
      x ∈ Ports.Closure.keys image := by
    obtain ⟨r,hr,hx⟩ := List.mem_flatMap.mp live
    exact List.mem_dedup.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨r,(List.mem_filter.mp hr).1,hx⟩)))
  exact Ports.BoundedPhase.select_possible
    (Ports.BoundedFree.portPairs_exact.mpr ⟨key _ needs.1,key _ needs.2⟩)
    (pair_merges_wire g q used inj)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage
