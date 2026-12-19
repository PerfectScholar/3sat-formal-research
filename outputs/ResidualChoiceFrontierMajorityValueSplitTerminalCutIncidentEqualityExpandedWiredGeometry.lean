import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityExpandedWired

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage

open SignedSharing (Form Triple Source rowHolds)
open Cslib.Logic.PL
open NAE (EqualityGadget Hypergraph ThreeUniform LargeUnions Wire)

private theorem slot_not_root (i x : Nat) : NAE.slotName i ≠ NAE.rootName x := by
  intro eq
  cases NAE.code_injective eq

theorem aux_not_root (i v x : Nat) : NAE.auxName i v ≠ NAE.rootName x := by
  intro eq
  cases NAE.code_injective eq

theorem aux_not_slot (i v j : Nat) : NAE.auxName i v ≠ NAE.slotName j := by
  intro eq
  have no := (Prod.mk.inj (Sum.inr.inj (NAE.code_injective eq))).2
  omega

theorem aux_same_index {i v j k : Nat} (eq : NAE.auxName i v = NAE.auxName j k) : i = j :=
  (Prod.mk.inj (Sum.inr.inj (NAE.code_injective eq))).1

theorem wire_has_aux {limit : Nat} (g : EqualityGadget limit) {w : Wire} {r : List Nat}
    (live : r ∈ NAE.wireRows g w) : ∃ v, NAE.auxName w.1 v ∈ r.toFinset := by
  by_contra no
  have subset : r.toFinset ⊆ {NAE.rootName w.2, NAE.slotName w.1} := by
    intro x hx
    have seen := NAE.mem_row_vertices.mpr ⟨r,live,List.mem_toFinset.mp hx⟩
    rcases NAE.wire_vertex g w seen with rfl | rfl | ⟨v,rfl⟩
    · simp
    · simp
    · exact (no ⟨v,hx⟩).elim
  have bound := (Finset.card_le_card subset).trans (DistinctSupports.card_pair ..)
  obtain ⟨len,nd⟩ := NAE.wireRows_shape g w live
  rw [List.toFinset_card_of_nodup nd,len] at bound
  omega

private theorem wire_base_apart {limit : Nat} (g : EqualityGadget limit) {w : Wire} {r : List Nat}
    (live : r ∈ NAE.wireRows g w) (i : Nat) : r.toFinset ≠ (NAE.slotRow i).toFinset := by
  intro same
  obtain ⟨a,seen⟩ := wire_has_aux g live
  obtain ⟨j,_,_,eq⟩ := NAE.slot_mem_index (same ▸ seen)
  exact aux_not_slot _ _ _ eq

private theorem same_base {i j : Nat} (same : (NAE.slotRow i).toFinset = (NAE.slotRow j).toFinset) :
    NAE.slotRow i = NAE.slotRow j := by
  have first : NAE.slotName (3*i) ∈ (NAE.slotRow i).toFinset := by simp [NAE.slotRow]
  obtain ⟨k,kl,ku,eq⟩ := NAE.slot_mem_index (same ▸ first)
  have kEq := NAE.slot_injective eq
  have index : i = j := by omega
  rw [index]

private theorem same_wire_source {limit : Nat} (g : EqualityGadget limit) {f : CNF Nat}
    {w w' : Wire} (used : w ∈ NAE.wires f) (used' : w' ∈ NAE.wires f)
    {r r' : List Nat} (live : r ∈ NAE.wireRows g w) (live' : r' ∈ NAE.wireRows g w')
    (same : r.toFinset = r'.toFinset) : w = w' := by
  obtain ⟨a,seen⟩ := wire_has_aux g live
  have other := NAE.mem_row_vertices.mpr ⟨r',live',List.mem_toFinset.mp (same ▸ seen)⟩
  rcases NAE.wire_vertex g w' other with root | slot | ⟨k,aux⟩
  · exact (aux_not_root _ _ _ root).elim
  · exact (aux_not_slot _ _ _ slot).elim
  · have index := aux_same_index aux
    obtain ⟨i,u⟩ := w
    obtain ⟨j,v⟩ := w'
    change i = j at index
    subst j
    have source := NAE.indexed_wire_unique (NAE.wires_unique f) used used'
    rw [source]

private theorem within_wire {limit : Nat} (g : OrientedWire limit) {w : Wire} {r r' : List Nat}
    (live : r ∈ NAE.wireRows g.gadget w) (also : r' ∈ NAE.wireRows g.gadget w)
    (same : r.toFinset = r'.toFinset) : r = r' := by
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp live
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp also
  have injective := NAE.placed_injective g.gadget w
  have test (ns : List Nat) (x : Nat) :
      NAE.placedName g.gadget w x ∈ (ns.map (NAE.placedName g.gadget w)).toFinset ↔ x ∈ ns := by
    simp [List.mem_map,injective.eq_iff]
  have before : s.toFinset = t.toFinset := by
    ext x
    simp only [List.mem_toFinset]
    rw [← test s x,← test t x,same]
  rw [g.uniqueRows s hs t ht before]

theorem wiredRows_same_support {limit : Nat} (g : OrientedWire limit) (f : Form)
    {r s : List Nat} (hr : r ∈ NAE.wiredRows g.gadget (labels f))
    (hs : s ∈ NAE.wiredRows g.gadget (labels f)) (same : r.toFinset = s.toFinset) : r = s := by
  rcases List.mem_append.mp hr with main | attach <;>
    rcases List.mem_append.mp hs with main' | attach'
  · obtain ⟨p,_,rfl⟩ := NAE.mem_baseRows.mp main
    obtain ⟨q,_,rfl⟩ := NAE.mem_baseRows.mp main'
    exact same_base same
  · obtain ⟨p,_,rfl⟩ := NAE.mem_baseRows.mp main
    obtain ⟨w,_,used⟩ := List.mem_flatMap.mp attach'
    exact (wire_base_apart g.gadget used p.2 same.symm).elim
  · obtain ⟨p,_,rfl⟩ := NAE.mem_baseRows.mp main'
    obtain ⟨w,_,used⟩ := List.mem_flatMap.mp attach
    exact (wire_base_apart g.gadget used p.2 same).elim
  · obtain ⟨w,used,inside⟩ := List.mem_flatMap.mp attach
    obtain ⟨w',used',inside'⟩ := List.mem_flatMap.mp attach'
    have eq := same_wire_source g.gadget used used' inside inside' same
    subst w'
    exact within_wire g inside inside' same

theorem layout_has_orientation {limit : Nat} (g : OrientedWire limit) (f : Form) :
    ∃ orient : Finset Nat → Triple, Supports (NAE.edgesOf (NAE.wiredRows g.gadget (labels f))) orient ∧
      wiredForm g f ⊆ orientedRows (NAE.edgesOf (NAE.wiredRows g.gadget (labels f))) orient := by
  classical
  let rs := NAE.wiredRows g.gadget (labels f)
  let edges := NAE.edgesOf rs
  have witness (e : Finset Nat) : ∃ ns : List Nat, e ∈ edges → ns ∈ rs ∧ ns.toFinset = e := by
    by_cases live : e ∈ edges
    · obtain ⟨ns,used,same⟩ := NAE.mem_edgesOf.mp live
      exact ⟨ns,fun _ => ⟨used,same⟩⟩
    · exact ⟨[],fun bad => (live bad).elim⟩
  choose ns found using witness
  let orient := rowOfNames ∘ ns
  have aligned : Supports edges orient := by
    intro e he
    obtain ⟨used,same⟩ := found e he
    change (Names (rowOfNames (ns e))).toFinset = e
    rw [names_rowOfNames (NAE.wiredRows_shape _ _ used).1]
    exact same
  refine ⟨orient,aligned,?_⟩
  intro r used
  obtain ⟨raw,live,rfl⟩ := List.mem_map.mp used
  have inside : raw.toFinset ∈ edges := NAE.mem_edgesOf.mpr ⟨raw,live,rfl⟩
  have same := wiredRows_same_support g f (found _ inside).1 live (found _ inside).2
  exact List.mem_map.mpr ⟨raw.toFinset,Finset.mem_toList.mpr inside,congrArg rowOfNames same⟩

private theorem linear_subform {f g : Form} (inside : f ⊆ g) (linear : Linear g) : Linear f :=
  ⟨fun r hr => linear.1 r (inside hr),fun r hr s hs => linear.2 r (inside hr) s (inside hs)⟩

theorem wiredForm_linear {cap : Nat} (g : OrientedWire (cap+2)) (f : Form) : Linear (wiredForm g f) := by
  obtain ⟨orient,shape,inside⟩ := layout_has_orientation g f
  have size : ThreeUniform (NAE.edgesOf (NAE.wiredRows g.gadget (labels f))) :=
    NAE.uniform_of_rows (fun _ used => NAE.wiredRows_shape g.gadget (labels f) used)
  have expand := NAE.wired_expands g.gadget (labels f)
  exact linear_subform inside (oriented_linear size shape
    (fun t sub live bound => expand t sub live (by omega)))

theorem wired_pin_probe {cap d : Nat} (g : OrientedWire (cap+2)) (f : Form) (bounded : d ≤ cap)
    {u v : Nat} (apart : u ≠ v) (s t : Bool) :
    Probe.scan d (((body (wiredForm g f)).restrict u s).restrict v t) = false := by
  obtain ⟨orient,shape,inside⟩ := layout_has_orientation g f
  have size : ThreeUniform (NAE.edgesOf (NAE.wiredRows g.gadget (labels f))) :=
    NAE.uniform_of_rows (fun _ used => NAE.wiredRows_shape g.gadget (labels f) used)
  have expand := NAE.wired_expands g.gadget (labels f)
  have misses := oriented_two_pin_probe (d := d) size shape
    (fun x sub live bound => expand x sub live (by omega)) apart s t
  apply Bool.eq_false_iff.mpr
  intro success
  have moved := (Probe.scan_trace _ _ success).mono
    (Probe.restrict_mono (Probe.restrict_mono (body_subset inside) u s) v t)
  have no := Probe.trace_scan _ _ moved
  rw [misses] at no
  exact Bool.noConfusion no

theorem wired_no_evidence {cap d : Nat} (g : OrientedWire (cap+2)) (f : Form) (bounded : d ≤ cap) :
    HornPair.evidenceAt d (body (wiredForm g f)) = [] := by
  apply List.filter_eq_nil_iff.mpr
  rintro ⟨u,v,bit⟩ present
  have less := ((HornPair.pair_iff ..).mp present).2.2
  have missed := wired_pin_probe g f bounded (Nat.ne_of_lt less) false
    (!(SignedPropagationSubstitution.signedValue false bit))
  simp [HornPair.detectsAt,HornPair.badPhase,missed]

def LocalPinFreedom (limit : Nat) (f : Form) : Prop :=
  ∀ r : Form, r ⊆ f → r.length ≤ limit → ∀ u v : Nat, u ≠ v → ∀ s t : Bool,
    ∃ a, Source r a ∧ a u = s ∧ a v = t

theorem wired_local_pin_freedom {limit : Nat} (g : OrientedWire limit) (f : Form) :
    LocalPinFreedom limit (wiredForm g f) := by
  obtain ⟨orient,shape,inside⟩ := layout_has_orientation g f
  let edges := NAE.edgesOf (NAE.wiredRows g.gadget (labels f))
  have size : ThreeUniform edges :=
    NAE.uniform_of_rows (fun _ used => NAE.wiredRows_shape g.gadget (labels f) used)
  have expand : LargeUnions edges limit := NAE.wired_expands g.gadget (labels f)
  intro r contains short u v apart s t
  let selected := NAE.edgesOf (r.map Names)
  have selectedIn : selected ⊆ edges := by
    intro e he
    obtain ⟨ns,nsIn,rfl⟩ := NAE.mem_edgesOf.mp he
    obtain ⟨row,used,rfl⟩ := List.mem_map.mp nsIn
    obtain ⟨edge,recorded,same⟩ := List.mem_map.mp (inside (contains used))
    have listed : edge ∈ edges := Finset.mem_toList.mp recorded
    rw [← same,shape edge listed]
    exact listed
  have count : selected.card ≤ limit := by
    calc
      selected.card ≤ ((r.map Names).map List.toFinset).length := List.toFinset_card_le _
      _ = r.length := by simp
      _ ≤ limit := short
  let seed : Finset Nat := {u,v}
  let start : Nat → Bool := Function.update (Function.update (fun _ => false) u s) v t
  have small : seed.card ≤ 2 := DistinctSupports.card_pair u v
  have known : ∀ e ∈ selected, e ⊆ seed → rowHolds (orient e) start := by
    intro e he cover
    have edgeCount := size e (selectedIn he)
    have bound := Finset.card_le_card cover
    omega
  obtain ⟨a,stable,valid⟩ := extend_oriented selected orient seed start
    (fun e he => size e (selectedIn he)) (fun e he => shape e (selectedIn he))
    (fun sub subset live bounded => expand sub (subset.trans selectedIn) live (bounded.trans count))
    known (.inl small)
  refine ⟨a,?_,?_,?_⟩
  · intro row used
    obtain ⟨e,live,eq⟩ := List.mem_map.mp (inside (contains used))
    have selectedEdge : e ∈ selected := NAE.mem_edgesOf.mpr
      ⟨Names row,List.mem_map_of_mem used,by rw [← eq,shape e (Finset.mem_toList.mp live)]⟩
    rw [← eq]
    exact valid e selectedEdge
  · exact (stable u (by simp [seed])).trans (by simp [start,Function.update_of_ne apart])
  · exact (stable v (by simp [seed])).trans (by simp [start])

private theorem root_from_wire {limit : Nat} (g : EqualityGadget limit) {w : Wire} {r : List Nat}
    (live : r ∈ NAE.wireRows g w) {x : Nat} (named : NAE.rootName x ∈ r) : x = w.2 := by
  have seen := NAE.mem_row_vertices.mpr ⟨r,live,named⟩
  rcases NAE.wire_vertex g w seen with root | slot | ⟨n,aux⟩
  · exact Sum.inl.inj (NAE.code_injective root)
  · exact (slot_not_root _ _ slot.symm).elim
  · exact (aux_not_root _ _ _ aux.symm).elim

private theorem base_no_root (i x : Nat) : NAE.rootName x ∉ NAE.slotRow i := by
  intro named
  obtain ⟨j,_,_,eq⟩ := NAE.slot_mem_index (List.mem_toFinset.mpr named)
  exact slot_not_root j x eq.symm

theorem wireTransform_separates_pins {limit : Nat} (g : OrientedWire limit) {q : Query}
    (apart : q.2.1 ≠ q.2.2) (r : Triple) (used : r ∈ (wireTransform g q).1) :
    ¬ ((wireTransform g q).2.1 ∈ Names r ∧ (wireTransform g q).2.2 ∈ Names r) := by
  intro both
  obtain ⟨ns,live,rfl⟩ := List.mem_map.mp used
  rw [names_rowOfNames (NAE.wiredRows_shape _ _ live).1] at both
  rcases List.mem_append.mp live with main | attach
  · obtain ⟨p,_,rfl⟩ := NAE.mem_baseRows.mp main
    exact base_no_root p.2 _ both.1
  · obtain ⟨w,_,inside⟩ := List.mem_flatMap.mp attach
    exact apart ((root_from_wire g.gadget inside both.1).trans
      (root_from_wire g.gadget inside both.2).symm)

theorem wireTransform_anchors_decline {cap : Nat} (g : OrientedWire (cap+2)) {q : Query}
    (apart : q.2.1 ≠ q.2.2) (present : q.1 ≠ []) :
    Anchors.decide (wireTransform g q) = none := by
  have pins : NAE.rootName q.2.1 ≠ NAE.rootName q.2.2 :=
    fun eq => apart (Sum.inl.inj (NAE.code_injective eq))
  obtain ⟨r,used⟩ := List.exists_mem_of_ne_nil _ present
  have label : labelRow r ∈ labels q.1 := List.mem_map_of_mem used
  have someLabel : labelRow r ∈ (labels q.1).zipIdx.map Prod.fst := by simpa using label
  obtain ⟨p,pIn,_⟩ := List.mem_map.mp someLabel
  have base : NAE.slotRow p.2 ∈ NAE.wiredRows g.gadget (labels q.1) :=
    List.mem_append_left _ (NAE.mem_baseRows.mpr ⟨p,pIn,rfl⟩)
  have row : rowOfNames (NAE.slotRow p.2) ∈ wiredForm g q.1 := List.mem_map_of_mem base
  have clear : ∀ n ∈ Names (rowOfNames (NAE.slotRow p.2)),
      n ≠ NAE.rootName q.2.1 ∧ n ≠ NAE.rootName q.2.2 := by
    intro n named
    rw [names_rowOfNames (NAE.slotRow_shape _).1] at named
    exact ⟨fun eq => base_no_root p.2 _ (eq ▸ named),fun eq => base_no_root p.2 _ (eq ▸ named)⟩
  rcases eq : rowOfNames (NAE.slotRow p.2) with ⟨x,y,z⟩
  rw [eq] at row clear
  exact anchor_declines_seedless (q := wireTransform g q) (wiredForm_linear g q.1) pins
    (wireTransform_separates_pins g apart) row clear

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage
