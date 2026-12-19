import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityExpandedWiredHardness

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage

open SignedSharing (Form Triple)
open Merge (Arc Walk)
open NAE (Wire)

private theorem support_pair {f : Form} {x y : Nat} (used : (x,y) ∈ support f) :
    ∃ r ∈ f, x ∈ Names r ∧ y ∈ Names r := by
  obtain ⟨r,hr,same⟩ := List.mem_flatMap.mp (List.mem_filter.mp (List.mem_dedup.mp used)).1
  obtain ⟨a,b,c⟩ := r
  simp only [rowEdges,List.mem_cons,List.not_mem_nil,or_false] at same
  rcases same with h | h
  · rcases Nat.le_total a b with ab | ba
    · simp only [edge,min_eq_left ab,max_eq_right ab,Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl⟩
      exact ⟨_,hr,by simp [Names,Pivot.rowNames],by simp [Names,Pivot.rowNames]⟩
    · simp only [edge,min_eq_right ba,max_eq_left ba,Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl⟩
      exact ⟨_,hr,by simp [Names,Pivot.rowNames],by simp [Names,Pivot.rowNames]⟩
  · rcases Nat.le_total a c with ac | ca
    · simp only [edge,min_eq_left ac,max_eq_right ac,Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl⟩
      exact ⟨_,hr,by simp [Names,Pivot.rowNames],by simp [Names,Pivot.rowNames]⟩
    · simp only [edge,min_eq_right ca,max_eq_left ca,Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl⟩
      exact ⟨_,hr,by simp [Names,Pivot.rowNames],by simp [Names,Pivot.rowNames]⟩

private theorem primal_pair {f : Form} {x y : Nat} (used : (x,y) ∈ Ports.primal f) :
    ∃ r ∈ f, x ∈ Names r ∧ y ∈ Names r := by
  obtain ⟨r,hr,hx,hy⟩ := support_pair used
  rcases List.mem_append.mp hr with live | rotated
  · exact ⟨r,live,hx,hy⟩
  · obtain ⟨s,live,rfl⟩ := List.mem_map.mp rotated
    have agrees (n : Nat) : n ∈ Names (Ports.rotate s) ↔ n ∈ Names s := by
      simp [Names,Pivot.rowNames,Ports.rotate,or_left_comm]
    exact ⟨s,live,(agrees x).mp hx,(agrees y).mp hy⟩

private theorem interior_pair {f : Form} {p : Ports.Ends} {x y : Nat}
    (hit : Arc (Ports.interiorGraph f p) x y) :
    y ≠ p.1 ∧ y ≠ p.2 ∧ ∃ r ∈ f, x ∈ Names r ∧ y ∈ Names r := by
  rcases hit with front | back
  · obtain ⟨first,_,last⟩ := Branch.mem_withoutVertex.mp front
    obtain ⟨raw,_,second⟩ := Branch.mem_withoutVertex.mp first
    exact ⟨second,last,primal_pair raw⟩
  · obtain ⟨first,last,_⟩ := Branch.mem_withoutVertex.mp back
    obtain ⟨raw,second,_⟩ := Branch.mem_withoutVertex.mp first
    obtain ⟨r,hr,hy,hx⟩ := primal_pair raw
    exact ⟨second,last,r,hr,hx,hy⟩

structure IsolatedNames (q : Query) (p : Ports.Ends) (inside : Nat → Prop) : Prop where
  offPorts : ∀ x, inside x → x ≠ p.1 ∧ x ≠ p.2
  offPins : ∀ x, inside x → x ≠ q.2.1 ∧ x ≠ q.2.2
  closed : ∀ r ∈ q.1, ∀ x ∈ Names r, inside x → ∀ y ∈ Names r, inside y ∨ y = p.1 ∨ y = p.2

private theorem stays_inside {q : Query} {p : Ports.Ends} {inside : Nat → Prop}
    (region : IsolatedNames q p inside) {x y : Nat} (found : Walk (Ports.interiorGraph q.1 p) x y)
    (start : inside x) : inside y := by
  induction found with
  | refl => exact start
  | tail _ step ih =>
    obtain ⟨lo,hi,r,hr,hx,hy⟩ := interior_pair step
    exact (region.closed r hr _ hx ih _ hy).resolve_right (fun h => h.elim lo hi)

theorem IsolatedNames.flood_subset {q : Query} {p : Ports.Ends} {inside : Nat → Prop}
    (region : IsolatedNames q p inside) {x : Nat} (start : inside x) :
    ∀ y ∈ Ports.flood (Ports.interiorGraph q.1 p) (Ports.interiorNames q.1 p) x, inside y :=
  fun _ used => stays_inside region (Ports.flood_exact.mp used).2 start

theorem gathered_contains_isolated {q : Query} {p : Ports.Ends} {inside : Nat → Prop}
    (region : IsolatedNames q p inside) {x : Nat} (has : inside x) (visible : x ∈ Pivot.names q.1) :
    x ∈ Ports.Bundle.gathered q p := by
  have available : x ∈ Ports.interiorNames q.1 p :=
    Ports.mem_interiorNames.mpr ⟨visible,(region.offPorts x has).1,(region.offPorts x has).2⟩
  let block := Ports.flood (Ports.interiorGraph q.1 p) (Ports.interiorNames q.1 p) x
  have member : block ∈ Ports.parts q.1 p := Ports.parts_exact.mpr ⟨x,available,rfl⟩
  have all (y : Nat) (used : y ∈ block) : inside y :=
    stays_inside region (Ports.flood_exact.mp used).2 has
  exact Ports.Bundle.gathered_exact.mpr ⟨block,Ports.Bundle.withinPins_exact.mpr
    ⟨member,fun used => (region.offPins _ (all _ used)).1 rfl,
      fun used => (region.offPins _ (all _ used)).2 rfl⟩,Ports.flood_exact.mpr ⟨available,.refl⟩⟩

def relabelQuery (ρ : Nat → Nat) (q : Query) : Query :=
  (q.1.map (Pivot.rename ρ),ρ q.2.1,ρ q.2.2)

theorem names_rename (ρ : Nat → Nat) (r : Triple) : Names (Pivot.rename ρ r) = (Names r).map ρ := rfl

theorem IsolatedNames.relabel {q : Query} {p : Ports.Ends} {inside : Nat → Prop}
    (region : IsolatedNames q p inside) {ρ : Nat → Nat} (inj : Function.Injective ρ) :
    IsolatedNames (relabelQuery ρ q) (ρ p.1,ρ p.2) (fun n => ∃ x, inside x ∧ ρ x = n) := by
  constructor
  · rintro _ ⟨x,marked,rfl⟩
    exact ⟨fun eq => (region.offPorts x marked).1 (inj eq),
      fun eq => (region.offPorts x marked).2 (inj eq)⟩
  · rintro _ ⟨x,marked,rfl⟩
    exact ⟨fun eq => (region.offPins x marked).1 (inj eq),
      fun eq => (region.offPins x marked).2 (inj eq)⟩
  · intro r listed x hx hxPrivate y hy
    obtain ⟨raw,used,rfl⟩ := List.mem_map.mp listed
    rw [names_rename] at hx hy
    obtain ⟨sx,sxIn,rfl⟩ := List.mem_map.mp hx
    obtain ⟨sy,syIn,rfl⟩ := List.mem_map.mp hy
    obtain ⟨a,marked,same⟩ := hxPrivate
    have sxPrivate : inside sx := inj same ▸ marked
    rcases region.closed raw used sx sxIn sxPrivate sy syIn with keep | lo | hi
    · exact Or.inl ⟨sy,keep,rfl⟩
    · exact Or.inr (Or.inl (congrArg ρ lo))
    · exact Or.inr (Or.inr (congrArg ρ hi))

theorem IsolatedNames.swap {q : Query} {p : Ports.Ends} {inside : Nat → Prop}
    (region : IsolatedNames q p inside) : IsolatedNames q (p.2,p.1) inside :=
  ⟨fun x hx => ⟨(region.offPorts x hx).2,(region.offPorts x hx).1⟩,region.offPins,
    fun r hr x hx marked y hy => (region.closed r hr x hx marked y hy).imp id Or.symm⟩

def wirePorts (w : Wire) : Ports.Ends := (NAE.rootName w.2,NAE.slotName w.1)

theorem wire_row_at_aux {limit : Nat} (g : OrientedWire limit) (q : Query) {w : Wire}
    (wired : w ∈ NAE.wires (labels q.1)) {r : Triple} (listed : r ∈ (wireTransform g q).1)
    {n : Nat} (hx : NAE.auxName w.1 n ∈ Names r) :
    ∃ ns ∈ NAE.wireRows g.gadget w, r = rowOfNames ns := by
  obtain ⟨ns,live,rfl⟩ := List.mem_map.mp listed
  rw [names_rowOfNames (NAE.wiredRows_shape _ _ live).1] at hx
  rcases List.mem_append.mp live with main | attach
  · obtain ⟨p,_,rfl⟩ := NAE.mem_baseRows.mp main
    obtain ⟨j,_,_,eq⟩ := NAE.slot_mem_index (List.mem_toFinset.mpr hx)
    exact (aux_not_slot _ _ _ eq).elim
  · obtain ⟨w',present,inside⟩ := List.mem_flatMap.mp attach
    have key : w.1 = w'.1 := by
      rcases NAE.wire_vertex g.gadget w' (NAE.mem_row_vertices.mpr ⟨ns,inside,hx⟩) with root | slot | ⟨k,aux⟩
      · exact (aux_not_root _ _ _ root).elim
      · exact (aux_not_slot _ _ _ slot).elim
      · exact aux_same_index aux
    obtain ⟨i,a⟩ := w
    obtain ⟨j,b⟩ := w'
    change i = j at key
    subst j
    have same := NAE.indexed_wire_unique (NAE.wires_unique (labels q.1)) wired present
    subst b
    exact ⟨ns,inside,rfl⟩

theorem wire_names_isolated {limit : Nat} (g : OrientedWire limit) (q : Query) {w : Wire}
    (wired : w ∈ NAE.wires (labels q.1)) :
    IsolatedNames (wireTransform g q) (wirePorts w) (fun x => ∃ n, x = NAE.auxName w.1 n) := by
  constructor
  · rintro _ ⟨n,rfl⟩
    exact ⟨aux_not_root w.1 n w.2,aux_not_slot w.1 n w.1⟩
  · rintro _ ⟨n,rfl⟩
    exact ⟨aux_not_root w.1 n q.2.1,aux_not_root w.1 n q.2.2⟩
  · intro r listed x hx marked y hy
    obtain ⟨n,rfl⟩ := marked
    obtain ⟨ns,inside,rfl⟩ := wire_row_at_aux g q wired listed hx
    rw [names_rowOfNames (NAE.wireRows_shape g.gadget w inside).1] at hy
    rcases NAE.wire_vertex g.gadget w (NAE.mem_row_vertices.mpr ⟨ns,inside,hy⟩) with root | slot | aux
    · exact Or.inr (Or.inl root)
    · exact Or.inr (Or.inr slot)
    · exact Or.inl aux

theorem gathered_contains_relabelled_wire {limit : Nat} (g : OrientedWire limit) (q : Query)
    {w : Wire} (used : w ∈ NAE.wires (labels q.1)) {ρ : Nat → Nat} (inj : Function.Injective ρ)
    {p : Ports.Ends} (ends : p = (ρ (wirePorts w).1,ρ (wirePorts w).2) ∨
      p = (ρ (wirePorts w).2,ρ (wirePorts w).1)) :
    ∀ r ∈ g.gadget.rows.map rowOfNames,
      Pivot.rename (ρ ∘ NAE.placedName g.gadget w) r ∈
        Ports.body (relabelQuery ρ (wireTransform g q)).1 (Ports.Bundle.gathered (relabelQuery ρ (wireTransform g q)) p) := by
  let image := relabelQuery ρ (wireTransform g q)
  let inside : Nat → Prop := fun n => ∃ x, (∃ k, x = NAE.auxName w.1 k) ∧ ρ x = n
  have initial := (wire_names_isolated g q used).relabel inj
  have privatePart : IsolatedNames image p inside := ends.elim (fun eq => eq.symm ▸ initial)
    (fun eq => eq.symm ▸ initial.swap)
  intro r templateUsed
  obtain ⟨raw,rawIn,rfl⟩ := List.mem_map.mp templateUsed
  let ns := raw.map (NAE.placedName g.gadget w)
  have wireMem : ns ∈ NAE.wireRows g.gadget w := List.mem_map_of_mem rawIn
  have imageMem : Pivot.rename ρ (rowOfNames ns) ∈ image.1 :=
    List.mem_map_of_mem (List.mem_map_of_mem (List.mem_append_right _ (List.mem_flatMap.mpr ⟨w,used,wireMem⟩)))
  obtain ⟨k,auxIn⟩ := wire_has_aux g.gadget wireMem
  have nsAux : NAE.auxName w.1 k ∈ Names (rowOfNames ns) := by
    rw [names_rowOfNames (NAE.wireRows_shape g.gadget w wireMem).1]
    exact List.mem_toFinset.mp auxIn
  have relabelledAux : ρ (NAE.auxName w.1 k) ∈ Names (Pivot.rename ρ (rowOfNames ns)) := by
    rw [names_rename]
    exact List.mem_map_of_mem nsAux
  have chosen := gathered_contains_isolated privatePart ⟨_,⟨k,rfl⟩,rfl⟩
    (List.mem_flatMap.mpr ⟨_,imageMem,relabelledAux⟩)
  have hit := List.mem_filter.mpr ⟨imageMem,(Ports.touches_exact ..).mpr ⟨_,relabelledAux,chosen⟩⟩
  rw [show rowOfNames ns = Pivot.rename (NAE.placedName g.gadget w) (rowOfNames raw) from
    relabel_rowOfNames (g.gadget.rowShape raw rawIn).1 _] at hit
  exact hit

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage
