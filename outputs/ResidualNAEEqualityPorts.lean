import ResidualNAEClosedDomains

namespace CanonicalResidual.NAE

def coveredFrom (start : Finset Nat) (edges : List (Finset Nat)) : Finset Nat :=
  start ∪ edges.toFinset.biUnion id

def ConnectedFrom (start : Finset Nat) : List (Finset Nat) → Prop
  | [] => True
  | e :: tail => (start ∩ e).Nonempty ∧ ConnectedFrom (start ∪ e) tail

private theorem covered_cons (start e : Finset Nat) (tail : List (Finset Nat)) :
    coveredFrom start (e::tail) = coveredFrom (start ∪ e) tail := by
  simp [coveredFrom,Finset.biUnion_insert,Finset.union_assoc]

private theorem cover_bound (s : Finset Nat) (path : List (Finset Nat))
    (size : ∀ r ∈ path, r.card = 3) (connected : ConnectedFrom s path) :
    (coveredFrom s path).card ≤ s.card + 2 * path.length := by
  induction path generalizing s with
  | nil => simp [coveredFrom]
  | cons e tail ih =>
    change (s ∩ e).Nonempty ∧ ConnectedFrom (s ∪ e) tail at connected
    have meet := Finset.card_pos.mpr connected.1
    have up := Finset.card_union_add_card_inter s e
    have shape := size e List.mem_cons_self
    have rest := ih (s ∪ e) (fun r hr => size r (List.mem_cons_of_mem _ hr)) connected.2
    rw [covered_cons]
    simp only [List.length_cons]
    omega

theorem removed_ports_separated {edges : Hypergraph} {limit : Nat}
    (size : ThreeUniform edges) (expand : LargeUnions edges limit) {e : Finset Nat} (he : e ∈ edges)
    {u v : Nat} (hu : u ∈ e) (hv : v ∈ e) (apart : u ≠ v) (path : List (Finset Nat))
    (unique : path.Nodup) (inside : ∀ r ∈ path, r ∈ edges.erase e)
    (start : ConnectedFrom {u} path) (finish : v ∈ coveredFrom {u} path) :
    limit ≤ path.length := by
  by_contra! short
  let selected := insert e path.toFinset
  have no : e ∉ path.toFinset := by
    intro repeated
    exact (Finset.mem_erase.mp (inside e (List.mem_toFinset.mp repeated))).1 rfl
  have sub : selected ⊆ edges :=
    Finset.insert_subset_iff.mpr ⟨he,fun r hr => (Finset.mem_erase.mp (inside r (List.mem_toFinset.mp hr))).2⟩
  have count : selected.card = path.length + 1 := by
    rw [Finset.card_insert_of_notMem no,List.toFinset_card_of_nodup unique]
  have live : selected.Nonempty := ⟨e,Finset.mem_insert_self _ _⟩
  have lower := expand selected sub live (by omega)
  have covered := cover_bound {u} path (fun r hr => size r (sub (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hr)))) start
  have uCovered : u ∈ coveredFrom {u} path := by simp [coveredFrom]
  have shared : 1 < (e ∩ coveredFrom {u} path).card :=
    Finset.one_lt_card.mpr ⟨u,Finset.mem_inter.mpr ⟨hu,uCovered⟩,v,Finset.mem_inter.mpr ⟨hv,finish⟩,apart⟩
  have split := Finset.card_union_add_card_inter e (coveredFrom {u} path)
  have eq : selected.biUnion id = e ∪ coveredFrom {u} path := by
    rw [show selected = insert e path.toFinset from rfl,Finset.biUnion_insert]
    change e ∪ path.toFinset.biUnion id = e ∪ ({u} ∪ path.toFinset.biUnion id)
    rw [← Finset.union_assoc,Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hu)]
  rw [eq,count] at lower
  rw [size e he] at split
  simp only [Finset.card_singleton] at covered
  omega

private theorem cover_mono {a b : Hypergraph} (h : a ⊆ b) :
    a.biUnion id ⊆ b.biUnion id := by
  intro v hv
  obtain ⟨e,he,hit⟩ := Finset.mem_biUnion.mp hv
  exact Finset.mem_biUnion.mpr ⟨e,h he,hit⟩

theorem largeUnions_glue_deleted {base gadget : Hypergraph} {e : Finset Nat} {limit : Nat}
    (baseSize : ThreeUniform base) (gadgetSize : ThreeUniform gadget) (he : e ∈ gadget)
    (baseExpand : LargeUnions base limit) (gadgetExpand : LargeUnions gadget limit)
    (overlap : base.biUnion id ∩ (gadget.erase e).biUnion id ⊆ e) :
    LargeUnions (base ∪ gadget.erase e) limit := by
  have apart : Disjoint base (gadget.erase e) := by
    apply Finset.disjoint_left.mpr
    intro r hb hg
    have inside : r ⊆ e := fun v hv => overlap (Finset.mem_inter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨r,hb,hv⟩,Finset.mem_biUnion.mpr ⟨r,hg,hv⟩⟩)
    have eq := Finset.eq_of_subset_of_card_le inside (by rw [gadgetSize e he,baseSize r hb])
    exact (Finset.mem_erase.mp hg).1 eq
  intro selected sub live budget
  let left := selected ∩ base
  let right := selected ∩ gadget.erase e
  have leftBase : left ⊆ base := Finset.inter_subset_right
  have rightRest : right ⊆ gadget.erase e := Finset.inter_subset_right
  have rightGadget : right ⊆ gadget := rightRest.trans (Finset.erase_subset _ _)
  have disjoined : Disjoint left right := apart.mono leftBase rightRest
  have united : left ∪ right = selected := by
    ext r
    simp only [left,right,Finset.mem_union,Finset.mem_inter]
    constructor
    · exact fun h => h.elim And.left And.left
    · intro h
      exact (Finset.mem_union.mp (sub h)).elim (fun b => .inl ⟨h,b⟩) (fun g => .inr ⟨h,g⟩)
  by_cases nilLeft : left = ∅
  · have eq : selected = right := by simpa [nilLeft] using united.symm
    exact gadgetExpand selected (by rw [eq]; exact rightGadget) live budget
  by_cases nilRight : right = ∅
  · have eq : selected = left := by simpa [nilRight] using united.symm
    exact baseExpand selected (by rw [eq]; exact leftBase) live budget
  have sum : left.card + right.card = selected.card := by
    have counts := Finset.card_union_add_card_inter left right
    rw [united,Finset.disjoint_iff_inter_eq_empty.mp disjoined,Finset.card_empty,Nat.add_zero] at counts
    exact counts.symm
  have leftLive : left.Nonempty := Finset.nonempty_iff_ne_empty.mpr nilLeft
  have leftPositive := Finset.card_pos.mpr leftLive
  have boundLeft := baseExpand left leftBase leftLive (by omega)
  have eAbsent : e ∉ right := fun found => (Finset.mem_erase.mp (rightRest found)).1 rfl
  have countAdded : (insert e right).card = right.card + 1 := Finset.card_insert_of_notMem eAbsent
  have boundAdded := gadgetExpand (insert e right)
    (Finset.insert_subset_iff.mpr ⟨he,rightGadget⟩) ⟨e,Finset.mem_insert_self _ _⟩ (by omega)
  have meets : left.biUnion id ∩ right.biUnion id ⊆ e ∩ right.biUnion id := by
    intro v hv
    obtain ⟨hl,hr⟩ := Finset.mem_inter.mp hv
    exact Finset.mem_inter.mpr ⟨overlap (Finset.mem_inter.mpr
      ⟨cover_mono leftBase hl,cover_mono rightRest hr⟩),hr⟩
  have meetBound := Finset.card_le_card meets
  have unionAdded := Finset.card_union_add_card_inter e (right.biUnion id)
  rw [gadgetSize e he] at unionAdded
  rw [Finset.biUnion_insert,countAdded] at boundAdded
  change 2 * (right.card + 1) + 1 ≤ (e ∪ right.biUnion id).card at boundAdded
  have unionBoth := Finset.card_union_add_card_inter (left.biUnion id) (right.biUnion id)
  rw [← Finset.union_biUnion,united] at unionBoth
  omega

end CanonicalResidual.NAE

#print axioms CanonicalResidual.NAE.removed_ports_separated
#print axioms CanonicalResidual.NAE.largeUnions_glue_deleted
