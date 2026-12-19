import ResidualNAEDirectionalSpan

/-! Two boundary values can constrain only an edge containing both of them. -/
namespace CanonicalResidual.NAE

open CanonicalResidual.PhaseJoin.AffineCoordinateSpan (setBit reaches)
open CanonicalResidual.PhaseJoin.Cofactor (Assignment)
open Cslib.Logic.PL

noncomputable def anchoredEdges (edges : Hypergraph) (s : Finset Nat) (target : Assignment) : Hypergraph := by
  classical
  exact edges.filter (fun e => (e ∩ s).card = 2 ∧ ¬ Mixed (e ∩ s) target)

theorem anchoredEdges_congr {edges : Hypergraph} {s : Finset Nat} {a b : Assignment}
    (agrees : Agrees s a b) : anchoredEdges edges s a = anchoredEdges edges s b := by
  classical
  ext e
  have same : Mixed (e ∩ s) a ↔ Mixed (e ∩ s) b := by
    constructor
    · exact fun colored => mixed_transfer colored (fun v hv => agrees v (Finset.mem_inter.mp hv).2)
    · exact fun colored => mixed_transfer colored (fun v hv => (agrees v (Finset.mem_inter.mp hv).2).symm)
  simp only [anchoredEdges,Finset.mem_filter,same]

theorem anchoredEdges_mono {edges other : Hypergraph} {s : Finset Nat} {a : Assignment}
    (sub : edges ⊆ other) : anchoredEdges edges s a ⊆ anchoredEdges other s a := by
  classical
  intro e he
  obtain ⟨inside,condition⟩ := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨sub inside,condition⟩

theorem anchored_le_one {edges : Hypergraph} {k : Nat} (uniform : ThreeUniform edges)
    (expand : LargeUnions edges k) (enough : 2 ≤ k) (s : Finset Nat) (small : s.card ≤ 2) (a : Assignment) :
    (anchoredEdges edges s a).card ≤ 1 := by
  classical
  apply Finset.card_le_one_iff.mpr
  intro e f he hf
  have facts (q : Finset Nat) (proof : q ∈ anchoredEdges edges s a) :
      q ∈ edges ∧ (q ∩ s).card = 2 ∧ ¬ Mixed (q ∩ s) a := Finset.mem_filter.mp proof
  have onto (q : Finset Nat) (proof : q ∈ anchoredEdges edges s a) : q ∩ s = s :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [(facts q proof).2.1]; exact small)
  by_contra different
  have smallPair := pair_overlap_of_expand uniform expand enough (facts e he).1 (facts f hf).1 different
  have sub : e ∩ s ⊆ e ∩ f := by
    intro v hv
    obtain ⟨he',hs⟩ := Finset.mem_inter.mp hv
    have hf' : v ∈ f ∩ s := (onto f hf).symm ▸ hs
    exact Finset.mem_inter.mpr ⟨he',(Finset.mem_inter.mp hf').1⟩
  have overlap := Finset.card_le_card sub
  rw [(facts e he).2.1] at overlap
  omega

theorem exists_anchored_assignment {edges : Hypergraph} {k : Nat} (uniform : ThreeUniform edges)
    (expand : LargeUnions edges k) (enough : 2 ≤ k) (s : Finset Nat) (small : s.card ≤ 2)
    (target : Assignment) : ∃ a, Agrees s target a ∧ ∀ e ∈ anchoredEdges edges s a, Mixed e a := by
  classical
  by_cases nonempty : (anchoredEdges edges s target).Nonempty
  · obtain ⟨e,he⟩ := nonempty
    have only := anchored_le_one uniform expand enough s small target
    have facts : e ∈ edges ∧ (e ∩ s).card = 2 ∧ ¬ Mixed (e ∩ s) target := Finset.mem_filter.mp he
    obtain ⟨v,hv,off⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show s.card < e.card by rw [uniform e facts.1]; omega)
    obtain ⟨w,hw⟩ := Finset.card_pos.mp (by rw [facts.2.1]; decide : 0 < (e ∩ s).card)
    let a := Function.update target v (!(target w))
    have agrees : Agrees s target a := by
      intro x hx
      have separate : x ≠ v := fun eq => off (eq ▸ hx)
      exact Function.update_of_ne separate _ _
    have atW := agrees w (Finset.mem_inter.mp hw).2
    have atV : a v = !(target w) := by simp [a]
    have colorful : Mixed e a := by
      have used := (Finset.mem_inter.mp hw).1
      cases color : target w
      · exact ⟨v,hv,w,used,by simp [atV,color],atW.trans color⟩
      · exact ⟨w,used,v,hv,atW.trans color,by simp [atV,color]⟩
    refine ⟨a,agrees,fun q hq => ?_⟩
    have member : q ∈ anchoredEdges edges s target := (anchoredEdges_congr agrees).symm ▸ hq
    have same : q = e := Finset.card_le_one_iff.mp only member he
    exact same.symm ▸ colorful
  · exact ⟨target,fun _ _ => rfl,fun e he => False.elim (nonempty ⟨e,he⟩)⟩

private noncomputable def fixedVertices (edges : Hypergraph) (s : Finset Nat) (target : Assignment) :
    Finset Nat :=
  s ∪ (anchoredEdges edges s target).biUnion id

private theorem constant_of_not_mixed {s : Finset Nat} {a : Assignment} (mono : ¬ Mixed s a)
    {x y : Nat} (hx : x ∈ s) (hy : y ∈ s) : a x = a y := by
  cases sx : a x <;> cases sy : a y
  · rfl
  · exact False.elim (mono ⟨y,hy,x,hx,sy,sx⟩)
  · exact False.elim (mono ⟨x,hx,y,hy,sx,sy⟩)
  · rfl

private theorem forced_on_edge {e s : Finset Nat} {target a : Assignment} {v : Nat}
    (size : e.card = 3) (overlap : (e ∩ s).card = 2) (mono : ¬ Mixed (e ∩ s) target)
    (inside : v ∈ e) (free : v ∉ s) (agrees : Agrees s target a)
    (targetMixed : Mixed e target) (aMixed : Mixed e a) : a v = target v := by
  have subset : e ∩ s ⊆ e.erase v := by
    intro x hx
    obtain ⟨inEdge,pinned⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_erase.mpr ⟨fun equal => free (equal ▸ pinned),inEdge⟩
  have equal : e ∩ s = e.erase v := Finset.eq_of_subset_of_card_le subset (by
    rw [Finset.card_erase_of_mem inside,size,overlap])
  obtain ⟨w,hw⟩ := Finset.card_pos.mp (by rw [overlap]; decide : 0 < (e ∩ s).card)
  have force (z : Assignment) (ok : Mixed e z) (same : ∀ x ∈ e ∩ s, z x = target x) :
      z v ≠ target w := by
    intro wrong
    have every (x : Nat) (hx : x ∈ e) : z x = target w := by
      by_cases hit : x = v
      · simpa only [hit] using wrong
      · have shared : x ∈ e ∩ s := equal ▸ Finset.mem_erase.mpr ⟨hit,hx⟩
        exact (same x shared).trans (constant_of_not_mixed mono shared hw)
    obtain ⟨x,hx,y,hy,yes,no⟩ := ok
    have contradiction : true = false := yes.symm.trans ((every x hx).trans ((every y hy).symm.trans no))
    cases contradiction
  have left := force a aMixed (fun x hx => agrees x (Finset.mem_inter.mp hx).2)
  have right := force target targetMixed (fun _ _ => rfl)
  cases av : a v <;> cases tv : target v <;> cases sw : target w <;> simp_all

private theorem agrees_fixed {edges : Hypergraph} {s : Finset Nat} {target a : Assignment}
    (uniform : ThreeUniform edges)
    (consistent : ∀ e ∈ anchoredEdges edges s target, Mixed e target)
    (agrees : Agrees s target a) (colored : Coloring edges a) :
    Agrees (fixedVertices edges s target) target a := by
  classical
  intro v hv
  by_cases pinned : v ∈ s
  · exact agrees v pinned
  have near : v ∈ (anchoredEdges edges s target).biUnion id := (Finset.mem_union.mp hv).resolve_left pinned
  obtain ⟨e,he,inside⟩ := Finset.mem_biUnion.mp near
  have facts : e ∈ edges ∧ (e ∩ s).card = 2 ∧ ¬ Mixed (e ∩ s) target := Finset.mem_filter.mp he
  exact forced_on_edge (uniform e facts.1) facts.2.1 facts.2.2 inside pinned agrees
    (consistent e he) (colored e facts.1)

private theorem erase_mixed_of_free {edges : Hypergraph} {s : Finset Nat} {target : Assignment}
    (uniform : ThreeUniform edges) (small : s.card ≤ 2)
    {v : Nat} (free : v ∉ fixedVertices edges s target) :
    ∀ e ∈ edges, e.erase v ⊆ s → Mixed (e.erase v) target := by
  classical
  intro e he contained
  have inside : v ∈ e := by
    by_contra missing
    have cap := Finset.card_le_card contained
    rw [Finset.erase_eq_of_notMem missing,uniform e he] at cap
    omega
  have two : (e.erase v).card = 2 := by rw [Finset.card_erase_of_mem inside,uniform e he]
  have eq : e.erase v = s := Finset.eq_of_subset_of_card_le contained (two.symm ▸ small)
  have share : e ∩ s = s := Finset.inter_eq_right.mpr (eq ▸ Finset.erase_subset _ _)
  by_contra unmixed
  have chosen : e ∈ anchoredEdges edges s target := by
    apply Finset.mem_filter.mpr
    exact ⟨he, by rw [share,← eq]; exact ⟨two,unmixed⟩⟩
  exact free (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e,chosen,inside⟩))

private theorem direction_outside_fixed {edges : Hypergraph} {s : Finset Nat} {target : Assignment}
    (uniform : ThreeUniform edges) (expand : LargeUnions edges edges.card) (small : s.card ≤ 2)
    {v : Nat} (free : v ∉ fixedVertices edges s target) :
    ∃ a, Agrees s target a ∧ ∀ bit : Bool, Coloring edges (setBit a v bit) := by
  obtain ⟨a,agrees,mixed⟩ := extend_coloring_away edges s target v uniform expand small
    (erase_mixed_of_free uniform small free)
  refine ⟨a,agrees,fun bit e he => ?_⟩
  obtain ⟨x,hx,y,hy,yes,no⟩ := mixed e he
  obtain ⟨nx,hx⟩ := Finset.mem_erase.mp hx
  obtain ⟨ny,hy⟩ := Finset.mem_erase.mp hy
  exact ⟨x,hx,y,hy,(ite_eq_right nx).trans yes,(ite_eq_right ny).trans no⟩

theorem spans_anchored_slice {edges : Hypergraph} (uniform : ThreeUniform edges)
    (expand : LargeUnions edges edges.card) (s : Finset Nat) (target : Assignment) (small : s.card ≤ 2)
    (consistent : ∀ e ∈ anchoredEdges edges s target, Mixed e target) {P : Assignment → Prop}
    (closed : ∀ a b c : Assignment, P a → P b → P c → P (fun v => a v + b v + c v))
    (model : ∀ a, Agrees s target a → Coloring edges a → P a) : P target := by
  classical
  let scope := edges.biUnion id
  let fixed := fixedVertices edges s target
  let names := (scope \ fixed).toList
  let scatter (a : Assignment) : Assignment := fun x => if x ∈ scope then a x else target x
  have keepsColor (a : Assignment) (colored : Coloring edges a) : Coloring edges (scatter a) := by
    intro e he
    exact mixed_transfer (colored e he) (fun v hv => ite_eq_left (Finset.mem_biUnion.mpr ⟨e,he,hv⟩))
  have keepsAgreement (a : Assignment) {u : Finset Nat} (agrees : Agrees u target a) :
      Agrees u target (scatter a) := by
    intro x hx
    simp [scatter,agrees x hx]
  obtain ⟨a,agrees,colors⟩ := extend_coloring edges s target uniform expand
    (fun e he sub => False.elim (by have cap := Finset.card_le_card sub; rw [uniform e he] at cap; omega))
    (.inl (by omega))
  have pinned := keepsAgreement a (agrees_fixed uniform consistent agrees colors)
  apply reaches closed names (scatter a) target (model _ (keepsAgreement a agrees) (keepsColor a colors))
  · intro v absent
    by_cases known : v ∈ fixed
    · exact pinned v known
    · have outside : v ∉ scope := fun inScope => absent (Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨inScope,known⟩))
      exact ite_eq_right outside
  · intro v listed
    have ⟨inScope,free⟩ := Finset.mem_sdiff.mp (Finset.mem_toList.mp listed)
    obtain ⟨w,agrees,colors⟩ := direction_outside_fixed uniform expand small free
    refine ⟨scatter w,?_⟩
    have each (bit : Bool) : P (setBit (scatter w) v bit) := by
      have commutes : scatter (setBit w v bit) = setBit (scatter w) v bit := by
        funext x
        by_cases hit : x = v
        · simp [scatter,setBit,hit,inScope]
        · simp [scatter,setBit,hit]
      rw [← commutes]
      have kept : Agrees s target (setBit w v bit) := by
        intro x hx
        have ne : x ≠ v := fun eq => free (Finset.mem_union_left _ (eq ▸ hx))
        exact (ite_eq_right ne).trans (agrees x hx)
      exact model _ (keepsAgreement _ kept) (keepsColor _ (colors bit))
    exact ⟨each false,each true⟩

end CanonicalResidual.NAE

#print axioms CanonicalResidual.NAE.spans_anchored_slice
