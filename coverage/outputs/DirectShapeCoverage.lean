
import ResidualTransversalClassRelaxation
import Mathlib.Data.Finset.Card

namespace CanonicalResidual.Coverage.DirectShape

open ConflictTransversal ConflictTransversal.ClassRelaxation

theorem no_four_in_class {q : Input} (h : Shape q) (c : Color) (f : Fin 4 → Vertex)
    (inj : Function.Injective f) (labels : ∀ i, HasColor q (f i) c) : False := by
  classical
  have missing (i : Fin 4) : ∃ j, i ≠ j ∧ ¬ Adjacent q.1.2 (f i) (f j) := by
    by_contra absent
    obtain ⟨ns,sz,cover⟩ := h.bounded.degree (f i)
    let other := (Finset.univ : Finset (Fin 4)).erase i
    have sub : other.image f ⊆ ns.toFinset := by
      intro v used
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp used
      have ne : j ≠ i := (Finset.mem_erase.mp hj).1
      exact List.mem_toFinset.mpr (cover (f j) (by
        by_contra no
        exact absent ⟨j,Ne.symm ne,no⟩))
    have n := (Finset.card_le_card sub).trans ((List.toFinset_card_le ns).trans sz)
    have exactCard : (other.image f).card = 3 := by
      rw [Finset.card_image_of_injective _ inj]
      simp [other]
    omega
  obtain ⟨j,ne,no⟩ := missing 0
  have ex₁ : Exception q c (f 0) (f j) := ⟨fun eq => ne (inj eq), labels _, labels _, no⟩
  have existsOther : ∃ k : Fin 4, k ≠ 0 ∧ k ≠ j := by
    by_cases j₁ : j = 1
    · exact ⟨2,by decide,by simp [j₁]⟩
    · exact ⟨1,by decide,Ne.symm j₁⟩
  obtain ⟨k,off₁,off₂⟩ := existsOther
  obtain ⟨l,apart,miss⟩ := missing k
  have ex₂ : Exception q c (f k) (f l) := ⟨fun eq => apart (inj eq), labels _, labels _, miss⟩
  rcases h.one_exception ex₁ ex₂ with direct | swap
  · exact off₁ (inj direct.1.symm)
  · exact off₂ (inj swap.2.symm)

theorem no_four_vertex_path {q : Input} (h : Shape q) (f : Fin 4 → Vertex)
    (inj : Function.Injective f)
    (ab : Adjacent q.1.2 (f 0) (f 1)) (bc : Adjacent q.1.2 (f 1) (f 2))
    (cd : Adjacent q.1.2 (f 2) (f 3)) : False := by
  have endpoints {v w : Vertex} (edge : Adjacent q.1.2 v w) :
      v ∈ q.1.1.flatten ∧ w ∈ q.1.1.flatten := by
    rcases edge with e | e
    · exact h.bounded.endpoints _ e
    · exact (h.bounded.endpoints _ e).symm
  obtain ⟨a,ha⟩ := (h.labels_exact _).mp (endpoints ab).1
  obtain ⟨b,hb⟩ := (h.labels_exact _).mp (endpoints ab).2
  obtain ⟨c,hc⟩ := (h.labels_exact _).mp (endpoints bc).2
  obtain ⟨d,hd⟩ := (h.labels_exact _).mp (endpoints cd).2
  obtain rfl := h.within_class ha hb ab
  obtain rfl := h.within_class hb hc bc
  obtain rfl := h.within_class hc hd cd
  apply no_four_in_class h a f inj
  intro i
  fin_cases i <;> assumption


abbrev Reach (g : Instance Vertex) := Relation.ReflTransGen (Adjacent g.2)

private theorem reach_symm {g : Instance Vertex} {v w : Vertex} (p : Reach g v w) : Reach g w v := by
  induction p with
  | refl => exact .refl
  | tail _ edge ih => exact (Relation.ReflTransGen.single (r := Adjacent g.2) (Or.symm edge)).trans ih

private theorem reach_closed {g : Instance Vertex} {C : List Vertex}
    (closed : ∀ x ∈ C, ∀ y, Adjacent g.2 x y → y ∈ C)
    {v w : Vertex} (start : v ∈ C) (p : Reach g v w) : w ∈ C := by
  induction p with
  | refl => exact start
  | tail _ edge ih => exact closed _ ih _ edge

private theorem reach_first {g : Instance Vertex} {v w : Vertex} (p : Reach g v w)
    (different : v ≠ w) : ∃ x, v ≠ x ∧ Adjacent g.2 v x := by
  induction p with
  | refl => exact (different rfl).elim
  | @tail y z _ edge ih =>
    by_cases eq : v = y
    · subst y
      exact ⟨z,different,edge⟩
    · exact ih eq

noncomputable def componentKey (g : Instance Vertex) (v : Vertex) : Vertex := by
  classical
  exact (g.1.flatten.find? (fun w => decide (Reach g v w))).getD v

private theorem key_path (g : Instance Vertex) (v : Vertex) : Reach g v (componentKey g v) := by
  classical
  unfold componentKey
  cases h : g.1.flatten.find? (fun w => decide (Reach g v w)) with
  | some w =>
    change Reach g v w
    exact of_decide_eq_true (List.find?_some (p := fun x => decide (Reach g v x)) h)
  | none => exact .refl

private theorem same_key {g : Instance Vertex} {v w : Vertex} (p : Reach g v w) (hw : w ∈ g.1.flatten) :
    componentKey g v = componentKey g w := by
  classical
  have tests : ∀ x, Reach g v x ↔ Reach g w x :=
    fun _ => ⟨(reach_symm p).trans, p.trans⟩
  unfold componentKey
  have same : (g.1.flatten.find? (fun x => decide (Reach g v x))) =
      g.1.flatten.find? (fun x => decide (Reach g w x)) := by
    exact List.find?_congr (fun x _ => Bool.eq_iff_iff.mpr (by simp [tests x]))
  rw [same]
  cases found : g.1.flatten.find? (fun x => decide (Reach g w x)) with
  | some x => rfl
  | none =>
    exact False.elim ((List.find?_eq_none.mp found w hw)
      (decide_eq_true (Relation.ReflTransGen.refl : Reach g w w)))

noncomputable def labeled (g : Instance Vertex) : Input :=
  (g,g.1.flatten.map fun v => (v,Sum.inr (componentKey g v)))

private theorem label_iff {g : Instance Vertex} {v : Vertex} {c : Color} :
    HasColor (labeled g) v c ↔ v ∈ g.1.flatten ∧ c = Sum.inr (componentKey g v) := by
  simp only [HasColor,labeled,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨w,mem,rfl,rfl⟩
    exact ⟨mem,rfl⟩
  · rintro ⟨mem,rfl⟩
    exact ⟨v,mem,rfl,rfl⟩

theorem of_small_components {g : Instance Vertex} (bounded : Bounded g)
    (small : SmallComponents g) : Shape (labeled g) := by
  refine ⟨bounded,fun v => ?_,fun a b => (label_iff.mp a).2.trans (label_iff.mp b).2.symm,
    fun a b edge => ?_,?_⟩
  · exact ⟨fun h => ⟨_,label_iff.mpr ⟨h,rfl⟩⟩,fun ⟨_,h⟩ => (label_iff.mp h).1⟩
  · exact (label_iff.mp a).2.trans ((congrArg Sum.inr (same_key (.single edge) (label_iff.mp b).1)).trans
      (label_iff.mp b).2.symm)
  · intro c v w x y e e'
    have path (p q : Vertex) (a : HasColor (labeled g) p c) (b : HasColor (labeled g) q c) :
        Reach g p q := by
      have eq := Sum.inr.inj ((label_iff.mp a).2.symm.trans (label_iff.mp b).2)
      have ends : Reach g q (componentKey g p) := eq.symm ▸ key_path g q
      exact (key_path g p).trans (reach_symm ends)
    obtain ⟨C,hv,sz,closed⟩ := small v
    have vw := path v w e.2.1 e.2.2.1
    have hw := reach_closed closed hv vw
    obtain ⟨z,vz,link⟩ := reach_first vw e.1
    have zw : z ≠ w := fun eq => e.2.2.2 (eq ▸ link)
    have hz := closed v hv z link
    have all (a : Vertex) (ha : a ∈ C) : a = v ∨ a = w ∨ a = z := by
      by_contra no
      push Not at no
      have nd : [a,v,w,z].Nodup := by
        simp [no.1,no.2.1,no.2.2,e.1,vz,Ne.symm zw]
      have inc : [a,v,w,z] ⊆ C := by simp [List.subset_def,ha,hv,hw,hz]
      have n := nd.length_le_of_subset inc
      simp at n
      omega
    have second : Adjacent g.2 w z := by
      obtain ⟨t,wt,hit⟩ := reach_first (reach_symm vw) (Ne.symm e.1)
      rcases all t (closed w hw t hit) with rfl | rfl | rfl
      · exact (e.2.2.2 (Or.symm hit)).elim
      · exact (wt rfl).elim
      · exact hit
    have hx := all x (reach_closed closed hv (path v x e.2.1 e'.2.1))
    have hy := all y (reach_closed closed hv (path v y e.2.1 e'.2.2.1))
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (e'.1 rfl).elim
    · exact Or.inl ⟨rfl,rfl⟩
    · exact (e'.2.2.2 link).elim
    · exact Or.inr ⟨rfl,rfl⟩
    · exact (e'.1 rfl).elim
    · exact (e'.2.2.2 second).elim
    · exact (e'.2.2.2 (Or.symm link)).elim
    · exact (e'.2.2.2 (Or.symm second)).elim
    · exact (e'.1 rfl).elim

theorem small_components_of_shape {q : Input} (h : Shape q) : SmallComponents q.1 := by
  classical
  intro v
  by_cases live : v ∈ q.1.1.flatten
  · obtain ⟨c,hc⟩ := (h.labels_exact v).mp live
    let C := q.1.1.flatten.filter (fun w => decide (HasColor q w c))
    have mem {w : Vertex} : w ∈ C ↔ HasColor q w c := by
      exact ⟨fun a => of_decide_eq_true (List.mem_filter.mp a).2,
        fun a => List.mem_filter.mpr ⟨(h.labels_exact w).mpr ⟨c,a⟩,decide_eq_true a⟩⟩
    refine ⟨C,mem.mpr hc,?_,?_⟩
    · by_contra no
      have long : 4 ≤ C.length := by omega
      let f (i : Fin 4) : Vertex := C[i.val]'(i.isLt.trans_le long)
      have inj : Function.Injective f := by
        intro i j same
        apply Fin.ext
        exact (List.Nodup.getElem_inj_iff (h.bounded.partition.filter _) ..).mp same
      exact no_four_in_class h c f inj (fun i => mem.mp (List.getElem_mem (i.isLt.trans_le long)))
    · intro x hx y edge
      have yLive : y ∈ q.1.1.flatten := by
        rcases edge with e | e
        · exact (h.bounded.endpoints _ e).2
        · exact (h.bounded.endpoints _ e).1
      obtain ⟨d,hd⟩ := (h.labels_exact y).mp yLive
      obtain rfl := h.within_class (mem.mp hx) hd edge
      exact mem.mpr hd
  · refine ⟨[v],by simp,by simp,?_⟩
    intro x hx y edge
    obtain rfl := List.mem_singleton.mp hx
    rcases edge with e | e
    · exact (live (h.bounded.endpoints _ e).1).elim
    · exact (live (h.bounded.endpoints _ e).2).elim

theorem shape_iff {g : Instance Vertex} : (∃ labels : Labels, Shape (g,labels)) ↔
    Bounded g ∧ SmallComponents g :=
  ⟨fun ⟨_,h⟩ => ⟨h.bounded,small_components_of_shape h⟩,
    fun ⟨b,s⟩ => ⟨(labeled g).2,of_small_components b s⟩⟩

end CanonicalResidual.Coverage.DirectShape

#print axioms CanonicalResidual.Coverage.DirectShape.shape_iff



