import ResidualNAEQuadraticTwoSumSparseWalk

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Forest

open Sparse (Adjacency SymmetricOn adjacency)

set_option maxHeartbeats 1400000

def neighbours (g : Adjacency) (ps : List Key) (p : Key) : List Key :=
  ps.filter fun q => (q != p) && g p q

theorem mem_neighbours {g : Adjacency} {ps : List Key} {p q : Key} :
    q ∈ neighbours g ps p ↔ q ∈ ps ∧ q ≠ p ∧ g p q = true := by
  simp [neighbours]

def Tip (g : Adjacency) (ps : List Key) (p : Key) : Prop := (neighbours g ps p).length ≤ 1

def Peels (g : Adjacency) : List Key → Prop
  | [] => True
  | p::ps => Tip g ps p ∧ Peels g ps

def Peelable (g : Adjacency) (ps : List Key) : Prop := ∃ qs, qs.Perm ps ∧ Peels g qs

theorem tip_perm {g : Adjacency} {xs ys : List Key} {p : Key} (perm : xs.Perm ys) :
    Tip g xs p ↔ Tip g ys p := by
  unfold Tip neighbours
  rw [(perm.filter fun q => (q != p) && g p q).length_eq]

theorem tip_self (g : Adjacency) (ps : List Key) (p : Key) : Tip g (p::ps) p ↔ Tip g ps p := by
  simp [Tip,neighbours]

theorem tip_sublist {g : Adjacency} {xs ys : List Key} {p : Key} (sub : xs.Sublist ys)
    (tip : Tip g ys p) : Tip g xs p :=
  (sub.filter fun q => (q != p) && g p q).length_le.trans tip

theorem peels_sublist {g : Adjacency} {xs ys : List Key} (sub : xs.Sublist ys) (h : Peels g ys) : Peels g xs := by
  induction sub with
  | slnil => trivial
  | cons p sub ih => exact ih h.2
  | cons_cons p sub ih => exact ⟨tip_sublist sub h.1,ih h.2⟩

theorem peelable_perm {g : Adjacency} {xs ys : List Key} (perm : xs.Perm ys) (h : Peelable g xs) :
    Peelable g ys := by
  obtain ⟨qs,hq,fit⟩ := h
  exact ⟨qs,hq.trans perm,fit⟩

theorem peelable_filter {g : Adjacency} {ps : List Key} (h : Peelable g ps) (keep : Key → Bool) :
    Peelable g (ps.filter keep) := by
  obtain ⟨qs,perm,fit⟩ := h
  exact ⟨qs.filter keep,perm.filter keep,peels_sublist List.filter_sublist fit⟩

theorem peelable_subset {g : Adjacency} {xs ys : List Key} (nd : xs.Nodup) (ysUnique : ys.Nodup)
    (sub : xs ⊆ ys) (h : Peelable g ys) : Peelable g xs := by
  have perm : (ys.filter xs.contains).Perm xs := List.perm_ext_iff_of_nodup (ysUnique.filter _) nd |>.mpr (fun p => by
    constructor
    · intro hm
      exact List.contains_iff_mem.mp (List.mem_filter.mp hm).2
    · intro hm
      exact List.mem_filter.mpr ⟨sub hm,List.contains_iff_mem.mpr hm⟩)
  exact peelable_perm perm (peelable_filter h xs.contains)

theorem peelable_mono {g h : Adjacency} {ps : List Key} (ok : Peelable g ps)
    (sub : ∀ p ∈ ps, ∀ q ∈ ps, q ≠ p → h p q = true → g p q = true) : Peelable h ps := by
  obtain ⟨qs,perm,fit⟩ := ok
  refine ⟨qs,perm,?_⟩
  have inc : qs ⊆ ps := perm.subset
  clear perm
  induction qs with
  | nil => trivial
  | cons p qs ih =>
    have src : p ∈ ps := inc List.mem_cons_self
    have tail : qs ⊆ ps := fun _ hm => inc (List.mem_cons_of_mem _ hm)
    refine ⟨?_,ih fit.2 tail⟩
    have eq : neighbours h qs p = (neighbours g qs p).filter (h p) := by
      unfold neighbours
      rw [List.filter_filter]
      apply List.filter_congr
      intro q hq
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true,bne_iff_ne]
      exact ⟨fun ⟨ne,edge⟩ => ⟨edge,ne,sub p src q (tail hq) ne edge⟩,
        fun ⟨edge,ne,_⟩ => ⟨ne,edge⟩⟩
    change (neighbours h qs p).length ≤ 1
    rw [eq]
    exact (List.length_filter_le ..).trans fit.1

theorem has_tip {g : Adjacency} {ps : List Key} (fit : Peelable g ps) (live : ps ≠ []) :
    ∃ p ∈ ps, Tip g ps p := by
  obtain ⟨qs,perm,fit⟩ := fit
  cases qs with
  | nil => exact (live (List.nil_perm.mp perm)).elim
  | cons p qs => exact ⟨p,perm.subset List.mem_cons_self,(tip_perm perm).mp ((tip_self g qs p).mpr fit.1)⟩

private theorem two_members {xs : List Key} {p q : Key} (hp : p ∈ xs) (hq : q ∈ xs) (ne : p ≠ q) :
    2 ≤ xs.length := by
  cases xs with
  | nil => cases hp
  | cons z zs =>
    cases zs with
    | nil => exact (ne ((List.mem_singleton.mp hp).trans (List.mem_singleton.mp hq).symm)).elim
    | cons w ws => simp

private theorem only_one_tip {g : Adjacency} {ps : List Key} {p x y : Key}
    (bound : Tip g ps p) (hx : x ∈ neighbours g ps p) (hy : y ∈ neighbours g ps p) : x = y := by
  by_contra apart
  have bad := two_members hx hy apart
  exact (by unfold Tip at bound; omega : False)

theorem two_tips {g : Adjacency} {ps : List Key} (sym : SymmetricOn g ps) (nd : ps.Nodup)
    (fit : Peels g ps) (large : 2 ≤ ps.length) :
    ∃ a ∈ ps, ∃ b ∈ ps, a ≠ b ∧ Tip g ps a ∧ Tip g ps b := by
  induction ps with
  | nil => simp at large
  | cons p ps ih =>
    have absent := (List.nodup_cons.mp nd).1
    have tailSym : SymmetricOn g ps := fun p hp q hq => sym p (List.mem_cons_of_mem _ hp) q (List.mem_cons_of_mem _ hq)
    have pTip := (tip_self g ps p).mpr fit.1
    cases ps with
    | nil => simp at large
    | cons q qs =>
      by_cases rest : 2 ≤ (q::qs).length
      · obtain ⟨x,hx,y,hy,ne,tx,ty⟩ := ih tailSym (List.nodup_cons.mp nd).2 fit.2 rest
        have away (v : Key) (h : v ∈ q::qs) : p ≠ v := fun eq => absent (eq ▸ h)
        have safe {v : Key} (h : v ∈ q::qs) (tv : Tip g (q::qs) v) (edge : g p v = false) :
            Tip g (p::q::qs) v := by
          have back := (sym p List.mem_cons_self v (List.mem_cons_of_mem _ h)).symm.trans edge
          simpa [Tip,neighbours,back] using tv
        by_cases linked : g p x = true
        · have clear : g p y = false := by
            apply Bool.eq_false_iff.mpr
            intro hyEdge
            exact ne (only_one_tip fit.1 (mem_neighbours.mpr ⟨hx,(away _ hx).symm,linked⟩)
              (mem_neighbours.mpr ⟨hy,(away _ hy).symm,hyEdge⟩))
          exact ⟨p,List.mem_cons_self,y,List.mem_cons_of_mem _ hy,away _ hy,pTip,safe hy ty clear⟩
        · exact ⟨p,List.mem_cons_self,x,List.mem_cons_of_mem _ hx,away _ hx,pTip,safe hx tx (Bool.eq_false_iff.mpr linked)⟩
      · have empty : qs = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at rest; omega)
        subst qs
        refine ⟨p,List.mem_cons_self,q,by simp,fun eq => absent (eq ▸ List.mem_cons_self),pTip,?_⟩
        have sub : (neighbours g [p,q] q).Sublist [p] := by
          simp only [neighbours,List.filter_cons,List.filter_nil,bne_self_eq_false,Bool.false_and]
          split <;> simp
        exact sub.length_le

theorem peelable_two_tips {g : Adjacency} {ps : List Key} (sym : SymmetricOn g ps) (nd : ps.Nodup)
    (fit : Peelable g ps) (large : 2 ≤ ps.length) :
    ∃ a ∈ ps, ∃ b ∈ ps, a ≠ b ∧ Tip g ps a ∧ Tip g ps b := by
  obtain ⟨qs,perm,fit⟩ := fit
  have sym' : SymmetricOn g qs := fun p hp q hq => sym p (perm.subset hp) q (perm.subset hq)
  obtain ⟨a,ha,b,hb,ne,ta,tb⟩ := two_tips sym' (perm.nodup_iff.mpr nd) fit (perm.length_eq ▸ large)
  exact ⟨a,perm.subset ha,b,perm.subset hb,ne,(tip_perm perm).mp ta,(tip_perm perm).mp tb⟩

theorem no_shared_pair {g : Adjacency} {ps : List Key} (sym : SymmetricOn g ps) (nd : ps.Nodup)
    (fit : Peelable g ps) {p q x y : Key} (hp : p ∈ ps) (hq : q ∈ ps) (hx : x ∈ ps) (hy : y ∈ ps)
    (pq : p ≠ q) (px : p ≠ x) (py : p ≠ y) (qx : q ≠ x) (qy : q ≠ y)
    (pxEdge : g p x = true) (pyEdge : g p y = true) (qxEdge : g q x = true) (qyEdge : g q y = true) : x = y := by
  by_contra xy
  let four : List Key := [p,q,x,y]
  have unique : four.Nodup := by simp [four,pq,px,py,qx,qy,xy]
  have group : four ⊆ ps := by
    intro z hz
    simp only [four,List.mem_cons,List.mem_nil_iff,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  obtain ⟨z,hz,tip⟩ := has_tip (peelable_subset unique nd group fit) (by simp [four])
  have crowded {r a b : Key} (ha : a ∈ four) (hb : b ∈ four) (na : a ≠ r) (nb : b ≠ r)
      (ea : g r a = true) (eb : g r b = true) (ne : a ≠ b) : ¬ Tip g four r :=
    fun h => ne (only_one_tip h (mem_neighbours.mpr ⟨ha,na,ea⟩) (mem_neighbours.mpr ⟨hb,nb,eb⟩))
  have fp : p ∈ four := by simp [four]
  have fq : q ∈ four := by simp [four]
  have fx : x ∈ four := by simp [four]
  have fy : y ∈ four := by simp [four]
  simp only [four,List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact crowded fx fy px.symm py.symm pxEdge pyEdge xy tip
  · exact crowded fx fy qx.symm qy.symm qxEdge qyEdge xy tip
  · exact crowded fp fq px qx ((sym p hp z hx).symm.trans pxEdge) ((sym q hq z hx).symm.trans qxEdge) pq tip
  · exact crowded fp fq py qy ((sym p hp z hy).symm.trans pyEdge) ((sym q hq z hy).symm.trans qyEdge) pq tip

#print axioms peelable_subset
#print axioms peelable_mono
#print axioms peelable_two_tips
#print axioms no_shared_pair

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Forest
