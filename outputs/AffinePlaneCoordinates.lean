import AffineBatchProjection
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Simultaneous coordinate choices for a finite family of binary planes. -/
namespace AffinePlaneCoordinates

open AffinePivotDefect Module
open scoped BigOperators

variable {V : Type} [AddCommGroup V] [Module F₂ V] [DecidableEq V]

def triangle (x y : V) : Finset V := {x,y,x+y}

def IsPlane (P : Finset V) : Prop :=
  ∃ x y, x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ P = triangle x y

def span (s : Finset V) : Submodule F₂ V := Submodule.span F₂ (↑s : Set V)

def Independent (s : Finset V) : Prop := LinearIndependent F₂ (fun v : (↑s : Set V) => (v : V))

omit [DecidableEq V] in
theorem span_mono {s t : Finset V} (h : s ⊆ t) : span s ≤ span t :=
  Submodule.span_mono (fun _ hx => h hx)

omit [DecidableEq V] in
theorem mem_span {s : Finset V} {v : V} (h : v ∈ s) : v ∈ span s := Submodule.subset_span h

omit [DecidableEq V] in
theorem independent_mono {s t : Finset V} (h : s ⊆ t) (indep : Independent t) : Independent s := by
  let inclusion : (↑s : Set V) → (↑t : Set V) := fun v => ⟨v.val,h v.property⟩
  have inj : Function.Injective inclusion := fun _ _ eq =>
    Subtype.ext (congrArg (fun x : (↑t : Set V) => x.val) eq)
  exact indep.comp inclusion inj

omit [DecidableEq V] in
theorem independent_iff_rank (s : Finset V) : Independent s ↔ s.card = finrank F₂ (span s) := by
  have range : Set.range (fun v : (↑s : Set V) => (v : V)) = (↑s : Set V) := by
    ext v
    simp
  have count : Fintype.card (↑s : Set V) = s.card := Fintype.card_coe s
  unfold Independent
  rw [linearIndependent_iff_card_eq_finrank_span,range,count]
  rfl

omit [DecidableEq V] in
private theorem sum_nonzero {x y : V} (ne : x ≠ y) : x+y ≠ 0 := by
  intro sum
  exact ne (add_left_cancel (sum.trans (AffineBatchProjection.add_self_zero x).symm)).symm

omit [Module F₂ V] in
private theorem triangle_card {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) (ne : x ≠ y) :
    (triangle x y).card = 3 := by
  have nx : x ≠ x+y := fun eq => hy (add_left_cancel ((add_zero x).trans eq)).symm
  have ny : y ≠ x+y := fun eq => hx (add_right_cancel ((zero_add y).trans eq)).symm
  simp [triangle,Finset.card_insert_of_notMem,ne,nx,ny]

omit [Module F₂ V] in
theorem plane_card {P : Finset V} (h : IsPlane P) : P.card = 3 := by
  obtain ⟨x,y,hx,hy,ne,rfl⟩ := h
  exact triangle_card hx hy ne

theorem plane_nonzero {P : Finset V} (h : IsPlane P) {v : V} (hv : v ∈ P) : v ≠ 0 := by
  obtain ⟨x,y,hx,hy,ne,rfl⟩ := h
  simp only [triangle,Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · exact hx
  · exact hy
  · exact sum_nonzero ne

theorem span_triangle (x y : V) : span (triangle x y) = span {x,y} := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro v hv
    change v ∈ triangle x y at hv
    have left : x ∈ span ({x,y} : Finset V) := mem_span (by simp)
    have right : y ∈ span ({x,y} : Finset V) := mem_span (by simp)
    simp only [triangle,Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact left
    · exact right
    · exact (span ({x,y} : Finset V)).add_mem left right
  · exact span_mono (by intro v h; simpa only [triangle,Finset.mem_insert,Finset.mem_singleton] using
      (Finset.mem_insert.mp h).elim Or.inl (fun hv => Or.inr (Or.inl (Finset.mem_singleton.mp hv))))

theorem plane_mem_span {P : Finset V} (hP : IsPlane P) {v : V} (hv : v ∈ span P) (nonzero : v ≠ 0) :
    v ∈ P := by
  obtain ⟨x,y,_,_,_,rfl⟩ := hP
  rw [span_triangle] at hv
  have asPair : v ∈ Submodule.span F₂ ({x,y} : Set V) := by simpa [span] using hv
  obtain ⟨a,b,equal⟩ := Submodule.mem_span_pair.mp asPair
  rcases AffinePivotDefect.bit_cases a with (rfl | rfl) <;>
    rcases AffinePivotDefect.bit_cases b with (rfl | rfl) <;>
    simp_all [triangle]

theorem pair_spans_plane {P T : Finset V} (hP : IsPlane P) (sub : T ⊆ P) (two : T.card = 2) :
    span T = span P := by
  obtain ⟨x,y,ne,rfl⟩ := Finset.card_eq_two.mp two
  have hx : x ∈ P := sub (by simp)
  have hy : y ∈ P := sub (by simp)
  have all : triangle x y ⊆ P := by
    intro v hv
    simp only [triangle,Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact plane_mem_span hP ((span P).add_mem (mem_span hx) (mem_span hy)) (sum_nonzero ne)
  have equal : triangle x y = P := Finset.eq_of_subset_of_card_le all
    ((plane_card hP).trans (triangle_card (plane_nonzero hP hx) (plane_nonzero hP hy) ne).symm).le
  rw [← equal,span_triangle]

theorem plane_eq_of_span_eq {P Q : Finset V} (hP : IsPlane P) (hQ : IsPlane Q) (equal : span P = span Q) :
    P = Q := by
  apply Finset.Subset.antisymm
  · intro v hv
    exact plane_mem_span hQ (equal ▸ mem_span hv) (plane_nonzero hP hv)
  · intro v hv
    exact plane_mem_span hP (equal.symm ▸ mem_span hv) (plane_nonzero hQ hv)

def shared (planes : Finset (Finset V)) : Finset V :=
  planes.biUnion fun P => (planes.erase P).biUnion fun Q => P ∩ Q

omit [AddCommGroup V] [Module F₂ V] in
theorem mem_shared {planes : Finset (Finset V)} {v : V} :
    v ∈ shared planes ↔ ∃ P ∈ planes, ∃ Q ∈ planes, P ≠ Q ∧ v ∈ P ∧ v ∈ Q := by
  simp only [shared,Finset.mem_biUnion,Finset.mem_erase,Finset.mem_inter]
  constructor
  · rintro ⟨P,hP,Q,⟨diff,hQ⟩,inP,inQ⟩
    exact ⟨P,hP,Q,hQ,diff.symm,inP,inQ⟩
  · rintro ⟨P,hP,Q,hQ,diff,inP,inQ⟩
    exact ⟨P,hP,Q,⟨diff.symm,hQ⟩,inP,inQ⟩

omit [AddCommGroup V] [Module F₂ V] in
theorem overlap_jobs_bound (planes : Finset (Finset V)) :
    (∑ P ∈ planes, (planes.erase P).card) ≤ planes.card * planes.card :=
  Finset.sum_le_card_nsmul _ _ _ fun P _ => Finset.card_le_card (Finset.erase_subset P planes)

omit [Module F₂ V] in
theorem axis_pool_bound {planes : Finset (Finset V)} (wellFormed : ∀ P ∈ planes, IsPlane P) :
    (planes.biUnion id).card ≤ 3 * planes.card := by
  rw [Nat.mul_comm]
  exact Finset.card_biUnion_le_card_mul _ _ _ fun P hP => (plane_card (wellFormed P hP)).le

section FiniteDimensional

variable [FiniteDimensional F₂ V]

private theorem span_inter_of_independent {s t A : Finset V} (hs : s ⊆ A) (ht : t ⊆ A)
    (indep : Independent A) : span (s ∩ t) = span s ⊓ span t := by
  have joined : span (s ∪ t) = span s ⊔ span t := by
    simp [span,Submodule.span_union]
  have rankS := (independent_iff_rank s).mp (independent_mono hs indep)
  have rankT := (independent_iff_rank t).mp (independent_mono ht indep)
  have rankBoth := (independent_iff_rank (s ∩ t)).mp
    (independent_mono (Finset.inter_subset_left.trans hs) indep)
  have rankUnion := (independent_iff_rank (s ∪ t)).mp (independent_mono (Finset.union_subset hs ht) indep)
  have balance := Submodule.finrank_sup_add_finrank_inf_eq (span s) (span t)
  have count := Finset.card_union_add_card_inter s t
  rw [← joined,← rankUnion,← rankS,← rankT] at balance
  apply Submodule.eq_of_le_of_finrank_le
    (le_inf (span_mono Finset.inter_subset_left) (span_mono Finset.inter_subset_right))
  omega

omit [FiniteDimensional F₂ V] in
private theorem small_span_mem {s : Finset V} (small : s.card ≤ 1) {v : V}
    (hv : v ∈ span s) (nonzero : v ≠ 0) : v ∈ s := by
  by_cases empty : s = ∅
  · subst s
    have zero : v = 0 := by simpa [span] using hv
    exact (nonzero zero).elim
  · have one : s.card = 1 := by
      have pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
      omega
    obtain ⟨w,rfl⟩ := Finset.card_eq_one.mp one
    obtain ⟨c,equal⟩ := Submodule.mem_span_singleton.mp (by simpa [span] using hv)
    rcases AffinePivotDefect.bit_cases c with rfl | rfl
    · simp_all
    · simpa using equal.symm

def Realizable (planes : Finset (Finset V)) : Prop :=
  ∃ axes : Finset V, Independent axes ∧ ∀ P ∈ planes, ∃ pair ⊆ P, pair ⊆ axes ∧ pair.card = 2

theorem shared_forced {planes : Finset (Finset V)} (wellFormed : ∀ P ∈ planes, IsPlane P)
    {pick : Finset V → Finset V} {axes : Finset V} (indep : Independent axes)
    (good : ∀ P ∈ planes, pick P ⊆ P ∧ pick P ⊆ axes ∧ (pick P).card = 2) :
    ∀ P ∈ planes, P ∩ shared planes ⊆ pick P := by
  intro P hP v hv
  obtain ⟨inP,inShared⟩ := Finset.mem_inter.mp hv
  obtain ⟨R,hR,S,hS,distinct,inR,inS⟩ := mem_shared.mp inShared
  obtain ⟨Q,hQ,ne,inQ⟩ : ∃ Q ∈ planes, P ≠ Q ∧ v ∈ Q := by
    by_cases same : P = R
    · exact ⟨S,hS,same.trans_ne distinct,inS⟩
    · exact ⟨R,hR,same,inR⟩
  obtain ⟨pSub,pAxes,pTwo⟩ := good P hP
  obtain ⟨qSub,qAxes,qTwo⟩ := good Q hQ
  have ps := pair_spans_plane (wellFormed P hP) pSub pTwo
  have qs := pair_spans_plane (wellFormed Q hQ) qSub qTwo
  have both : v ∈ span (pick P ∩ pick Q) := by
    rw [span_inter_of_independent pAxes qAxes indep,ps,qs]
    exact ⟨mem_span inP,mem_span inQ⟩
  have small : (pick P ∩ pick Q).card ≤ 1 := by
    by_contra bad
    have lp := Finset.card_le_card (Finset.inter_subset_left : pick P ∩ pick Q ⊆ pick P)
    have lq := Finset.card_le_card (Finset.inter_subset_right : pick P ∩ pick Q ⊆ pick Q)
    have pe := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega :
      (pick P).card ≤ (pick P ∩ pick Q).card)
    have qe := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega :
      (pick Q).card ≤ (pick P ∩ pick Q).card)
    exact ne (plane_eq_of_span_eq (wellFormed P hP) (wellFormed Q hQ)
      (ps.symm.trans ((congrArg span (pe.symm.trans qe)).trans qs)))
  exact (Finset.mem_inter.mp (small_span_mem small both (plane_nonzero (wellFormed P hP) inP))).1

def Good (planes : Finset (Finset V)) (pick : Finset V → Finset V) : Prop :=
  ∀ P ∈ planes, pick P ⊆ P ∧ (pick P).card = 2 ∧ P ∩ shared planes ⊆ pick P

omit [FiniteDimensional F₂ V] [AddCommGroup V] [Module F₂ V] in
theorem shared_subset_axes {planes : Finset (Finset V)} {pick : Finset V → Finset V} (good : Good planes pick) :
    shared planes ⊆ planes.biUnion pick := by
  intro v hv
  obtain ⟨P,hP,_,_,_,inP,_⟩ := mem_shared.mp hv
  exact Finset.mem_biUnion.mpr ⟨P,hP,(good P hP).2.2 (Finset.mem_inter.mpr ⟨inP,hv⟩)⟩

omit [FiniteDimensional F₂ V] [AddCommGroup V] [Module F₂ V] in
theorem axes_card {planes : Finset (Finset V)} {pick : Finset V → Finset V} (good : Good planes pick) :
    (planes.biUnion pick).card = (shared planes).card + ∑ P ∈ planes, (2 - (P ∩ shared planes).card) := by
  let sharedAxes := shared planes
  let privateAxes (P : Finset V) := pick P \ sharedAxes
  have split : planes.biUnion privateAxes = (planes.biUnion pick) \ sharedAxes := by
    ext v
    simp only [Finset.mem_biUnion,Finset.mem_sdiff,privateAxes]
    constructor
    · rintro ⟨P,hP,inP,notShared⟩
      exact ⟨⟨P,hP,inP⟩,notShared⟩
    · rintro ⟨⟨P,hP,inP⟩,notShared⟩
      exact ⟨P,hP,inP,notShared⟩
  have apart : (↑planes : Set (Finset V)).PairwiseDisjoint privateAxes := by
    intro P hP Q hQ ne
    refine Finset.disjoint_left.mpr fun v hvP hvQ => ?_
    obtain ⟨inP,notShared⟩ := Finset.mem_sdiff.mp hvP
    obtain ⟨inQ,_⟩ := Finset.mem_sdiff.mp hvQ
    exact notShared (mem_shared.mpr ⟨P,hP,Q,hQ,ne,(good P hP).1 inP,(good Q hQ).1 inQ⟩)
  have size (P : Finset V) (hP : P ∈ planes) :
      (privateAxes P).card = 2 - (P ∩ shared planes).card := by
    obtain ⟨sub,two,forced⟩ := good P hP
    have common : sharedAxes ∩ pick P = P ∩ sharedAxes := by
      ext v
      simp only [Finset.mem_inter]
      exact ⟨fun ⟨hS,hp⟩ => ⟨sub hp,hS⟩,fun ⟨hP',hS⟩ => ⟨hS,forced (Finset.mem_inter.mpr ⟨hP',hS⟩)⟩⟩
    change (pick P \ sharedAxes).card = _
    rw [Finset.card_sdiff,common,two]
  have total := Finset.sum_congr rfl size
  have count := Finset.card_sdiff_add_card_eq_card (shared_subset_axes good)
  rw [← split,Finset.card_biUnion apart,total] at count
  omega

omit [FiniteDimensional F₂ V] in
theorem axes_span {planes : Finset (Finset V)} (wellFormed : ∀ P ∈ planes, IsPlane P)
    {pick : Finset V → Finset V} (good : Good planes pick) :
    span (planes.biUnion pick) = span (planes.biUnion id) := by
  apply le_antisymm
  · apply span_mono
    intro v hv
    obtain ⟨P,hP,inP⟩ := Finset.mem_biUnion.mp hv
    exact Finset.mem_biUnion.mpr ⟨P,hP,(good P hP).1 inP⟩
  · apply Submodule.span_le.mpr
    intro v hv
    obtain ⟨P,hP,inP⟩ := Finset.mem_biUnion.mp (show v ∈ planes.biUnion id from hv)
    have includes : pick P ⊆ planes.biUnion pick :=
      fun _ h => Finset.mem_biUnion.mpr ⟨P,hP,h⟩
    have eq := pair_spans_plane (wellFormed P hP) (good P hP).1 (good P hP).2.1
    exact span_mono includes (eq.symm ▸ mem_span inP)

theorem realizable_iff_picks {planes : Finset (Finset V)} (wellFormed : ∀ P ∈ planes, IsPlane P)
    {pick : Finset V → Finset V} (good : Good planes pick) :
    Realizable planes ↔ Independent (planes.biUnion pick) := by
  classical
  constructor
  · rintro ⟨axes,indep,each⟩
    have choosePair (P : Finset V) : ∃ pair, P ∈ planes → pair ⊆ P ∧ pair ⊆ axes ∧ pair.card = 2 := by
      by_cases present : P ∈ planes
      · obtain ⟨pair,hp,ha,two⟩ := each P present
        exact ⟨pair,fun _ => ⟨hp,ha,two⟩⟩
      · exact ⟨∅,fun h => (present h).elim⟩
    choose other spec using choosePair
    have overlap := shared_forced wellFormed indep spec
    have otherGood : Good planes other := fun P hP => ⟨(spec P hP).1,(spec P hP).2.2,overlap P hP⟩
    have sub : planes.biUnion other ⊆ axes := by
      intro v hv
      obtain ⟨P,hP,hv⟩ := Finset.mem_biUnion.mp hv
      exact (spec P hP).2.1 hv
    have rank := (independent_iff_rank _).mp (independent_mono sub indep)
    apply (independent_iff_rank _).mpr
    rw [axes_card good,axes_span wellFormed good,← axes_span wellFormed otherGood,← rank,axes_card otherGood]
  · intro indep
    refine ⟨planes.biUnion pick,indep,fun P hP => ⟨pick P,(good P hP).1,?_,(good P hP).2.1⟩⟩
    exact fun _ hv => Finset.mem_biUnion.mpr ⟨P,hP,hv⟩

omit [FiniteDimensional F₂ V] [Module F₂ V] in
theorem exists_good {planes : Finset (Finset V)} (wellFormed : ∀ P ∈ planes, IsPlane P)
    (fits : ∀ P ∈ planes, (P ∩ shared planes).card ≤ 2) :
    ∃ pick, Good planes pick := by
  classical
  have chooseLocal (P : Finset V) : ∃ chosen : Finset V, P ∈ planes →
      chosen ⊆ P ∧ chosen.card = 2 ∧ P ∩ shared planes ⊆ chosen := by
    by_cases listed : P ∈ planes
    · let fixed := P ∩ shared planes
      have sub : fixed ⊆ P := Finset.inter_subset_left
      have room : 2 - fixed.card ≤ (P \ fixed).card := by
        rw [Finset.card_sdiff_of_subset sub,plane_card (wellFormed P listed)]
        omega
      obtain ⟨other,otherSub,otherSize⟩ := Finset.exists_subset_card_eq room
      refine ⟨fixed ∪ other,fun _ => ⟨Finset.union_subset sub (otherSub.trans Finset.sdiff_subset),?_,
        Finset.subset_union_left⟩⟩
      have disjoint : Disjoint fixed other := by
        exact Finset.disjoint_left.mpr fun v inFixed inOther =>
          (Finset.mem_sdiff.mp (otherSub inOther)).2 inFixed
      rw [Finset.card_union_of_disjoint disjoint,otherSize]
      have bound := fits P listed
      change fixed.card ≤ 2 at bound
      omega
    · exact ⟨∅,fun h => (listed h).elim⟩
  choose pick valid using chooseLocal
  exact ⟨pick,valid⟩

theorem realizable_iff_rank {planes : Finset (Finset V)} (wellFormed : ∀ P ∈ planes, IsPlane P) :
    Realizable planes ↔ (∀ P ∈ planes, (P ∩ shared planes).card ≤ 2) ∧
      (shared planes).card + (∑ P ∈ planes, (2 - (P ∩ shared planes).card)) =
        finrank F₂ (span (planes.biUnion id)) := by
  classical
  constructor
  · rintro ⟨axes,indep,each⟩
    have canPick (P : Finset V) : ∃ chosen : Finset V, P ∈ planes →
        chosen ⊆ P ∧ chosen ⊆ axes ∧ chosen.card = 2 := by
      by_cases listed : P ∈ planes
      · obtain ⟨chosen,hs,ha,size⟩ := each P listed
        exact ⟨chosen,fun _ => ⟨hs,ha,size⟩⟩
      · exact ⟨∅,fun h => (listed h).elim⟩
    choose pick hp using canPick
    have required := shared_forced wellFormed indep hp
    have fits (P : Finset V) (hP : P ∈ planes) : (P ∩ shared planes).card ≤ 2 :=
      (Finset.card_le_card (required P hP)).trans_eq (hp P hP).2.2
    have good : Good planes pick := fun P hP => ⟨(hp P hP).1,(hp P hP).2.2,required P hP⟩
    have actual := (realizable_iff_picks wellFormed good).mp ⟨axes,indep,each⟩
    refine ⟨fits,?_⟩
    rw [← axes_card good,← axes_span wellFormed good]
    exact (independent_iff_rank _).mp actual
  · rintro ⟨fits,rank⟩
    obtain ⟨pick,good⟩ := exists_good wellFormed fits
    apply (realizable_iff_picks wellFormed good).mpr
    apply (independent_iff_rank _).mpr
    rw [axes_card good,axes_span wellFormed good,rank]

theorem realizable_shared_independent {planes : Finset (Finset V)} (wellFormed : ∀ P ∈ planes, IsPlane P)
    (yes : Realizable planes) : Independent (shared planes) := by
  have fits := ((realizable_iff_rank wellFormed).mp yes).1
  obtain ⟨pick,good⟩ := exists_good wellFormed fits
  exact independent_mono (shared_subset_axes good) ((realizable_iff_picks wellFormed good).mp yes)

end FiniteDimensional

section Ordered

variable [LinearOrder V]

def choosePair (planes : Finset (Finset V)) (P : Finset V) : Finset V :=
  let fixed := P ∩ shared planes
  fixed ∪ (((P \ fixed).sort (· ≤ ·)).take (2 - fixed.card)).toFinset

omit [Module F₂ V] in
theorem choosePair_good {planes : Finset (Finset V)} (wellFormed : ∀ P ∈ planes, IsPlane P)
    (fits : ∀ P ∈ planes, (P ∩ shared planes).card ≤ 2) :
    Good planes (choosePair planes) := by
  intro P hP
  let fixed := P ∩ shared planes
  let available := (P \ fixed).sort (· ≤ ·)
  let other := (available.take (2 - fixed.card)).toFinset
  have fixedIn : fixed ⊆ P := Finset.inter_subset_left
  have otherIn : other ⊆ P \ fixed := by
    intro v hv
    exact (Finset.mem_sort _).mp (List.mem_of_mem_take (List.mem_toFinset.mp hv))
  have disjoint : Disjoint fixed other := Finset.disjoint_left.mpr fun _ a b =>
    (Finset.mem_sdiff.mp (otherIn b)).2 a
  have otherSize : other.card = 2 - fixed.card := by
    have room : 2 - fixed.card ≤ available.length := by
      dsimp only [available]
      rw [Finset.length_sort,Finset.card_sdiff_of_subset fixedIn,plane_card (wellFormed P hP)]
      omega
    dsimp only [other]
    rw [List.toFinset_card_of_nodup ((Finset.sort_nodup ..).take),List.length_take,min_eq_left room]
  refine ⟨Finset.union_subset fixedIn (otherIn.trans Finset.sdiff_subset),?_,Finset.subset_union_left⟩
  change (fixed ∪ other).card = 2
  rw [Finset.card_union_of_disjoint disjoint,otherSize]
  have limit := fits P hP
  change fixed.card ≤ 2 at limit
  omega

theorem ordered_choices_exact [FiniteDimensional F₂ V] {planes : Finset (Finset V)}
    (wellFormed : ∀ P ∈ planes, IsPlane P) (fits : ∀ P ∈ planes, (P ∩ shared planes).card ≤ 2) :
    Realizable planes ↔ Independent (planes.biUnion (choosePair planes)) :=
  realizable_iff_picks wellFormed (choosePair_good wellFormed fits)

end Ordered

end AffinePlaneCoordinates
