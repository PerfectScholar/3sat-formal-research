import ResidualProbeSharedSeedPairTwoBoundarySaturationNative
import ResidualProbeSharedSeedPairFixedPointCoverage

/-! Independent copies multiply cover costs and preserve strict neighbor surplus. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SaturationClones

open Cslib.Logic.PL Cslib.Complexity
open DoubleCover.Tie (Tight)
open DoubleCover.Tie.FixedPoint (Port tag tag_eq embed Adjoins cells mem_cells card_cells slice mem_slice)

def copies (e : Nat × Nat) : Edges :=
  (List.finRange 7).flatMap fun i => (List.finRange 7).map fun j => (tag e.1 i,tag e.2 j)

def blow (g : Edges) : Edges := g.flatMap copies

theorem blow_edge {g : Edges} {e : Nat × Nat} (he : e ∈ g) (i j : Port) :
    (tag e.1 i,tag e.2 j) ∈ blow g :=
  List.mem_flatMap.mpr ⟨e,he,List.mem_flatMap.mpr
    ⟨i,by simp,List.mem_map.mpr ⟨j,by simp,rfl⟩⟩⟩

theorem blow_edges {g : Edges} {e : Nat × Nat} (h : e ∈ blow g) :
    ∃ f ∈ g,∃ i j : Port,(tag f.1 i,tag f.2 j) = e := by
  obtain ⟨f,hf,inside⟩ := List.mem_flatMap.mp h
  obtain ⟨i,_,row⟩ := List.mem_flatMap.mp inside
  obtain ⟨j,_,eq⟩ := List.mem_map.mp row
  exact ⟨f,hf,i,j,eq⟩

theorem vertices_blow {g : Edges} {x : Nat} :
    x ∈ vertices (blow g) ↔ ∃ v ∈ vertices g,∃ i : Port,x = tag v i := by
  constructor
  · intro h
    obtain ⟨e,he,side⟩ := vertices_iff.mp h
    obtain ⟨f,hf,i,j,rfl⟩ := blow_edges he
    rcases side with rfl | rfl
    · exact ⟨f.1,vertices_iff.mpr ⟨f,hf,.inl rfl⟩,i,rfl⟩
    · exact ⟨f.2,vertices_iff.mpr ⟨f,hf,.inr rfl⟩,j,rfl⟩
  · rintro ⟨v,hv,i,rfl⟩
    obtain ⟨f,hf,side⟩ := vertices_iff.mp hv
    rcases side with rfl | rfl
    · exact vertices_iff.mpr ⟨_,blow_edge hf i 0,.inl rfl⟩
    · exact vertices_iff.mpr ⟨_,blow_edge hf 0 i,.inr rfl⟩

theorem tagged_edge {g : Edges} {u v : Nat} {i j : Port} :
    (tag u i,tag v j) ∈ blow g ↔ (u,v) ∈ g := by
  constructor
  · intro he
    obtain ⟨⟨a,b⟩,hf,k,l,eq⟩ := blow_edges he
    have x : a = u := (tag_eq (congrArg Prod.fst eq)).1
    have y : b = v := (tag_eq (congrArg Prod.snd eq)).1
    exact x ▸ y ▸ hf
  · intro h
    exact blow_edge h i j

theorem tagged_adj {g : Edges} {u v : Nat} {i j : Port} :
    Adjoins (blow g) (tag u i) (tag v j) ↔ Adjoins g u v := by
  simp only [Adjoins,tagged_edge]

theorem blow_loopless {g : Edges} (noLoops : DoubleCover.Tie.FixedPoint.Loopless g) :
    DoubleCover.Tie.FixedPoint.Loopless (blow g) := by
  intro x h
  obtain ⟨v,_,i,rfl⟩ := vertices_blow.mp (vertices_iff.mpr ⟨(x,x),h,.inl rfl⟩)
  exact noLoops v (tagged_edge.mp h)

def full (g : Edges) (s : Finset Nat) : Finset Nat :=
  (vertices g).toFinset.filter fun v => slice s v = Finset.univ

def support (g : Edges) (s : Finset Nat) : Finset Nat :=
  (vertices g).toFinset.filter fun v => (slice s v).Nonempty

theorem full_mem {g : Edges} {s : Finset Nat} {v : Nat} :
    v ∈ full g s ↔ v ∈ vertices g ∧ ∀ i : Port,tag v i ∈ s := by
  simp only [full,Finset.mem_filter,List.mem_toFinset]
  constructor
  · rintro ⟨active,all⟩
    exact ⟨active,fun i => mem_slice.mp (all.symm ▸ Finset.mem_univ i)⟩
  · rintro ⟨active,all⟩
    exact ⟨active,Finset.eq_univ_of_forall (fun i => mem_slice.mpr (all i))⟩

theorem support_mem {g : Edges} {s : Finset Nat} {v : Nat} :
    v ∈ support g s ↔ v ∈ vertices g ∧ ∃ i : Port,tag v i ∈ s := by
  simp [support,Finset.Nonempty,mem_slice]

def allCopies (vs : Finset Nat) : Finset Nat := cells vs (fun _ => Finset.univ)

theorem block_mem {vs : Finset Nat} {v : Nat} (hv : v ∈ vs) (i : Port) :
    tag v i ∈ allCopies vs :=
  mem_cells.mpr ⟨v,hv,i,Finset.mem_univ i,rfl⟩

theorem block_count (vs : Finset Nat) : (allCopies vs).card = 7*vs.card := by
  rw [allCopies,card_cells]
  simp [Nat.mul_comm]

theorem full_bound (g : Edges) (s : Finset Nat) : 7*(full g s).card ≤ s.card := by
  have sub : allCopies (full g s) ⊆ s := by
    intro x hx
    obtain ⟨v,hv,i,_,rfl⟩ := mem_cells.mp hx
    exact (full_mem.mp hv).2 i
  rw [← block_count]
  exact Finset.card_le_card sub

theorem support_bound {g : Edges} {s : Finset Nat} (legal : s ⊆ (vertices (blow g)).toFinset) :
    s.card ≤ 7*(support g s).card := by
  have sub : s ⊆ allCopies (support g s) := by
    intro x hx
    obtain ⟨v,hv,i,rfl⟩ := vertices_blow.mp (List.mem_toFinset.mp (legal hx))
    exact block_mem (support_mem.mpr ⟨hv,i,hx⟩) i
  rw [← block_count]
  exact Finset.card_le_card sub

theorem project_cover {g : Edges} {s : Finset Nat} (hit : edgeCover (blow g) s) : edgeCover g (full g s) := by
  intro e he
  by_cases first : e.1 ∈ full g s
  · exact .inl first
  · have a : e.1 ∈ vertices g := vertices_iff.mpr ⟨e,he,.inl rfl⟩
    have b : e.2 ∈ vertices g := vertices_iff.mpr ⟨e,he,.inr rfl⟩
    have absent : ∃ i : Port,tag e.1 i ∉ s := by
      by_contra h
      apply first
      refine full_mem.mpr ⟨a,?_⟩
      intro i
      by_contra missing
      exact h ⟨i,missing⟩
    obtain ⟨i,hi⟩ := absent
    exact .inr (full_mem.mpr ⟨b,fun j => (hit _ (blow_edge he i j)).resolve_left hi⟩)

theorem lift_cover {g : Edges} {s : Finset Nat} (hit : edgeCover g s) : edgeCover (blow g) (allCopies s) := by
  intro e he
  obtain ⟨f,hf,i,j,rfl⟩ := blow_edges he
  exact (hit f hf).imp (block_mem · i) (block_mem · j)

theorem blow_exact {g : Edges} {k : Nat} (best : Pivot.Exact g k) : Pivot.Exact (blow g) (7*k) := by
  obtain ⟨s,active,hit,size⟩ := best.1
  have legal : allCopies s ⊆ (vertices (blow g)).toFinset := by
    intro x hx
    obtain ⟨v,hv,i,_,rfl⟩ := mem_cells.mp hx
    exact List.mem_toFinset.mpr (vertices_blow.mpr ⟨v,List.mem_toFinset.mp (active hv),i,rfl⟩)
  refine ⟨⟨allCopies s,legal,lift_cover hit,by rw [block_count,size]⟩,?_⟩
  intro t cover
  have lower := best.2 _ (project_cover cover)
  have copies := full_bound g t
  omega

theorem blow_budget (g : Edges) (k : Nat) :
    DoubleCover.Tie.FixedPoint.within (blow g,7*k) ↔ DoubleCover.Tie.FixedPoint.within (g,k) := by
  constructor
  · rintro ⟨s,hit,limit⟩
    have bound := full_bound g s
    exact ⟨full g s,project_cover hit,by omega⟩
  · rintro ⟨s,hit,limit⟩
    exact ⟨allCopies s,lift_cover hit,by rw [block_count]; omega⟩

theorem project_neighborhood {g : Edges} {i h : Finset Nat} (seed : i.Nonempty)
    (legalI : i ⊆ (vertices (blow g)).toFinset) (separate : Disjoint i h)
    (edges : ∀ e ∈ blow g, (e.1 ∈ i → e.2 ∈ h) ∧ (e.2 ∈ i → e.1 ∈ h)) :
    (support g i).Nonempty ∧ support g i ⊆ (vertices g).toFinset ∧
      full g h ⊆ (vertices g).toFinset ∧ Disjoint (support g i) (full g h) ∧
      ∀ e ∈ g, (e.1 ∈ support g i → e.2 ∈ full g h) ∧ (e.2 ∈ support g i → e.1 ∈ full g h) := by
  obtain ⟨x,hx⟩ := seed
  obtain ⟨v,hv,j,rfl⟩ := vertices_blow.mp (List.mem_toFinset.mp (legalI hx))
  have used : (support g i).Nonempty := ⟨v,support_mem.mpr ⟨hv,j,hx⟩⟩
  refine ⟨used,fun _ h => (Finset.mem_filter.mp h).1,fun _ h => (Finset.mem_filter.mp h).1,?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro u hu other
    obtain ⟨_,l,inI⟩ := support_mem.mp hu
    exact Finset.disjoint_left.mp separate inI ((full_mem.mp other).2 l)
  · intro e he
    have a : e.1 ∈ vertices g := vertices_iff.mpr ⟨e,he,.inl rfl⟩
    have b : e.2 ∈ vertices g := vertices_iff.mpr ⟨e,he,.inr rfl⟩
    constructor
    · intro first
      obtain ⟨_,l,inside⟩ := support_mem.mp first
      exact full_mem.mpr ⟨b,fun r => (edges _ (blow_edge he l r)).1 inside⟩
    · intro second
      obtain ⟨_,r,inside⟩ := support_mem.mp second
      exact full_mem.mpr ⟨a,fun l => (edges _ (blow_edge he l r)).2 inside⟩

theorem tight_projects {g : Edges} {i h : Finset Nat} (w : Tight (blow g) i h) :
    Tight g (support g i) (full g h) := by
  obtain ⟨seed,legalI,_,separate,edges,small⟩ := w
  obtain ⟨used,iIn,hIn,apart,links⟩ := project_neighborhood seed legalI separate edges
  refine ⟨used,iIn,hIn,apart,links,?_⟩
  have a := full_bound g h
  have b := support_bound legalI
  omega

theorem blow_no_tight {g : Edges} (h : ¬∃ i t,Tight g i t) : ¬∃ i t,Tight (blow g) i t := by
  rintro ⟨i,t,shape⟩
  exact h ⟨_,_,tight_projects shape⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SaturationClones
