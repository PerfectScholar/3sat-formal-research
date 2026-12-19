import ResidualProbeSharedSeedPairCoverAdditiveLower

/-! At a fixed exterior, disjoint interiors without cross edges have additive cover cost. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverAdditive

open Cslib.Logic.PL Cslib.Complexity
open DoubleCover.Tie.FixedPoint (Adjoins)
open CoverPlateau (LocalCover LocalMin demand inner ports score)

structure Separated (g : Edges) (xs ys : List Nat) : Prop where
  apart : Disjoint xs.toFinset ys.toFinset
  uncoupled : ∀ x ∈ xs, ∀ y ∈ ys, ¬ Adjoins g x y

theorem Separated.symm {g xs ys} (h : Separated g xs ys) : Separated g ys xs :=
  ⟨h.apart.symm,fun y hy x hx edge => h.uncoupled x hx y hy edge.symm⟩

theorem demand_append {g : Edges} {xs ys : List Nat} (h : Separated g xs ys) (o : Finset Nat) :
    demand g (xs ++ ys) o = demand g xs o ∪ demand g ys o := by
  ext x
  simp only [Finset.mem_union,CoverPlateau.mem_demand,List.mem_append]
  constructor
  · rintro ⟨xside,z,hz,absent,link⟩
    have zside := (CoverPlateau.mem_ports.mp hz).1
    exact xside.imp
      (fun hx => ⟨hx,z,CoverPlateau.mem_ports.mpr
        ⟨fun hz => zside (List.mem_append_left _ hz),x,hx,link⟩,absent,link⟩)
      (fun hx => ⟨hx,z,CoverPlateau.mem_ports.mpr
        ⟨fun hz => zside (List.mem_append_right _ hz),x,hx,link⟩,absent,link⟩)
  · have fromPart {a b : List Nat} (apart : Separated g a b) {z : Nat} (inside : x ∈ a)
        (port : z ∈ ports g a) (link : Adjoins g z x) : z ∉ a ∧ z ∉ b :=
      ⟨(CoverPlateau.mem_ports.mp port).1,fun hz => apart.uncoupled x inside z hz link.symm⟩
    rintro (⟨hx,z,hz,absent,link⟩ | ⟨hx,z,hz,absent,link⟩)
    · have stay := fromPart h hx hz link
      exact ⟨.inl hx,z,CoverPlateau.mem_ports.mpr
        ⟨fun atAll => (List.mem_append.mp atAll).elim stay.1 stay.2,
          x,List.mem_append_left _ hx,link⟩,absent,link⟩
    · have stay := fromPart h.symm hx hz link
      exact ⟨.inr hx,z,CoverPlateau.mem_ports.mpr
        ⟨fun atAll => (List.mem_append.mp atAll).elim stay.2 stay.1,
          x,List.mem_append_right _ hx,link⟩,absent,link⟩

theorem inner_append_mem {g : Edges} {xs ys : List Nat} (h : Separated g xs ys) (e : Nat × Nat) :
    e ∈ inner g (xs ++ ys) ↔ e ∈ inner g xs ∨ e ∈ inner g ys := by
  simp only [CoverPlateau.mem_inner,List.mem_append]
  constructor
  · rintro ⟨he,ex | ex,ey | ey⟩
    · exact .inl ⟨he,ex,ey⟩
    · exact (h.uncoupled _ ex _ ey (.inl he)).elim
    · exact (h.uncoupled _ ey _ ex (.inr he)).elim
    · exact .inr ⟨he,ex,ey⟩
  · rintro (⟨he,ex,ey⟩ | ⟨he,ex,ey⟩)
    · exact ⟨he,.inl ex,.inl ey⟩
    · exact ⟨he,.inr ex,.inr ey⟩

private theorem restrict_local {g : Edges} {xs ys : List Nat} {o s : Finset Nat}
    (part : xs ⊆ ys) (demandSub : demand g xs o ⊆ demand g ys o)
    (cover : LocalCover g ys (demand g ys o) s) :
    LocalCover g xs (demand g xs o) (s ∩ xs.toFinset) := by
  refine ⟨Finset.inter_subset_right,?_,?_⟩
  · intro x hx
    exact Finset.mem_inter.mpr ⟨cover.2.1 (demandSub hx),
      List.mem_toFinset.mpr (CoverPlateau.mem_demand.mp hx).1⟩
  · intro e he
    obtain ⟨edge,a,b⟩ := CoverPlateau.mem_inner.mp he
    exact (cover.2.2 _ (CoverPlateau.mem_inner.mpr ⟨edge,part a,part b⟩)).imp
      (fun x => Finset.mem_inter.mpr ⟨x,List.mem_toFinset.mpr a⟩)
      (fun x => Finset.mem_inter.mpr ⟨x,List.mem_toFinset.mpr b⟩)

theorem local_append_split {g : Edges} {xs ys : List Nat} {o s : Finset Nat}
    (apart : Separated g xs ys) (cover : LocalCover g (xs ++ ys) (demand g (xs ++ ys) o) s) :
    LocalCover g xs (demand g xs o) (s ∩ xs.toFinset) ∧
      LocalCover g ys (demand g ys o) (s ∩ ys.toFinset) := by
  have eq := demand_append apart o
  exact ⟨restrict_local (fun _ => List.mem_append_left _) (eq ▸ Finset.subset_union_left) cover,
    restrict_local (fun _ => List.mem_append_right _) (eq ▸ Finset.subset_union_right) cover⟩

theorem local_append_join {g : Edges} {xs ys : List Nat} {o s t : Finset Nat}
    (apart : Separated g xs ys) (a : LocalCover g xs (demand g xs o) s)
    (b : LocalCover g ys (demand g ys o) t) :
    LocalCover g (xs ++ ys) (demand g (xs ++ ys) o) (s ∪ t) := by
  refine ⟨?_,?_,?_⟩
  · rw [List.toFinset_append]
    exact Finset.union_subset (a.1.trans Finset.subset_union_left) (b.1.trans Finset.subset_union_right)
  · rw [demand_append apart o]
    exact Finset.union_subset (a.2.1.trans Finset.subset_union_left) (b.2.1.trans Finset.subset_union_right)
  · intro e he
    rcases (inner_append_mem apart e).mp he with left | right
    · exact (a.2.2 e left).imp (Finset.mem_union_left _) (Finset.mem_union_left _)
    · exact (b.2.2 e right).imp (Finset.mem_union_right _) (Finset.mem_union_right _)

theorem local_append_min {g table : Edges} {xs ys : List Nat} {o : Finset Nat} {a b : Nat}
    (separate : Separated g xs ys)
    (left : LocalMin g table xs (demand g xs o) a)
    (right : LocalMin g table ys (demand g ys o) b) :
    LocalMin g table (xs ++ ys) (demand g (xs ++ ys) o) (a+b) := by
  refine ⟨?_,?_⟩
  · obtain ⟨s,hs,cs⟩ := left.exists_cover
    obtain ⟨t,ht,ct⟩ := right.exists_cover
    have dis := separate.apart.mono hs.1 ht.1
    refine ⟨s ∪ t,local_append_join separate hs ht,?_⟩
    unfold score at *
    rw [Finset.sum_union dis,cs,ct]
  · intro s cover
    obtain ⟨goodA,goodB⟩ := local_append_split separate cover
    have coverAll : (s ∩ xs.toFinset) ∪ (s ∩ ys.toFinset) = s := by
      ext x
      simp only [Finset.mem_union,Finset.mem_inter,List.mem_toFinset]
      constructor
      · exact fun h => h.elim And.left And.left
      · intro hx
        have inside := List.mem_append.mp (List.mem_toFinset.mp (cover.1 hx))
        exact inside.imp (fun h => ⟨hx,h⟩) (fun h => ⟨hx,h⟩)
    have dis : Disjoint (s ∩ xs.toFinset) (s ∩ ys.toFinset) :=
      separate.apart.mono Finset.inter_subset_right Finset.inter_subset_right
    have add := Nat.add_le_add (left.lower _ goodA) (right.lower _ goodB)
    unfold score at *
    rwa [← Finset.sum_union dis,coverAll] at add

theorem localMin_congr {g table : Edges} {xs ys : List Nat} {o : Finset Nat} {a : Nat}
    (names : xs.toFinset = ys.toFinset) :
    LocalMin g table xs (demand g xs o) a ↔ LocalMin g table ys (demand g ys o) a := by
  have member (x : Nat) : x ∈ xs ↔ x ∈ ys := by
    rw [← List.mem_toFinset,← List.mem_toFinset,names]
  have edges : inner g xs = inner g ys := by
    apply List.filter_congr
    intro e _
    apply Bool.eq_iff_iff.mpr
    simpa only [Bool.and_eq_true,List.contains_iff_mem] using and_congr (member e.1) (member e.2)
  have boundary (z : Nat) : z ∈ ports g xs ↔ z ∈ ports g ys := by
    simp only [CoverPlateau.mem_ports,member]
  have forced : demand g xs o = demand g ys o := by
    ext x
    simp only [CoverPlateau.mem_demand,member,boundary]
  have same (s : Finset Nat) : LocalCover g xs (demand g xs o) s ↔
      LocalCover g ys (demand g ys o) s := by
    simp only [LocalCover,names,forced,edges]
  constructor
  · intro h
    obtain ⟨s,cover,cost⟩ := h.exists_cover
    exact ⟨⟨s,(same s).mp cover,cost⟩,fun t hit => h.lower t ((same t).mpr hit)⟩
  · intro h
    obtain ⟨s,cover,cost⟩ := h.exists_cover
    exact ⟨⟨s,(same s).mpr cover,cost⟩,fun t hit => h.lower t ((same t).mp hit)⟩

theorem separated_flatten {g : Edges} {xs : List Nat} {parts : List (List Nat)}
    (h : ∀ p ∈ parts, Separated g xs p) : Separated g xs parts.flatten := by
  refine ⟨Finset.disjoint_left.mpr ?_,?_⟩
  · intro x hx hxParts
    obtain ⟨p,hp,here⟩ := List.mem_flatten.mp (List.mem_toFinset.mp hxParts)
    exact Finset.disjoint_left.mp (h p hp).apart hx (List.mem_toFinset.mpr here)
  · intro x hx y hy edge
    obtain ⟨p,hp,here⟩ := List.mem_flatten.mp hy
    exact (h p hp).uncoupled x hx y here edge

theorem factorMin {g table : Edges} {o : Finset Nat} {parts : List (List Nat)} {cost : List Nat → Nat}
    (apart : parts.Pairwise (Separated g))
    (best : ∀ p ∈ parts, LocalMin g table p (demand g p o) (cost p)) :
    LocalMin g table parts.flatten (demand g parts.flatten o) ((parts.map cost).sum) := by
  induction parts with
  | nil =>
    simp only [List.flatten_nil,List.map_nil,List.sum_nil]
    have none : demand g [] o ⊆ ∅ := by
      intro x hx
      exact (List.not_mem_nil (CoverPlateau.mem_demand.mp hx).1).elim
    exact ⟨⟨∅,⟨Finset.empty_subset _,none,by simp [CoverPlateau.inner,edgeCover]⟩,
      by simp [score]⟩,fun _ _ => Nat.zero_le _⟩
  | cons first tail ih =>
    obtain ⟨different,clean⟩ := List.pairwise_cons.mp apart
    exact local_append_min (separated_flatten different) (best first (List.mem_cons_self ..))
      (ih clean (fun p hp => best p (List.mem_cons_of_mem _ hp)))

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverAdditive
