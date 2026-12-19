import ResidualProbeSharedSeedPairCoverFrontier

/-! A clique realizes the largest saving allowed by the exterior cover. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverFrontier

open Cslib.Logic.PL Cslib.Complexity
open CoverPlateau (ports demand score)
open TwinQuotient (WeightedQuery readWeight weightedWithin)

abbrev NamedChoices := List (Nat × Choice)

def names (rs : NamedChoices) : List Nat := rs.map Prod.fst

def ids (rs : NamedChoices) : Finset Nat := (names rs).toFinset

theorem mem_ids {rs : NamedChoices} {i : Nat} : i ∈ ids rs ↔ ∃ r ∈ rs, r.1 = i := by
  simp [ids,names]

def clique (rs : NamedChoices) : Edges :=
  (names rs).flatMap fun i => ((names rs).filter (· != i)).map (i, ·)

def links (rs : NamedChoices) : Edges :=
  rs.flatMap fun r => r.2.1.map (r.1, ·)

def gadget (rs : NamedChoices) : Edges := clique rs ++ links rs

theorem mem_clique {rs : NamedChoices} {i j : Nat} :
    (i,j) ∈ clique rs ↔ i ∈ ids rs ∧ j ∈ ids rs ∧ i ≠ j := by
  simp [clique,ids,ne_comm]

theorem mem_links {rs : NamedChoices} {i z : Nat} :
    (i,z) ∈ links rs ↔ ∃ r ∈ rs, r.1 = i ∧ z ∈ r.2.1 := by
  constructor
  · intro h
    obtain ⟨r,hr,w⟩ := List.mem_flatMap.mp h
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp w
    have same : x = z := congrArg Prod.snd eq
    exact ⟨r,hr,congrArg Prod.fst eq,same ▸ hx⟩
  · rintro ⟨r,hr,rfl,hz⟩
    exact List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr ⟨z,hz,rfl⟩⟩

def retable (table : Edges) (rs : NamedChoices) : Edges :=
  rs.map (fun r => (r.1,r.2.2)) ++ table

private theorem distinct_names {rs : NamedChoices} (unique : (names rs).Nodup)
    {a b : Nat × Choice} (ha : a ∈ rs) (hb : b ∈ rs) (same : a.1 = b.1) : a = b := by
  induction rs with
  | nil => simp at ha
  | cons r tail ih =>
    obtain ⟨missing,rest⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp ha with rfl | aTail
    · rcases List.mem_cons.mp hb with rfl | bTail
      · rfl
      · exact (missing (List.mem_map.mpr ⟨b,bTail,same.symm⟩)).elim
    · rcases List.mem_cons.mp hb with rfl | bTail
      · exact (missing (List.mem_map.mpr ⟨a,aTail,same⟩)).elim
      · exact ih rest aTail bTail

theorem read_named {table : Edges} {rs : NamedChoices} (unique : (names rs).Nodup)
    {r : Nat × Choice} (hr : r ∈ rs) : readWeight (retable table rs) r.1 = r.2.2 := by
  induction rs with
  | nil => simp at hr
  | cons first tail ih =>
    rcases List.mem_cons.mp hr with rfl | more
    · simp [retable,readWeight]
    · obtain ⟨absent,clean⟩ := List.nodup_cons.mp unique
      have different : first.1 ≠ r.1 := fun eq => absent (List.mem_map.mpr ⟨r,more,eq.symm⟩)
      have old := ih clean more
      unfold readWeight at old ⊢
      simpa only [retable,List.map_cons,List.cons_append,List.find?_cons,
        show (first.1 == r.1) = false by simp [different]] using old

theorem read_other {table : Edges} {rs : NamedChoices} {x : Nat} (absent : x ∉ ids rs) :
    readWeight (retable table rs) x = readWeight table x := by
  induction rs with
  | nil => rfl
  | cons r tail ih =>
    have different : r.1 ≠ x := fun eq => absent (mem_ids.mpr ⟨r,List.mem_cons_self ..,eq⟩)
    have earlier : x ∉ ids tail := by
      intro hx
      obtain ⟨p,hp,eq⟩ := mem_ids.mp hx
      exact absent (mem_ids.mpr ⟨p,List.mem_cons_of_mem _ hp,eq⟩)
    have old := ih earlier
    unfold readWeight at old ⊢
    simpa only [retable,List.map_cons,List.cons_append,List.find?_cons,
      show (r.1 == x) = false by simp [different]] using old

def total (table : Edges) (rs : NamedChoices) : Nat := score (retable table rs) (ids rs)

structure Proper (g : Edges) (xs : List Nat) (rs : NamedChoices) : Prop where
  unique : (names rs).Nodup
  fresh : ∀ i ∈ ids rs, i ∉ vertices g
  external : ∀ r ∈ rs, r.2.1 ⊆ ports g xs

private theorem ports_active {g : Edges} {xs : List Nat} {z : Nat} (h : z ∈ ports g xs) :
    z ∈ vertices g := (List.mem_filter.mp h).1

private theorem score_mono {table : Edges} {s t : Finset Nat} (sub : s ⊆ t) :
    score table s ≤ score table t := Finset.sum_le_sum_of_subset sub

private theorem score_union {table : Edges} {s t : Finset Nat} (h : Disjoint s t) :
    score table (s ∪ t) = score table s + score table t := Finset.sum_union h

private theorem outside_score {g table : Edges} {xs : List Nat} {rs : NamedChoices}
    (proper : Proper g xs rs) {o : Finset Nat} (active : o ⊆ (vertices g).toFinset) :
    score (retable table rs) o = score table o :=
  Finset.sum_congr rfl fun _ h => read_other (fun hi => proper.fresh _ hi (List.mem_toFinset.mp (active h)))

theorem gadget_exact {g table : Edges} {xs : List Nat} {rs : NamedChoices}
    (proper : Proper g xs rs) {o : Finset Nat} (active : o ⊆ (vertices g).toFinset) (d : Nat) :
    Saves (rs.map Prod.snd) o d ↔ ∃ s, s ⊆ ids rs ∧ edgeCover (gadget rs) (o ∪ s) ∧
      score (retable table rs) s + d ≤ total table rs := by
  have outside_id {i : Nat} (h : i ∈ ids rs) : i ∉ o :=
    fun ho => proper.fresh i h (List.mem_toFinset.mp (active ho))
  have keyScore {r : Nat × Choice} (hr : r ∈ rs) :
      score (retable table rs) ((ids rs).erase r.1) + r.2.2 = total table rs := by
    have here := mem_ids.mpr ⟨r,hr,rfl⟩
    unfold score total
    rw [← read_named proper.unique hr]
    exact Finset.sum_erase_add _ _ here
  constructor
  · rintro (rfl | ⟨state,present,compatible,saved⟩)
    · refine ⟨ids rs,Finset.Subset.rfl,?_,by simp [total]⟩
      intro ⟨i,j⟩ he
      rcases List.mem_append.mp he with c | l
      · exact .inl (Finset.mem_union_right _ (mem_clique.mp c).1)
      · obtain ⟨row,hr,rfl,_⟩ := mem_links.mp l
        exact .inl (Finset.mem_union_right _ (mem_ids.mpr ⟨row,hr,rfl⟩))
    · obtain ⟨row,hr,rfl⟩ := List.mem_map.mp present
      have charge := keyScore hr
      refine ⟨(ids rs).erase row.1,Finset.erase_subset _ _,?_,by omega⟩
      intro ⟨i,j⟩ he
      change i ∈ o ∪ (ids rs).erase row.1 ∨ j ∈ o ∪ (ids rs).erase row.1
      by_cases missing : i = row.1
      · rcases List.mem_append.mp he with c | l
        · have ⟨_,hj,ne⟩ := mem_clique.mp c
          exact .inr (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨fun eq => ne (missing.trans eq.symm),hj⟩))
        · obtain ⟨other,hOther,eq,hj⟩ := mem_links.mp l
          have both := distinct_names proper.unique hOther hr (eq.trans missing)
          exact .inr (Finset.mem_union_left _ (compatible (List.mem_toFinset.mpr (both ▸ hj))))
      · have inside : i ∈ ids rs := (List.mem_append.mp he).elim (fun c => (mem_clique.mp c).1) (fun l => by
          obtain ⟨other,h,eq,_⟩ := mem_links.mp l
          exact mem_ids.mpr ⟨other,h,eq⟩)
        exact .inl (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨missing,inside⟩))
  · rintro ⟨s,sub,cover,lim⟩
    by_cases all : ids rs ⊆ s
    · have eq := Finset.Subset.antisymm sub all
      rw [eq] at lim
      change total table rs + d ≤ total table rs at lim
      exact .inl (by omega)
    · obtain ⟨i,hi,missing⟩ := Finset.not_subset.mp all
      obtain ⟨row,hr,rfl⟩ := mem_ids.mp hi
      have absent : row.1 ∉ o ∪ s := fun h => (Finset.mem_union.mp h).elim (outside_id hi) missing
      have exactly : s = (ids rs).erase row.1 := by
        apply Finset.Subset.antisymm
        · intro x hx
          exact Finset.mem_erase.mpr ⟨fun h => missing (h ▸ hx),sub hx⟩
        · intro j hj
          obtain ⟨ne,inside⟩ := Finset.mem_erase.mp hj
          have edge := mem_clique.mpr ⟨hi,inside,ne.symm⟩
          have yes := (cover (row.1,j) (List.mem_append_left _ edge)).resolve_left absent
          exact (Finset.mem_union.mp yes).resolve_left (outside_id inside)
      have compatible : Compatible row.2 o := by
        intro z hz
        have port := proper.external row hr (List.mem_toFinset.mp hz)
        have edge := mem_links.mpr ⟨row,hr,rfl,List.mem_toFinset.mp hz⟩
        have yes := (cover (row.1,z) (List.mem_append_right _ edge)).resolve_left absent
        exact (Finset.mem_union.mp yes).resolve_right
          (fun hs => proper.fresh _ (sub hs) (ports_active port))
      rw [exactly] at lim
      have charge := keyScore hr
      exact .inr ⟨row.2,List.mem_map.mpr ⟨row,hr,rfl⟩,compatible,by omega⟩

def reduced (q : WeightedQuery) (xs : List Nat) (rs : NamedChoices) (high : Nat) : WeightedQuery :=
  ((Pivot.drop q.1.1 xs ++ gadget rs,retable q.1.2 rs),q.2 + total q.1.2 rs - high)

theorem reduction_exact (q : WeightedQuery) {xs : List Nat} {rs : NamedChoices} {high : Nat}
    (proper : Proper q.1.1 xs rs) (correct : Certified q xs high (rs.map Prod.snd)) :
    weightedWithin q ↔ high ≤ q.2 + total q.1.2 rs ∧ weightedWithin (reduced q xs rs high) := by
  let tab := retable q.1.2 rs
  let w := total q.1.2 rs
  let active := (vertices q.1.1).toFinset
  constructor
  · rintro ⟨s,hit,lim⟩
    let trim := s ∩ active
    have hitTrim : edgeCover q.1.1 trim := by
      intro e he
      exact (hit e he).imp
        (fun h => Finset.mem_inter.mpr ⟨h,List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,he,.inl rfl⟩)⟩)
        (fun h => Finset.mem_inter.mpr ⟨h,List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,he,.inr rfl⟩)⟩)
    have trimBound : score q.1.2 trim ≤ q.2 := (score_mono Finset.inter_subset_left).trans lim
    let o := trim \ xs.toFinset
    let m := trim ∩ xs.toFinset
    obtain ⟨outer,inside⟩ := CoverPlateau.original_split (xs := xs) hitTrim
    have activeOutside : o ⊆ active := Finset.sdiff_subset.trans Finset.inter_subset_right
    have parts : score q.1.2 trim = score q.1.2 o + score q.1.2 m := by
      have disjoint : Disjoint o m := Finset.disjoint_left.mpr
        (fun _ h j => (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp j).2)
      rw [← score_union disjoint]
      congr 1
      ext x
      by_cases h : x ∈ xs.toFinset <;> simp_all [o,m]
    let d := high-score q.1.2 m
    have saving : Saves (rs.map Prod.snd) o d := by
      by_cases bound : score q.1.2 m ≤ high
      · exact (correct o d).mpr ⟨m,inside,by dsimp [d]; omega⟩
      · exact .inl (by dsimp [d]; omega)
    obtain ⟨chosen,chosenIDs,graphCover,newCost⟩ := (gadget_exact proper activeOutside d).mp saving
    have disjoint : Disjoint o chosen := by
      apply Finset.disjoint_left.mpr
      exact fun x ho hc => proper.fresh x (chosenIDs hc) (List.mem_toFinset.mp (activeOutside ho))
    have cost : score tab (o ∪ chosen) = score q.1.2 o + score tab chosen := by
      rw [score_union disjoint,outside_score proper activeOutside]
    have feas : score tab (o ∪ chosen) + high ≤ q.2+w := by
      change score tab chosen + d ≤ w at newCost
      dsimp [d] at newCost
      omega
    refine ⟨by omega,o ∪ chosen,?_,?_⟩
    · intro e he
      rcases List.mem_append.mp he with h | h
      · exact (outer e h).imp (fun yes => Finset.mem_union_left _ yes) (fun yes => Finset.mem_union_left _ yes)
      · exact graphCover e h
    · change score tab (o ∪ chosen) ≤ q.2+w-high
      omega
  · rintro ⟨room,u,cover,lim⟩
    let o := (u ∩ active) \ xs.toFinset
    let chosen := u ∩ ids rs
    have activeOutside : o ⊆ active := Finset.sdiff_subset.trans Finset.inter_subset_right
    have outer : edgeCover (Pivot.drop q.1.1 xs) o := by
      intro e he
      obtain ⟨before,first,second⟩ := Pivot.drop_iff.mp he
      have full := cover e (List.mem_append_left _ he)
      exact full.imp
        (fun h => Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨h,
          List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,before,.inl rfl⟩)⟩, by simpa⟩)
        (fun h => Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨h,
          List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,before,.inr rfl⟩)⟩, by simpa⟩)
    have graphCover : edgeCover (gadget rs) (o ∪ chosen) := by
      intro ⟨i,j⟩ he
      have full := cover (i,j) (List.mem_append_right _ he)
      have proxy {x : Nat} (key : x ∈ ids rs) (selected : x ∈ u) : x ∈ o ∪ chosen :=
        Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨selected,key⟩)
      rcases List.mem_append.mp he with c | l
      · obtain ⟨hi,hj,_⟩ := mem_clique.mp c
        exact full.imp (proxy hi) (proxy hj)
      · obtain ⟨row,hr,rfl,hj⟩ := mem_links.mp l
        have port := proper.external row hr hj
        exact full.imp (proxy (mem_ids.mpr ⟨row,hr,rfl⟩)) (fun selected => Finset.mem_union_left _
          (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨selected,List.mem_toFinset.mpr (ports_active port)⟩,
            by simpa using (CoverPlateau.mem_ports.mp port).1⟩))
    have keyBound : score tab chosen ≤ w := score_mono Finset.inter_subset_right
    let d := w-score tab chosen
    have saving := (gadget_exact (table := q.1.2) proper activeOutside d).mpr
      ⟨chosen,Finset.inter_subset_right,graphCover,by change score tab chosen+d ≤ w; dsimp [d]; omega⟩
    obtain ⟨s,localHit,cost⟩ := (correct o d).mp saving
    have sub : o ∪ chosen ⊆ u :=
      Finset.union_subset (Finset.sdiff_subset.trans Finset.inter_subset_left) Finset.inter_subset_left
    have disjoint : Disjoint o chosen := Finset.disjoint_left.mpr (fun x hx hy =>
      proper.fresh x (Finset.mem_inter.mp hy).2 (List.mem_toFinset.mp (activeOutside hx)))
    have bound : score q.1.2 o + score tab chosen ≤ score tab u := by
      rw [← outside_score proper activeOutside,← score_union disjoint]
      exact score_mono sub
    have separate : Disjoint o s := Finset.disjoint_left.mpr
      (fun _ ho hs => (Finset.mem_sdiff.mp ho).2 (localHit.1 hs))
    refine ⟨o ∪ s,CoverPlateau.original_join outer localHit,?_⟩
    change score q.1.2 (o ∪ s) ≤ q.2
    rw [score_union separate]
    change score tab u ≤ q.2+w-high at lim
    dsimp [d] at cost
    omega

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverFrontier
