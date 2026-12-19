import ResidualProbeSharedSeedPairPendantReduction

/-! Recover the #841 regions by adjacency, without inspecting their vertex names. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Pendant.Coverage

open Cslib.Logic.PL Cslib.Complexity
open Function
open Leaves.Closure.Joint
open Neighborhood.Crown (incident incident_iff)
open DoubleCover.Tie.FixedPoint

private def privateNames (v : Nat) : Finset Nat :=
  ((Finset.univ : Finset Port).erase 0).map (embed v)

private theorem private_mem {v x : Nat} : x ∈ privateNames v ↔ ∃ i : Port,i ≠ 0 ∧ tag v i = x := by
  simp only [privateNames,Finset.mem_map,Finset.mem_erase,Finset.mem_univ,and_true,embed]
  rfl

private theorem tagged_mem {v : Nat} {i : Port} (nonzero : i ≠ 0) : tag v i ∈ privateNames v :=
  private_mem.mpr ⟨i,nonzero,rfl⟩

private theorem no_root (v : Nat) : root v ∉ privateNames v := by
  rintro h
  obtain ⟨i,nonzero,eq⟩ := private_mem.mp h
  exact nonzero (tag_eq eq).2

private theorem adjacent_exact {g : Edges} {x y : Nat} :
    adjacent g x y = true ↔ Adjoins g x y := by
  simp [adjacent,Adjoins,Bool.or_eq_true]

private theorem local_adj {g : Edges} {v : Nat} {i j : Port} (hv : v ∈ vertices g)
    (near : Adjoins localEdges i j) : adjacent (pad g) (tag v i) (tag v j) = true :=
  adjacent_exact.mpr (near.imp (frame_edge hv) (frame_edge hv))

private theorem private_radius : ∀ i : Port,i ≠ 0 →
    i = 1 ∨ Adjoins localEdges i 1 ∨
      ∃ j : Port,j ≠ 0 ∧ Adjoins localEdges j 1 ∧ Adjoins localEdges i j := by
  decide +kernel

private theorem grow_safe {g : Edges} {v : Nat} {xs : List Nat}
    (current : ∀ x ∈ xs,x ∈ privateNames v) :
    ∀ x ∈ grow (pad g) (root v) xs,x ∈ privateNames v := by
  intro x hx
  obtain ⟨active,notRoot,seen⟩ := grow_exact.mp hx
  rcases seen with inXs | ⟨y,inXs,near⟩
  · exact current _ inXs
  · obtain ⟨i,internal,rfl⟩ := private_mem.mp (current _ inXs)
    obtain ⟨w,_,j,rfl⟩ := vertices_pad.mp active
    rcases decode_adj (adjacent_exact.mp near) with ⟨_,rootI,_⟩ | ⟨same,_⟩
    · exact (internal rootI).elim
    · subst w
      exact tagged_mem (fun eq => notRoot (congrArg (tag v) eq))

private theorem grows_here {g : Edges} {v : Nat} {xs : List Nat} {i : Port}
    (hv : v ∈ vertices g) (hi : i ≠ 0)
    (found : tag v i ∈ xs ∨ ∃ w ∈ xs,adjacent (pad g) (tag v i) w = true) :
    tag v i ∈ grow (pad g) (root v) xs :=
  grow_exact.mpr ⟨vertices_pad.mpr ⟨v,hv,i,rfl⟩,fun eq => hi (tag_eq eq).2,found⟩

theorem pad_region {g : Edges} {v : Nat} (hv : v ∈ vertices g) (x : Nat) :
    x ∈ region (pad g) (root v) (tag v 1) ↔ x ∈ privateNames v := by
  let step := grow (pad g) (root v)
  let seed := [tag v 1]
  have one : (1 : Port) ≠ 0 := by decide
  have seedInside : ∀ y ∈ seed,y ∈ privateNames v := fun y hy =>
    (List.mem_singleton.mp hy).symm ▸ tagged_mem one
  have safe : ∀ y ∈ step (step seed),y ∈ privateNames v := grow_safe (grow_safe seedInside)
  have seedGrows : tag v 1 ∈ step seed := grows_here hv one (.inl List.mem_cons_self)
  have direct {i : Port} (hi : i ≠ 0) (h : Adjoins localEdges i 1) : tag v i ∈ step seed :=
    grows_here hv hi (.inr ⟨_,List.mem_cons_self,local_adj hv h⟩)
  have full : ∀ y ∈ privateNames v,y ∈ step (step seed) := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := private_mem.mp hy
    rcases private_radius i hi with rfl | h | ⟨j,hj,first,last⟩
    · exact grows_here hv one (.inl seedGrows)
    · exact grows_here hv hi (.inl (direct hi h))
    · exact grows_here hv hi (.inr ⟨_,direct hj first,local_adj hv last⟩)
  have stays (k : Nat) (y : Nat) : y ∈ (step^[k]) (step (step seed)) ↔ y ∈ privateNames v := by
    induction k generalizing y with
    | zero => exact ⟨safe y,full y⟩
    | succ k ih =>
      rw [iterate_succ_apply']
      have all (z : Nat) : z ∈ (step^[k]) (step (step seed)) ↔ z ∈ privateNames v := by
        exact ih z
      constructor
      · exact grow_safe (fun _ h => (all _).mp h) y
      · intro h
        obtain ⟨i,hi,rfl⟩ := private_mem.mp h
        exact grows_here hv hi (.inl ((all _).mpr h))
  have growFive : region (pad g) (root v) (tag v 1) = (step^[3]) (step (step seed)) := by
    change (step^[5]) seed = _
    rw [show (5 : Nat) = 3+2 from rfl,iterate_add_apply]
    rfl
  rw [growFive]
  exact stays 3 x

private theorem listed_scope {g : Edges} {v : Nat} {xs : List Nat}
    (hv : v ∈ vertices g) (members : ∀ x,x ∈ xs ↔ x ∈ privateNames v) {e : Nat × Nat} :
    e ∈ incident (pad g) xs ↔ e ∈ frame v := by
  constructor
  · intro used
    obtain ⟨he,hit⟩ := incident_iff.mp used
    rcases edge_cases he with ⟨f,_,rfl⟩ | ⟨w,_,f,localRow,rfl⟩
    · have rootPrivate : ∀ u,root u ∉ xs := by
        intro u hu
        obtain ⟨i,ne,eq⟩ := private_mem.mp ((members _).mp hu)
        exact ne (tag_eq eq).2
      exact (hit.elim (rootPrivate _) (rootPrivate _)).elim
    · have same : v = w := by
        rcases hit with first | last
        · obtain ⟨i,_,eq⟩ := private_mem.mp ((members _).mp first)
          exact (tag_eq eq).1
        · obtain ⟨i,_,eq⟩ := private_mem.mp ((members _).mp last)
          exact (tag_eq eq).1
      subst w
      exact List.mem_map.mpr ⟨f,localRow,rfl⟩
  · intro he
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
    have has : ∀ e ∈ localEdges,e.1 ≠ 0 ∨ e.2 ≠ 0 := by decide +kernel
    exact incident_iff.mpr ⟨frame_edge hv hf,(has f hf).imp
      (fun h => (members _).mpr (tagged_mem h)) (fun h => (members _).mpr (tagged_mem h))⟩

private theorem part_minimum {g : Edges} {v : Nat} {xs fixed : List Nat}
    (hv : v ∈ vertices g) (members : ∀ x,x ∈ xs ↔ x ∈ privateNames v) (onlyRoot : fixed ⊆ [root v]) :
    LocalMin (incident (pad g) xs) fixed xs 4 := by
  let chosen := paid.map (embed v)
  have within : chosen ⊆ xs.toFinset := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
    exact List.mem_toFinset.mpr ((members _).mpr (tagged_mem (fun h => port_unpaid (h ▸ hi))))
  have cover : edgeCover (incident (pad g) xs) (fixed.toFinset ∪ chosen) := by
    intro e he
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp ((listed_scope hv members).mp he)
    exact (paid_covers f hf).imp
      (fun h => Finset.mem_union_right _ (Finset.mem_map.mpr ⟨_,h,rfl⟩))
      (fun h => Finset.mem_union_right _ (Finset.mem_map.mpr ⟨_,h,rfl⟩))
  refine ⟨⟨chosen,within,cover,by simp [chosen,paid_card]⟩,?_⟩
  intro t _ hit
  let u := (slice t v).erase 0
  have pays : localCover (insert 0 u) := by
    intro f hf
    have covered := hit _ ((listed_scope hv members).mpr (List.mem_map.mpr ⟨f,hf,rfl⟩))
    have pull (i : Port) (hi : tag v i ∈ fixed.toFinset ∪ t) : i ∈ insert 0 u := by
      by_cases h : i = 0
      · simp [h]
      · have fromPrivate := (Finset.mem_union.mp hi).resolve_left (fun bad =>
          h (tag_eq (List.mem_singleton.mp (onlyRoot (List.mem_toFinset.mp bad)))).2)
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h,mem_slice.mpr fromPrivate⟩)
    exact covered.imp (pull _) (pull _)
  have bound := local_cost (insert 0 u) pays
  have zeroAbsent : (0 : Port) ∉ u := Finset.notMem_erase _ _
  simp only [Finset.mem_insert_self,ite_true,Finset.card_insert_of_notMem zeroAbsent] at bound
  have sub : u.map (embed v) ⊆ t := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
    exact mem_slice.mp (Finset.mem_erase.mp hi).2
  have upper := Finset.card_le_card sub
  rw [Finset.card_map] at upper
  omega

private theorem cap_is_six {v : Nat} {xs : List Nat} (unique : xs.Nodup)
    (members : ∀ x,x ∈ xs ↔ x ∈ privateNames v) : xs.length = 6 := by
  have eq : xs.toFinset = privateNames v := by
    ext x
    exact List.mem_toFinset.trans (members x)
  rw [← List.toFinset_card_of_nodup unique,eq,privateNames,Finset.card_map]
  decide

theorem pad_probe {g : Edges} {v : Nat} (hv : v ∈ vertices g) :
    probe (pad g) (root v,tag v 1) =
      some (Pivot.drop (pad g) (region (pad g) (root v) (tag v 1)),4) := by
  let xs := region (pad g) (root v) (tag v 1)
  have unique : xs.Nodup := region_nodup ..
  have members : ∀ x,x ∈ xs ↔ x ∈ privateNames v := pad_region hv
  have fit : xs.length ≤ 6 := (cap_is_six unique members).le
  have checks : screen (pad g) (root v) xs = true := by
    refine screen_exact.mpr ⟨fit,fun h => no_root v ((members _).mp h),?_⟩
    intro e he
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp ((listed_scope hv members).mp he)
    have side (i : Port) : tag v i ∈ xs ∨ tag v i = root v := by
      by_cases h : i = 0
      · exact .inr (congrArg (tag v) h)
      · exact .inl ((members _).mpr (tagged_mem h))
    exact ⟨side f.1,side f.2⟩
  have value {fixed : List Nat} (only : fixed ⊆ [root v]) :
      cost (incident (pad g) xs) fixed xs = some 4 := by
    have best := part_minimum hv members only
    obtain ⟨n,hn⟩ := cost_exists unique fit (incident_all (pad g) xs fixed)
    have other := cost_exact unique fit hn
    obtain ⟨s,hs,works,size⟩ := best.witness
    obtain ⟨t,ht,worksT,sizeT⟩ := other.witness
    have eq : n = 4 := Nat.le_antisymm (size ▸ other.lower s hs works) (sizeT ▸ best.lower t ht worksT)
    exact eq ▸ hn
  have a : cost (incident (pad g) xs) [root v] xs = some 4 := value (fun _ h => h)
  have b : cost (incident (pad g) xs) [] xs = some 4 := value (List.nil_subset _)
  change offer (pad g) (root v) xs = some (Pivot.drop (pad g) xs,4)
  simp [offer,checks,profile_eq,a,b,combine]

theorem pad_reopened {g : Edges} (nonempty : g ≠ []) :
    ∃ p,simplify (pad g) = some p ∧ Leaves.Closure.Joint.Rule (pad g) p := by
  obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil _ nonempty
  have hv : e.1 ∈ vertices g := vertices_iff.mpr ⟨e,he,.inl rfl⟩
  have arc : (root e.1,tag e.1 1) ∈ oriented (pad g) :=
    oriented_exact.mpr (.inl (frame_edge hv (e := (0,1)) (by decide)))
  obtain ⟨p,hp⟩ := extra_exists arc (pad_probe hv)
  exact ⟨p,by simp [simplify,hp],extra_rule hp⟩

def forceCase : Edges := [(0,1),(0,2),(2,3)]

theorem force_case : probe forceCase (0,1) = some ([(2,3)],1) := by decide +kernel

def crossingCase : Edges := [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,7),(7,8)]

theorem crossing_case : (region crossingCase 0 1).length = 6 ∧
    6 ∈ region crossingCase 0 1 ∧ 7 ∉ region crossingCase 0 1 ∧
    screen crossingCase 0 (region crossingCase 0 1) = false ∧ probe crossingCase (0,1) = none := by
  decide +kernel

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Pendant.Coverage
