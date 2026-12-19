import ResidualThreePortRelativeNative
import ResidualPortedCubeNative
import ResidualSemanticSupportBinaryQuotientNative

/-! A lower bound on the actual boundary of every three-name region, witnessed by an existing neutral pad. -/
namespace CanonicalResidual.ThreePortPrimalBarrier

open Cslib.Logic.PL Finset DistinctSupports
open SingletonScope (neighbors neighbors_mem)
open TwoTerminal (Names localRows mem_local)
open ThreePortEdges (boundary mem_boundary asPorts candidates)
open SemanticSupport

def DegreeFloor (n : Nat) (f : CNF Nat) : Prop := ∀ v ∈ f.distinctVars, n ≤ (neighbors f v).length

theorem boundary_degree_bound {f : CNF Nat} {inside : Names} {v : Nat} (here : v ∈ inside) :
    (neighbors f v).length ≤ inside.length - 1 + (boundary (localRows f inside) inside).length := by
  let internal := inside.toFinset.erase v
  let external := (boundary (localRows f inside) inside).toFinset
  have sub : (neighbors f v).toFinset ⊆ internal ∪ external := by
    intro x hx
    obtain ⟨apart,r,hr,vIn,xIn⟩ := neighbors_mem.mp (List.mem_toFinset.mp hx)
    by_cases inner : x ∈ inside
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨apart,List.mem_toFinset.mpr inner⟩)
    · obtain ⟨l,hl,name⟩ := support_mem.mp vIn
      have used : r ∈ localRows f inside := mem_local.mpr ⟨hr,l,hl,name.symm ▸ here⟩
      obtain ⟨⟨y,b⟩,hm,eq⟩ := support_mem.mp xIn
      change y = x at eq
      subst y
      have port := mem_boundary.mpr ⟨CNF.mem_vars.mpr ⟨r,used,b,hm⟩,inner⟩
      exact Finset.mem_union_right _ (List.mem_toFinset.mpr port)
  have count := (Finset.card_le_card sub).trans (Finset.card_union_le internal external)
  have unique : (neighbors f v).Nodup := (CNF.nodup_distinctVars _).filter _
  rw [List.toFinset_card_of_nodup unique] at count
  have inBound : internal.card ≤ inside.length - 1 := by
    unfold internal
    rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr here)]
    exact Nat.sub_le_sub_right (List.toFinset_card_le inside) 1
  exact count.trans (Nat.add_le_add inBound (List.toFinset_card_le _))

theorem three_name_boundary {f : CNF Nat} (dense : DegreeFloor 6 f) {inside : Names}
    (size : inside.length = 3) (active : inside ⊆ f.distinctVars) :
    4 ≤ (boundary (localRows f inside) inside).length := by
  obtain ⟨v,used⟩ := List.exists_mem_of_ne_nil inside (fun empty => by simp [empty] at size)
  have many := dense v (active used)
  have bound := boundary_degree_bound (f := f) used
  omega

private theorem singleton_stops {f : CNF Nat} (dense : DegreeFloor 6 f) : LowDegreeProjection.pick f = none := by
  apply List.find?_eq_none.mpr
  intro v hv low
  have two : (neighbors f v).length ≤ 2 := of_decide_eq_true low
  have six := dense v hv
  omega

private theorem pair_stops {f : CNF Nat} (dense : DegreeFloor 6 f) : LowDegreePair.first f = none := by
  have nil : LowDegreePair.candidates f = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro q hq
    obtain ⟨v,hv,offer⟩ := List.mem_flatMap.mp hq
    have big := dense v hv
    have notThree : (neighbors f v).length ≠ 3 := by omega
    simp [LowDegreePair.offers,notThree] at offer
  simp [LowDegreePair.first,nil]

private theorem no_ports {f : CNF Nat} (dense : DegreeFloor 6 f) {inside : Names} (h : inside ∈ candidates f) :
    asPorts (boundary (localRows f inside) inside) = none := by
  obtain ⟨size,active⟩ := ThreePortEdges.candidate_spec h
  have big := three_name_boundary dense size active
  have no : (boundary (localRows f inside) inside).length ≠ 3 := by omega
  simp [asPorts,no]

theorem structural_stops {f : CNF Nat} (dense : DegreeFloor 6 f) :
    ThreePortEdges.oldStopped f = true ∧ ThreePortEdges.first f = none ∧ ThreePortRelative.first f = none := by
  have absEmpty : ThreePortEdges.proposals f = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro o member
    obtain ⟨i,hi,listed⟩ := List.mem_flatMap.mp member
    simp [ThreePortEdges.offer,no_ports dense hi] at listed
  have relEmpty : ThreePortRelative.proposals f = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro o member
    obtain ⟨i,hi,listed⟩ := List.mem_flatMap.mp member
    simp [ThreePortRelative.offer,no_ports dense hi] at listed
  exact ⟨(ThreePortEdges.oldStopped_iff f).mpr ⟨singleton_stops dense,pair_stops dense⟩,
    by simp [ThreePortEdges.first,absEmpty],by simp [ThreePortRelative.first,relEmpty]⟩

theorem prepared_fixed {f : CNF Nat} (dense : DegreeFloor 6 f) :
    ThreePortEdges.prepare f = f ∧ ThreePortRelative.prepare f = f := by
  obtain ⟨old,abs,rel⟩ := structural_stops dense
  have stepA : ThreePortEdges.step f = f := by
    simp [ThreePortEdges.step,ThreePortEdges.sharedStep,old,abs]
  have stepR : ThreePortRelative.step f = f := by
    simp [ThreePortRelative.step,ThreePortRelative.relativeStep,old,rel]
  exact ⟨Function.iterate_fixed stepA _,Function.iterate_fixed stepR _⟩

theorem linear_normalize {f : CNF Nat} (width : HornPair.LinearThree f) : SingletonScope.normalize f = f := by
  apply SingletonScope.normalize_fixed
  intro r hr
  have shape := width.1 r hr
  apply (Multiset.toFinset_card_eq_card_iff_nodup (m := (r.map Prod.fst : Multiset Nat))).mp
  change (support r).card = (r.map Prod.fst).length
  rw [shape.2,List.length_map,shape.1]

theorem quotient_edges_empty {f : CNF Nat} (width : HornPair.LinearThree f) : BinaryQuotient.edges f = [] := by
  have short : SignedSaturation.smallRows f = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r hr
    have found := List.mem_filter.mp hr
    have small : r.length ≤ 2 := of_decide_eq_true found.2
    have three := (width.1 r found.1).1
    omega
  have no : (CNF.distinctVars ([] : CNF Nat)) = [] := rfl
  simp [BinaryQuotient.edges,BinaryQuotient.background,short,no,
    ProjectionWidth.CommonQuotient.plan,ProjectionWidth.CommonQuotient.active,ProjectionWidth.Component.union]

theorem relative_declines {f : CNF Nat} (linear : HornPair.LinearThree f) (dense : DegreeFloor 6 f)
    (present : f ≠ []) : ThreePortRelative.run f = none := by
  have no : BinaryInterface.widthCheck f = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil f present
    have small := (BinaryInterface.widthCheck_iff f).mp yes r hr
    have three := (linear.1 r hr).1
    omega
  have ⟨abs,rel⟩ := prepared_fixed dense
  simp [ThreePortRelative.run,ThreePortEdges.run,linear_normalize linear,abs,rel,no]

private theorem cube_local_degree : ∀ k : Fin 27, 8 ≤ (neighbors PortedCube.table k.val).length := by
  decide +kernel

theorem cube_pad_degree (f : CNF Nat) : DegreeFloor 8 (PortedCube.pad f) := by
  intro x hx
  obtain ⟨root,rootLive,k,atCube,rfl⟩ := PortedLinearPadding.var_origin PortedCube.template (CNF.mem_distinctVars.mp hx)
  let address := PortedLinearPadding.address 32 root
  have localSize : 8 ≤ (neighbors PortedCube.table k).length :=
    cube_local_degree ⟨k,PortedCube.table_range atCube⟩
  have inject : Function.Injective address := fun _ _ same => Nat.add_left_cancel same
  have unique : ((neighbors PortedCube.table k).map address).Nodup :=
    ((CNF.nodup_distinctVars _).filter _).map inject
  have sub : (neighbors PortedCube.table k).map address ⊆ neighbors (PortedCube.pad f) (address k) := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    obtain ⟨apart,r,hr,atK,atJ⟩ := neighbors_mem.mp hj
    have transport {l : Nat} (used : l ∈ support r) : address l ∈ support (r.relabel address) := by
      rw [SupportBlindReduction.support_relabel]
      exact Finset.mem_image.mpr ⟨_,used,rfl⟩
    exact neighbors_mem.mpr ⟨fun same => apart (inject same),_,PortedLinearPadding.block_mem rootLive hr,
      transport atK,transport atJ⟩
  exact localSize.trans (by simpa using unique.length_le_of_subset sub)

end CanonicalResidual.ThreePortPrimalBarrier
