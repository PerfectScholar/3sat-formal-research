import ResidualPhaseDisjointTailsLower
import ResidualWideClauseCount
import ResidualPhaseBinarySubstitution

namespace CanonicalResidual.ProjectionWidth.DisjointTails

open Cslib.Logic.PL
open WideAuxiliary (ExtendsBy)
open WideAuxiliary.CriticalCore (outer)

structure Paired {I J : Type} (left : I → Finset Nat) (right : J → Finset Nat) : Prop where
  leftSize : ∀ i, (left i).card = 2
  rightSize : ∀ j, (right j).card = 2
  leftApart : ∀ i i', i ≠ i' → Disjoint (left i) (left i')
  rightApart : ∀ j j', j ≠ j' → Disjoint (right j) (right j')
  apart : ∀ i j, Disjoint (left i) (right j)

def Represents {I J : Type} (f : CNF Nat) (aux : Finset Nat)
    (left : I → Finset Nat) (right : J → Finset Nat) : Prop :=
  ∀ a, ExtendsBy f aux a ↔ Holds left a ∨ Holds right a

noncomputable def sideLiterals {I : Type} [Fintype I] (tails : I → Finset Nat) : Clause Nat :=
  Finset.univ.toList.flatMap fun i => (tails i).toList.map (·,true)

noncomputable def interface {I J : Type} [Fintype I] [Fintype J]
    (left : I → Finset Nat) (right : J → Finset Nat) : Clause Nat := sideLiterals left ++ sideLiterals right

theorem side_member {I : Type} [Fintype I] {tails : I → Finset Nat} {l : Literal Nat} :
    l ∈ sideLiterals tails ↔ l.2 = true ∧ ∃ i, l.1 ∈ tails i := by
  rcases l with ⟨v,b⟩
  simp only [sideLiterals,List.mem_flatMap,Finset.mem_toList,Finset.mem_univ,List.mem_map,Prod.mk.injEq,true_and]
  constructor
  · rintro ⟨i,w,hw,rfl,rfl⟩
    exact ⟨rfl,i,hw⟩
  · rintro ⟨rfl,i,seen⟩
    exact ⟨i,v,seen,rfl,rfl⟩

private theorem side_nodup {I : Type} [Fintype I] {tails : I → Finset Nat}
    (apart : ∀ i j, i ≠ j → Disjoint (tails i) (tails j)) : (sideLiterals tails).Nodup := by
  classical
  apply List.nodup_flatMap.mpr
  refine ⟨fun i _ => Finset.nodup_toList (tails i) |>.map (fun _ _ h => congrArg Prod.fst h),?_⟩
  apply (Finset.nodup_toList (Finset.univ : Finset I)).imp
  intro i j different
  apply List.disjoint_left.mpr
  intro l first second
  obtain ⟨v,hv,eq⟩ := List.mem_map.mp first
  obtain ⟨w,hw,same⟩ := List.mem_map.mp second
  have vw : v = w := congrArg Prod.fst (eq.trans same.symm)
  exact Finset.disjoint_left.mp (apart i j different) (Finset.mem_toList.mp hv) (vw.symm ▸ Finset.mem_toList.mp hw)

theorem interface_nodup {I J : Type} [Fintype I] [Fintype J] {left : I → Finset Nat} {right : J → Finset Nat}
    (shape : Paired left right) : (interface left right).Nodup := by
  refine List.nodup_append.mpr ⟨side_nodup shape.leftApart,side_nodup shape.rightApart,?_⟩
  intro l first _ second eq
  obtain ⟨_,i,hi⟩ := side_member.mp first
  obtain ⟨_,j,hj⟩ := side_member.mp second
  exact Finset.disjoint_left.mp (shape.apart i j) hi (eq.symm ▸ hj)

private theorem side_length {I : Type} [Fintype I] {tails : I → Finset Nat}
    (size : ∀ i, (tails i).card = 2) : (sideLiterals tails).length = 2 * Fintype.card I := by
  simp only [sideLiterals,List.length_flatMap,List.length_map,Finset.length_toList,size,List.map_const',
    List.sum_replicate,Nat.nsmul_eq_mul,Finset.card_univ]
  exact Nat.mul_comm _ _

theorem interface_length {I J : Type} [Fintype I] [Fintype J] {left : I → Finset Nat} {right : J → Finset Nat}
    (shape : Paired left right) : (interface left right).length = 2 * (Fintype.card I + Fintype.card J) := by
  simp only [interface,List.length_append,side_length shape.leftSize,side_length shape.rightSize,Nat.mul_add]

private theorem repaired_pair {I J : Type} {left : I → Finset Nat} {right : J → Finset Nat} (shape : Paired left right)
    {i : I} {j : J} {v : Nat} (hit : v ∈ left i ∪ right j) :
    Holds left (Function.update (reject (left i ∪ right j)) v true) ∨
      Holds right (Function.update (reject (left i ∪ right j)) v true) :=
  reject_repaired (fun i => Finset.card_pos.mp (by rw [shape.leftSize i]; decide))
    (fun j => Finset.card_pos.mp (by rw [shape.rightSize j]; decide)) shape.leftApart shape.rightApart shape.apart hit

private theorem pair_no_capture {I J : Type} {left : I → Finset Nat} {right : J → Finset Nat}
    (shape : Paired left right) {f : CNF Nat} {aux : Finset Nat} (exactRep : Represents f aux left right)
    {i : I} {j : J} {v : Nat} (hit : v ∈ left i ∪ right j) : v ∉ aux := by
  intro hidden
  obtain ⟨b,same,model⟩ := (exactRep _).mpr (repaired_pair shape hit)
  have away (n : Nat) (outside : n ∉ aux) : n ≠ v := by
    intro eq
    subst n
    exact outside hidden
  have old : ExtendsBy f aux (reject (left i ∪ right j)) := ⟨b,fun n outside =>
    (same n outside).trans (Function.update_of_ne (away n outside) ..),model⟩
  exact reject_misses left right i j ((exactRep _).mp old)

private theorem in_cross_pair {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    {left : I → Finset Nat} {right : J → Finset Nat} {l : Literal Nat} (seen : l ∈ interface left right) :
    l.2 = true ∧ ∃ i j, l.1 ∈ left i ∪ right j := by
  rcases List.mem_append.mp seen with first | second
  · obtain ⟨sign,i,hi⟩ := side_member.mp first
    obtain ⟨j⟩ := ‹Nonempty J›
    exact ⟨sign,i,j,Finset.mem_union_left _ hi⟩
  · obtain ⟨sign,j,hj⟩ := side_member.mp second
    obtain ⟨i⟩ := ‹Nonempty I›
    exact ⟨sign,i,j,Finset.mem_union_right _ hj⟩

theorem interface_no_capture {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    {left : I → Finset Nat} {right : J → Finset Nat} (shape : Paired left right)
    {f : CNF Nat} {aux : Finset Nat} (exactRep : Represents f aux left right) {l : Literal Nat}
    (seen : l ∈ interface left right) : l.1 ∉ aux := by
  obtain ⟨_,i,j,hit⟩ := in_cross_pair seen
  exact pair_no_capture shape exactRep hit

def auxiliaryRows (f : CNF Nat) (aux : Finset Nat) : CNF Nat :=
  f.filter fun r => r.any fun l => decide (l.1 ∈ aux)

theorem auxiliaryRows_spec {f : CNF Nat} {aux : Finset Nat} {r : Clause Nat} :
    r ∈ auxiliaryRows f aux ↔ r ∈ f ∧ ∃ l ∈ r, l.1 ∈ aux := by
  simp only [auxiliaryRows,List.mem_filter,List.any_eq_true,decide_eq_true_eq]

private theorem crossing_charged {I J : Type} {left : I → Finset Nat} {right : J → Finset Nat}
    (shape : Paired left right) {f : CNF Nat} {aux : Finset Nat} (exactRep : Represents f aux left right)
    (wide : ∀ r ∈ f, r.length ≤ 3) {i : I} {j : J} {v : Nat} (hit : v ∈ left i ∪ right j) :
    ∃ r ∈ auxiliaryRows f aux, (v,true) ∈ r := by
  classical
  let zero := reject (left i ∪ right j)
  obtain ⟨good,agreesGood,model⟩ := (exactRep _).mpr (repaired_pair shape hit)
  let bad := Function.update good v false
  have agreesBad (n : Nat) (outside : n ∉ aux) : bad n = zero n := by
    by_cases same : n = v
    · subst n
      simp [bad,zero,reject,hit]
    · exact (Function.update_of_ne same ..).trans ((agreesGood n outside).trans (Function.update_of_ne same ..))
  have misses : f.eval bad ≠ true := fun yes => reject_misses left right i j ((exactRep zero).mp ⟨bad,agreesBad,yes⟩)
  obtain ⟨r,failure⟩ := not_forall.mp (mt (CNF.eval_eq_true_iff bad f).mpr misses)
  obtain ⟨used,rejects⟩ := not_imp.mp failure
  have fail : r.eval bad = false := Bool.eq_false_iff.mpr rejects
  have carries : (v,true) ∈ r := by
    have lit := BinaryBasis.required_literal fail ((CNF.eval_eq_true_iff ..).mp model r used)
      (fun n other => (Function.update_of_ne other ..).symm)
    simpa [bad] using lit
  refine ⟨r,auxiliaryRows_spec.mpr ⟨used,?_⟩,carries⟩
  by_contra noAux
  have external (l : Literal Nat) (inRow : l ∈ r) : l.1 ∉ aux := fun internal => noAux ⟨l,inRow,internal⟩
  have zeroFalse : r.eval zero = false :=
    (SharedRelay.clause_agrees (fun l used => agreesBad l.1 (external l used))).symm.trans fail
  have each (w : Nat) (hw : w ∈ left i ∪ right j) : (w,true) ∈ r := by
    let repair := Function.update zero w true
    obtain ⟨witness,agrees,yes⟩ := (exactRep repair).mpr (repaired_pair shape hw)
    have rowModel : r.eval repair = true :=
      (SharedRelay.clause_agrees (fun l used => agrees l.1 (external l used))).symm.trans
        ((CNF.eval_eq_true_iff ..).mp yes r used)
    have literal := BinaryBasis.required_literal zeroFalse rowModel (fun n neq => Function.update_of_ne neq ..)
    simpa [zero,reject,hw] using literal
  have sub : left i ∪ right j ⊆ (r.map Prod.fst).toFinset :=
    fun w hw => List.mem_toFinset.mpr (List.mem_map_of_mem (f := Prod.fst) (each w hw))
  have bound := (Finset.card_le_card sub).trans (List.toFinset_card_le (r.map Prod.fst))
  rw [Finset.card_union_of_disjoint (shape.apart i j),shape.leftSize,shape.rightSize,List.length_map] at bound
  have cap := wide r used
  omega

def chargedExterior (f : CNF Nat) (aux : Finset Nat) : Clause Nat :=
  ((auxiliaryRows f aux).map (outer aux)).flatten

theorem interface_charged {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    {left : I → Finset Nat} {right : J → Finset Nat} (shape : Paired left right)
    {f : CNF Nat} {aux : Finset Nat} (exactRep : Represents f aux left right)
    (wide : ∀ r ∈ f, r.length ≤ 3) : interface left right ⊆ chargedExterior f aux := by
  intro l seen
  obtain ⟨sign,i,j,hit⟩ := in_cross_pair seen
  obtain ⟨r,hr,hl⟩ := crossing_charged shape exactRep wide hit
  have eq : (l.1,true) = l := Prod.ext rfl sign.symm
  have ext : l ∈ outer aux r := List.mem_filter.mpr ⟨eq ▸ hl,decide_eq_true (pair_no_capture shape exactRep hit)⟩
  exact List.mem_flatten.mpr ⟨outer aux r,List.mem_map_of_mem hr,ext⟩

theorem outer_slots {f : CNF Nat} {aux : Finset Nat} {r : Clause Nat} (wide : ∀ s ∈ f, s.length ≤ 3)
    (charged : r ∈ auxiliaryRows f aux) : (outer aux r).length ≤ 2 := by
  obtain ⟨used,l,hl,inside⟩ := auxiliaryRows_spec.mp charged
  have positive : 0 < (WideAuxiliary.CriticalCore.inner aux r).length := List.length_pos_of_mem
    (List.mem_filter.mpr ⟨hl,decide_eq_true inside⟩ : l ∈ WideAuxiliary.CriticalCore.inner aux r)
  have partition := (List.filter_append_perm (fun l : Literal Nat => decide (l.1 ∈ aux)) r).length_eq
  have total : (WideAuxiliary.CriticalCore.inner aux r).length + (outer aux r).length = r.length := by
    simpa only [List.length_append,WideAuxiliary.CriticalCore.inner,outer,decide_not] using partition
  have bound := wide r used
  omega

theorem charged_capacity (f : CNF Nat) (aux : Finset Nat) (wide : ∀ r ∈ f, r.length ≤ 3) :
    (chargedExterior f aux).length ≤ 2 * (auxiliaryRows f aux).length := by
  have bound (rs : CNF Nat) (safe : ∀ r ∈ rs, (outer aux r).length ≤ 2) :
      (rs.map (outer aux)).flatten.length ≤ 2 * rs.length := by
    induction rs with
    | nil => simp
    | cons r rs ih =>
      have head := safe r List.mem_cons_self
      have tail := ih (fun s hs => safe s (List.mem_cons_of_mem _ hs))
      simp only [List.map_cons,List.flatten_cons,List.length_append,List.length_cons]
      omega
  exact bound _ (fun _ hr => outer_slots wide hr)

theorem auxiliary_rows_lower {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    {left : I → Finset Nat} {right : J → Finset Nat} (shape : Paired left right)
    {f : CNF Nat} {aux : Finset Nat} (exactRep : Represents f aux left right) (wide : ∀ r ∈ f, r.length ≤ 3) :
    Fintype.card I + Fintype.card J ≤ (auxiliaryRows f aux).length := by
  have size := ((interface_nodup shape).length_le_of_subset (interface_charged shape exactRep wide)).trans
    (charged_capacity _ _ wide)
  rw [interface_length shape] at size
  omega

theorem guarded_count_optimal {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    {left : I → Finset Nat} {right : J → Finset Nat} (shape : Paired left right) (z : Nat)
    {f : CNF Nat} {aux : Finset Nat} (exactRep : Represents f aux left right) (wide : ∀ r ∈ f, r.length ≤ 3) :
    (guarded z left right).length ≤ f.length := by
  rw [guarded_count]
  exact (auxiliary_rows_lower shape exactRep wide).trans List.filter_sublist.length_le

end CanonicalResidual.ProjectionWidth.DisjointTails

#print axioms CanonicalResidual.ProjectionWidth.DisjointTails.interface_charged
#print axioms CanonicalResidual.ProjectionWidth.DisjointTails.guarded_count_optimal
