import ResidualColourNeighbourhoodBoundaryNAEParityAlternationNative

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.FanoAttachments

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.NAE.LowOccurrence.JointFixed (atSite home patch padded)

set_option maxRecDepth 19500
set_option maxHeartbeats 4800000

def Adjacent (f : Formula) (x y : Nat) : Prop :=
  ∃ r ∈ f, x ∈ r.map Prod.fst ∧ y ∈ r.map Prod.fst

theorem adjacent_symm {f : Formula} {x y : Nat} (same : Adjacent f x y) : Adjacent f y x := by
  obtain ⟨r,used,a,b⟩ := same
  exact ⟨r,used,b,a⟩

theorem adjacent_live {f : Formula} {x y : Nat} (adjacent : Adjacent f x y) : x ∈ f.vars := by
  obtain ⟨r,used,a,_⟩ := adjacent
  obtain ⟨l,lit,rfl⟩ := List.mem_map.mp a
  exact CNF.mem_vars.mpr ⟨r,used,l.2,lit⟩

theorem adjacent_relabel_iff (f : Formula) {name : Nat → Nat} (inj : Function.Injective name) (x y : Nat) :
    Adjacent (f.relabel name) (name x) (name y) ↔ Adjacent f x y := by
  have read {z : Nat} {r : Row} :
      name z ∈ (r.relabel name).map Prod.fst ↔ z ∈ r.map Prod.fst := by
    rw [JointFixed.names_relabel]
    constructor
    · intro hit
      obtain ⟨v,appear,eq⟩ := List.mem_map.mp hit
      exact inj eq ▸ appear
    · exact List.mem_map_of_mem
  constructor
  · rintro ⟨q,used,a,b⟩
    obtain ⟨r,src,rfl⟩ := List.mem_map.mp used
    exact ⟨r,src,read.mp a,read.mp b⟩
  · rintro ⟨r,used,a,b⟩
    exact ⟨r.relabel name,List.mem_map_of_mem used,read.mpr a,read.mpr b⟩

def part (i : Fin 9) : Fin 3 :=
  if 1 ≤ i.val ∧ i.val ≤ 3 then 0 else if 4 ≤ i.val ∧ i.val ≤ 6 then 1 else 2

private theorem different_parts : ∀ i j : Fin 9, i ≠ j →
    Adjacent JointFixed.pattern i.val j.val → part i ≠ part j := by
  unfold Adjacent JointFixed.pattern part
  decide +kernel

private theorem only_three_parts : ∀ a b c d : Fin 3,
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → False := by
  intro a b c d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

theorem patch_no_four_clique (x : Nat) (loc : Fin 4 → Fin 9) (inj : Function.Injective loc)
    (allPairs : ∀ i j, i ≠ j → Adjacent (patch x) (atSite x (loc i).val) (atSite x (loc j).val)) : False := by
  have different {i j : Fin 4} (apart : i ≠ j) : part (loc i) ≠ part (loc j) :=
    different_parts _ _ (fun equal => apart (inj equal))
      ((adjacent_relabel_iff _ (JointFixed.indices_left x) _ _).mp (allPairs i j apart))
  exact only_three_parts _ _ _ _ (different (by decide : (0 : Fin 4) ≠ 1))
    (different (by decide : (0 : Fin 4) ≠ 2)) (different (by decide : (0 : Fin 4) ≠ 3))
    (different (by decide : (1 : Fin 4) ≠ 2)) (different (by decide : (1 : Fin 4) ≠ 3))
    (different (by decide : (2 : Fin 4) ≠ 3))

private theorem adjacent_private {f : Formula} {x y : Nat} {i : Fin 9}
    (live : x ∈ f.distinctVars) (private' : i.val ≠ 0)
    (adjacent : Adjacent (padded f) (atSite x i.val) y) :
    Adjacent (patch x) (atSite x i.val) y := by
  obtain ⟨r,present,first,second⟩ := adjacent
  have hit : r ∈ hitRows (padded f) (atSite x i.val) :=
    mem_hitRows.mpr ⟨present,List.contains_iff_mem.mpr first⟩
  rw [JointFixed.private_hit live private'] at hit
  exact ⟨r,(mem_hitRows.mp hit).1,first,second⟩

theorem four_clique_only_roots {f : Formula} {v : Fin 4 → Nat}
    (injective : Function.Injective v) (allPairs : ∀ i j, i ≠ j → Adjacent (padded f) (v i) (v j)) :
    ∀ i, ∃ x ∈ f.distinctVars, v i = home x := by
  classical
  have live (i : Fin 4) : v i ∈ (padded f).vars := by
    by_cases same : i = 0
    · subst i
      exact adjacent_live (allPairs 0 1 (by decide))
    · exact adjacent_live (allPairs i 0 same)
  intro start
  obtain ⟨x,old,k,first⟩ := JointFixed.padded_name_site (live start)
  by_cases root : k.val = 0
  · exact ⟨x,old,by simpa [root,home] using first⟩
  · exfalso
    have there (i : Fin 4) : ∃ j : Fin 9, v i = atSite x j.val := by
      by_cases same : start = i
      · exact ⟨k,same ▸ first⟩
      · have adj := allPairs start i same
        rw [first] at adj
        obtain ⟨r,listed,_,name⟩ := adjacent_private old root adj
        obtain ⟨j,small,eq⟩ := JointFixed.patch_owns_name listed name
        exact ⟨⟨j,small⟩,eq⟩
    let whereAt (i : Fin 4) : Fin 9 := Classical.choose (there i)
    have eq (i : Fin 4) : v i = atSite x (whereAt i).val := Classical.choose_spec (there i)
    have who : Function.Injective whereAt :=
      fun i j same => injective ((eq i).trans ((congrArg (fun l : Fin 9 => atSite x l.val) same).trans (eq j).symm))
    apply patch_no_four_clique x whereAt who
    intro i j apart
    have adj := allPairs i j apart
    rw [eq i,eq j] at adj
    by_cases iPrivate : (whereAt i).val ≠ 0
    · exact adjacent_private old iPrivate adj
    · have jPrivate : (whereAt j).val ≠ 0 := by
        intro same
        exact apart (who (Fin.ext ((Classical.not_not.mp iPrivate).trans same.symm)))
      exact adjacent_symm (adjacent_private old jPrivate (adjacent_symm adj))

theorem row_with_two_roots {f : Formula} {r : Row} {x y : Nat}
    (listed : r ∈ padded f) (different : x ≠ y)
    (a : home x ∈ r.map Prod.fst) (b : home y ∈ r.map Prod.fst) :
    r ∈ f.relabel home := by
  rcases List.mem_append.mp listed with original | added
  · exact original
  · obtain ⟨z,_,found⟩ := List.mem_flatMap.mp added
    obtain ⟨i,hib,eqI⟩ := JointFixed.patch_owns_name found a
    obtain ⟨j,hjb,eqJ⟩ := JointFixed.patch_owns_name found b
    exact (different ((JointFixed.sites_disjoint (by decide : 0 < 9) hib eqI).1.trans
      (JointFixed.sites_disjoint (by decide : 0 < 9) hjb eqJ).1.symm)).elim

theorem root_has_private_row {f : Formula} {x : Nat} (live : x ∈ f.distinctVars) :
    ∃ r ∈ padded f, home x ∈ r.map Prod.fst ∧ atSite x 1 ∈ r.map Prod.fst := by
  let r : Row := [(1,true),(4,true),(0,true)]
  have known : r ∈ JointFixed.pattern := by simp [r,JointFixed.pattern]
  have image : r.relabel (atSite x) ∈ patch x := List.mem_map_of_mem known
  refine ⟨r.relabel (atSite x),List.mem_append_right _ (List.mem_flatMap.mpr ⟨x,live,image⟩),?_⟩
  rw [JointFixed.names_relabel]
  exact ⟨List.mem_map_of_mem (by simp [r]),List.mem_map_of_mem (by simp [r])⟩

#print axioms adjacent_relabel_iff
#print axioms patch_no_four_clique
#print axioms four_clique_only_roots
#print axioms row_with_two_roots
#print axioms root_has_private_row

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.FanoAttachments
