import ResidualAffineEmptyThreeOuterCompanions
import ResidualOrientedLinkMatching

namespace CanonicalResidual.AffineEmptyThreeEncoding.OuterCompanions.Tests

open Cslib.Logic.PL

def source : CNF Nat :=
  [[(0,true),(1,true),(2,false)],[(2,true),(3,true),(4,false)]]

def rename : Nat ↪ Nat := ⟨fun v => 5*v+2,by
  intro x y same
  change 5*x+2 = 5*y+2 at same
  omega⟩

def input : CNF Nat := (((encode source).relabel rename).map List.reverse).reverse

def collapsed : CNF Nat := CompanionCollapse.collapse input

theorem source_shape : source.IsExactThreeDistinct := by
  intro r used
  simp only [source,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl <;> exact Clause.isExactThreeDistinct_iff.mpr
    ⟨_,_,_,rfl,by decide,by decide,by decide⟩

theorem input_arranged : ChainMatching.Layout.Arranged input ((encode source).relabel rename) := by
  refine ⟨_,List.reverse_perm _,?_⟩
  have each (f : CNF Nat) : List.Forall₂ List.Perm (f.map List.reverse) f := by
    induction f with
    | nil => exact .nil
    | cons r rs ih => exact .cons (List.reverse_perm r) ih
  exact each _

theorem exact_companion_collapse :
    input.length = 6 ∧ collapsed.length = 4 ∧
      (collapsed.map List.length).count 2 = 2 ∧ (collapsed.map List.length).count 3 = 2 := by
  decide +kernel

/-- An original variable has the very same signed degree signature as both
private carriers. Its offer shares one premise with each private offer. -/
theorem contested_links_stall :
    (OrientedLinkBatch.proposed collapsed).map Prod.fst = [27,22,7] ∧
      OrientedLinkBatch.selected collapsed = [] ∧
      OrientedLinkBatch.reduce collapsed = collapsed ∧
      (OrientedLinkBatch.Matching.jobs collapsed).length = 2 := by
  decide +kernel

#eval do
  let proposed := (OrientedLinkBatch.proposed collapsed).map Prod.fst
  let selected := (OrientedLinkBatch.selected collapsed).map Prod.fst
  let matched := (OrientedLinkBatch.Matching.jobs collapsed).map Prod.fst
  IO.println s!"raw rows, collapsed rows, proposed links, isolated links, matched links: {repr
    (input.length,collapsed.length,proposed,selected,matched)}"

end CanonicalResidual.AffineEmptyThreeEncoding.OuterCompanions.Tests
