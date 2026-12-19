import ResidualAffineEmptyThreeOuterProjectionPadding

namespace CanonicalResidual.AffineEmptyThreeEncoding.OuterProjection.Tests

open Cslib.Logic.PL
open ChainMatching.Layout (Arranged)
open FourLiteralReturn.BinaryReturn.UnitSimulation.Resolution.Controls (pigeonhole)

def rename : Nat ↪ Nat := ⟨fun v => if v % 2 = 0 then 5*v+6 else 5*v,by
  intro x y same
  change (if x % 2 = 0 then 5*x+6 else 5*x) = (if y % 2 = 0 then 5*y+6 else 5*y) at same
  by_cases hx : x % 2 = 0 <;> by_cases hy : y % 2 = 0 <;> simp [hx,hy] at same <;> omega⟩

def shuffled (f : CNF Nat) : CNF Nat := ((f.relabel rename).map List.reverse).reverse

theorem shuffled_arranged (f : CNF Nat) : Arranged (shuffled f) (f.relabel rename) := by
  refine ⟨_,List.reverse_perm _,?_⟩
  have each (rs : CNF Nat) : List.Forall₂ List.Perm (rs.map List.reverse) rs := by
    induction rs with
    | nil => exact .nil
    | cons r rs ih => exact .cons (List.reverse_perm r) ih
  exact each _

def repeatedSource : CNF Nat := [[(1,true),(2,true),(3,false)],[(1,true),(2,true),(3,false)]]

theorem duplicate_rows_preserved :
    let raw := shuffled (encode repeatedSource)
    let collapsed := CompanionCollapse.collapse raw
    let restored := OrientedLinkBatch.reduce collapsed
    (raw.length,collapsed.length,(OrientedLinkBatch.selected collapsed).length,restored.length) =
      (6,4,2,2) ∧ restored[0]? = restored[1]? := by
  decide +kernel

theorem large_arranged :
    Arranged (OrientedLinkBatch.reduce (CompanionCollapse.collapse (shuffled (Padding.family 7 6))))
      ((Padding.padded (pigeonhole 7 6)).relabel (sourceName rename)) :=
  pigeonhole_outer_recovery rename 7 6 (shuffled_arranged _)

#eval do
  let g := shuffled (Padding.family 7 6)
  let collapsed := CompanionCollapse.collapse g
  let restored := OrientedLinkBatch.reduce collapsed
  let sizes := (g.length,collapsed.length,(OrientedLinkBatch.proposed collapsed).length,
    (OrientedLinkBatch.selected collapsed).length,restored.length)
  IO.println s!"raw rows, collapsed rows, proposed links, selected links, inner rows: {repr sizes}"
  if sizes != (1050,700,350,350,350) then
    throw (IO.userError "The tested encoding did not recover the expected inner layer.")

end CanonicalResidual.AffineEmptyThreeEncoding.OuterProjection.Tests
