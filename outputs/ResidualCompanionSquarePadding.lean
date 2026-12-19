import ResidualCompanionSquareRecoveryNative
import ResidualAffineEmptyThreePadding
import ResidualChainMatchingLayoutView

namespace CanonicalResidual.CompanionSquare

open Cslib.Logic.PL Cslib.Complexity
open AffineEmptyThreeEncoding

set_option maxHeartbeats 850000
set_option maxRecDepth 18000

/-- The statement uses the provenance of the padded layer only in its proof.
    The executable recovery is the same square test for every raw formula. -/
theorem padded_unit_recovery {f g : CNF Nat} (label : Nat ↪ Nat)
    (view : ChainMatching.Layout.Arranged g ((Padding.padded f).relabel label))
    {l : Literal Nat} (used : [l] ∈ f) :
    [Prod.map label id (visible l)] ∈ contract g := by
  obtain ⟨i,atIndex⟩ := List.mem_iff_getElem?.mp used
  have indexed : ([l],i) ∈ f.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr atIndex
  let z : Literal Nat := Prod.map label id (visible l)
  let x := label (link i)
  let y := label (pad i)
  let query : Query := (z,min x y,max x y)
  have xz : x ≠ z.1 := by
    intro same
    have base : link i = (visible l).1 := label.injective same
    dsimp [link,visible] at base
    omega
  have yz : y ≠ z.1 := by
    intro same
    have base : pad i = (visible l).1 := label.injective same
    dsimp [pad,visible] at base
    omega
  have face (a b : Bool) : [(x,a),(y,b),z] ∈ (Padding.padded f).relabel label := by
    have remains : [(link i,a),(pad i,b),visible l] ∈ Padding.fill ([l],i) := by
      cases a <;> cases b <;> simp [Padding.fill,Padding.fork]
    exact List.mem_map.mpr ⟨_,List.mem_flatMap.mpr ⟨([l],i),indexed,remains⟩,rfl⟩
  have swapFront (a b c : Literal Nat) : [a,b,c].Perm [c,a,b] :=
    (List.Perm.cons a (List.Perm.swap c b [])).trans (List.Perm.swap c a [b])
  have reverseRow (a b c : Literal Nat) : [a,b,c].Perm [c,b,a] := (List.reverse_perm _).symm
  change [query.1] ∈ contract g
  by_cases order : x ≤ y
  · have sorted : query = (z,x,y) := by simp [query,Nat.min_eq_left order,Nat.max_eq_right order]
    rw [sorted]
    apply any_square_keeps_unit (z,x,y) ⟨xz.symm,yz.symm⟩ order
    intro a b
    obtain ⟨r,seen,perm⟩ := ChainMatching.Layout.row_back view (face a b)
    exact ⟨r,seen,perm.trans (swapFront (x,a) (y,b) z)⟩
  · have lower := Nat.le_of_lt (Nat.lt_of_not_ge order)
    have sorted : query = (z,y,x) := by simp [query,Nat.min_eq_right lower,Nat.max_eq_left lower]
    rw [sorted]
    apply any_square_keeps_unit (z,y,x) ⟨yz.symm,xz.symm⟩ lower
    intro a b
    obtain ⟨r,seen,perm⟩ := ChainMatching.Layout.row_back view (face b a)
    exact ⟨r,seen,perm.trans (reverseRow (x,b) (y,a) z)⟩

end CanonicalResidual.CompanionSquare
