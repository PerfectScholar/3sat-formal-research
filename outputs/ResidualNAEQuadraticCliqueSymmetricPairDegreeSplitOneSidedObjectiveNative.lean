import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitOneSidedObjective

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.OneSidedObjective

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1900000
attribute [local irreducible] ComputableInPolyTime

abbrev LocalInput := Int × (Int × List Int)

def coefficientAt (xs : List Int) (i : Nat) : Int := xs.getD i 0

def chargeRadius (xs : List Int) : Int := ((xs.map Int.natAbs).sum : Int)

def check (p : LocalInput) : Bool :=
  decide (chargeRadius p.2.2 ≤ p.1) &&
    decide (p.2.1+p.1+chargeRadius p.2.2 ≤ 0)

private theorem coefficient_list (xs : List Int) :
    (List.range xs.length).map (coefficientAt xs) = xs := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    rw [List.getElem_map,List.getElem_range]
    exact List.getD_eq_getElem _ _ hi'

theorem charge_radius_exact (xs : List Int) :
    radius (Finset.range xs.length) (coefficientAt xs) = chargeRadius xs := by
  have h := List.sum_toFinset (fun i => |coefficientAt xs i|) (List.nodup_range (n := xs.length))
  rw [List.toFinset_range] at h
  have eq : (List.range xs.length).map (fun i => |coefficientAt xs i|) = xs.map (fun c => |c|) := by
    have same := congrArg (List.map fun c : Int => |c|) (coefficient_list xs)
    simpa only [List.map_map,Function.comp_def] using same
  rw [eq] at h
  unfold radius chargeRadius
  rw [Nat.cast_list_sum,List.map_map]
  simpa only [Function.comp_def,Int.natCast_natAbs] using h

theorem check_exact (p : LocalInput) :
    check p = true ↔ LocalSafe p.1 p.2.1 (Finset.range p.2.2.length) (coefficientAt p.2.2) := by
  rw [local_safe_iff,charge_radius_exact]
  simp [check]

abbrev encLocalInput := encPair encIntBin (encPair encIntBin (encList encIntBin))

theorem check_poly : ComputableInPolyTime check encLocalInput encBool := by
  let I := encIntBin
  let Is := encList I
  let E := encPair I Is
  let diag := fst I E
  let pair := (snd I E).fst'
  let coeff := (snd I E).snd'
  let sum := intBin_natCast.comp (binary_sum.comp ((map intBin_natAbs).comp coeff))
  let lower := intBin_le' sum diag
  let higher := intBin_le' (intBin_add' (intBin_add' pair diag) sum) (const 0)
  exact bool_and' lower higher

theorem local_controls :
    check (2,-3,[1]) = true ∧ check (2,-3,[1,1]) = false ∧
    check (1,-3,[2]) = false ∧ check (2,-2,[1]) = false := by decide

#print axioms check_exact
#print axioms check_poly
#print axioms local_controls

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.OneSidedObjective
