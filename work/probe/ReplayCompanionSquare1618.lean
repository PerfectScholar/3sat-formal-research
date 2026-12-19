import ResidualCompanionSquarePadding
import ResidualAffineEmptyThreePaddingPigeonhole

namespace CanonicalResidual.CompanionSquare.Tests

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.AffineEmptyThreeEncoding.Padding
  (family pigeonhole_shape build_satisfiable)
open CanonicalResidual.FourLiteralReturn.BinaryReturn.UnitSimulation.Resolution.Controls (pigeonhole)

set_option maxHeartbeats 400000
set_option maxRecDepth 19000

def square : Query := ((10,true),4,7)

def reversedSquare : CNF Nat := ((corners square).map List.reverse).reverse

def missingCorner : CNF Nat := (corners square).drop 1

def partlyShort : CNF Nat := [[square.1,(4,false)],corner square true false,corner square true true]

theorem reversed_contracts_in_one : contract reversedSquare = [[square.1]] := by decide +kernel

theorem can_use_short_witness : forces partlyShort square = true ∧ contract partlyShort = [[square.1]] := by
  decide +kernel

theorem removing_corner_stops_unit : !forces missingCorner square = true ∧ [square.1] ∉ contract missingCorner := by
  decide +kernel

theorem missing_corner_model : ∃ a, missingCorner.eval a = true ∧ square.1.eval a = false := by
  refine ⟨fun v => v == 4 || v == 7,?_⟩
  decide +kernel

theorem keeps_other_uses_of_pivot :
    contract (reversedSquare ++ [[(4,true),(42,false)]]) = [[(4,true),(42,false)],[square.1]] := by
  decide +kernel

def rename (v : Nat) : Nat := 5*v+2

theorem rename_injective : Function.Injective rename := by
  intro x y same
  dsimp [rename] at same
  omega

def shuffled (m n : Nat) : CNF Nat := (((family m n).relabel rename).map List.reverse).reverse

theorem shuffled_sat (m n : Nat) : (shuffled m n).Satisfiable ↔ (family m n).Satisfiable := by
  have same (a : Nat → Bool) : (shuffled m n).eval a = true ↔ ((family m n).relabel rename).eval a = true := by
    rw [shuffled,CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
    constructor
    · intro on c used
      have mirrored := List.mem_reverse.mpr (List.mem_map_of_mem (f := List.reverse) used)
      simpa only [Clause.eval_eq_true_iff,List.mem_reverse] using on c.reverse mirrored
    · intro on c used
      obtain ⟨r,original,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp used)
      simpa only [Clause.eval_eq_true_iff,List.mem_reverse] using on r original
  exact (exists_congr same).trans (CNF.satisfiable_relabel rename_injective _)

theorem balanced_not_refuted : refutes (shuffled 5 5) = false := by
  have regular : (pigeonhole 5 5).Satisfiable :=
    (CNF.satisfiable_relabel Encodable.encode_injective _).mpr
      (CNF.satisfiable_pigeonholeExt_iff.mpr (by decide))
  have existsModel : (family 5 5).Satisfiable := (build_satisfiable (pigeonhole_shape 5 5)).mpr regular
  exact Bool.eq_false_of_not_eq_true fun rejected => refutes_sound rejected ((shuffled_sat _ _).mpr existsModel)

#eval do
  let raw := shuffled 6 5
  let first := OrientedLinkBatch.reduce (CompanionCollapse.collapse raw)
  let reduced := contract first
  let compressed := collapseForMatching raw
  let demandSize := (ChainMatching.demands compressed).map List.length
  let reject := ChainMatching.reject compressed
  IO.println s!"raw, after outer projection, after squares, chain clauses, demand sizes: {repr
    (raw.length,first.length,reduced.length,compressed.length,demandSize)}"
  if !reject then throw (IO.userError "The recovered chain did not reject the overloaded control.")
  let verdict := solve raw
  let balanced := refutes (shuffled 5 5)
  let canonical := refutes (family 6 5)
  IO.println s!"shuffled overloaded verdict, original rejection, balanced rejection: {repr
    (verdict,canonical,balanced)}"
  if verdict != some false || !canonical || balanced then
    throw (IO.userError "Unexpected verdict on a padded allocation control.")

end CanonicalResidual.CompanionSquare.Tests
