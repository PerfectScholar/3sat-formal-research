import ResidualBinaryJoinedDeniedStarsEntry
import ResidualLinearTwoPinBinaryFrame

namespace CanonicalResidual.BinaryJoinedDeniedStars

open Cslib.Logic.PL Cslib.Complexity
open BinaryHeadBundles (Head order)
open DistinctSupports (support)
open LinearTwoPinMinimum (twoPins)

set_option maxRecDepth 19500
set_option maxHeartbeats 1900000

theorem linear_refuses_false {f : Rows} (shape : HornPair.LinearThree f) {h : Head}
    (separate : h.1.1 ≠ h.2.1) : refuses (gather f) h = false := by
  have width : ∀ r ∈ f,r.length ≤ 3 := fun r hr => le_of_eq (shape.1 r hr).1
  rw [refusals_agree width separate]
  have checks := LinearTwoPinMinimum.BinaryFrame.two_pin_check shape h.1.1 h.2.1 (!h.1.2) (!h.2.2)
  change TwoSAT.solve (shortAt f h) = true at checks
  simp [checks]

theorem linear_sweep_fixed {f : Rows} (shape : HornPair.LinearThree f) : sweep f = f := by
  have ordering (x y : Lit) (separate : x.1 ≠ y.1) : (order x y).1.1 ≠ (order x y).2.1 := by
    unfold order
    split
    · exact separate
    · exact separate.symm
  have off (x y : Lit) (separate : x.1 ≠ y.1) : (disallowed f).contains (order x y) = false := by
    apply Bool.eq_false_of_not_eq_true
    intro used
    have yes := (List.mem_filter.mp (List.contains_iff_mem.mp used)).2
    exact Bool.false_ne_true ((linear_refuses_false shape (ordering x y separate)).symm.trans yes)
  unfold sweep
  conv_rhs => rw [← List.map_id f]
  apply List.map_congr_left
  intro r hr
  rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,rest⟩⟩⟩⟩
  all_goals try rfl
  have full := (shape.1 _ hr).2
  have distinct : ([x,y,z].map Prod.fst).Nodup :=
    Twin.BinaryConsequences.nodup_of_full_card (by exact full)
  have names : x.1 ≠ y.1 ∧ x.1 ≠ z.1 ∧ y.1 ≠ z.1 := by
    simpa [and_assoc] using distinct
  simp only [id,shorten,off _ _ names.1,off _ _ names.2.1,off _ _ names.2.2,Bool.false_eq_true,ite_false]

#print axioms linear_refuses_false
#print axioms linear_sweep_fixed

end CanonicalResidual.BinaryJoinedDeniedStars
