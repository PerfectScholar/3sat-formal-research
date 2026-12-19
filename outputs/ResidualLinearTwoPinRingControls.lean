import ResidualLinearTwoPinRingNative

namespace CanonicalResidual.LinearTwoPinMinimum.Ring.Controls

open Cslib.Logic.PL DistinctSupports

set_option maxRecDepth 13000
set_option maxHeartbeats 4800000

def tail (flipped : Bool) : CNF Nat :=
  [[(2,true),(4,true),(6,true)],[(3,flipped),(5,false),(7,false)]]

def fixture (flipped : Bool) : CNF Nat :=
  [[(0,true),(2,false),(3,true)],[(1,true),(3,false),(4,true)],
   [(0,true),(4,false),(5,true)],[(1,true),(5,false),(6,true)],
   [(0,true),(6,false),(7,true)],[(1,true),(7,false),(2,true)]] ++ tail flipped

def pins : Clause Nat := twoPins 0 1 false false

private def shapeCheck (f : CNF Nat) : Bool :=
  (f.all fun r => decide (r.length = 3 ∧ (support r).card = 3)) &&
  (f.all fun r => f.all fun s => decide (r = s ∨ ((support r) ∩ (support s)).card ≤ 1))

theorem fixtures_linear (flipped : Bool) : HornPair.LinearThree (fixture flipped) := by
  have checked : shapeCheck (fixture flipped) = true := by cases flipped <;> decide +kernel
  obtain ⟨widths,overlap⟩ := Bool.and_eq_true_iff.mp checked
  exact ⟨fun r hr => of_decide_eq_true (List.all_eq_true.mp widths r hr),fun r hr s hs apart =>
    (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp overlap r hr) s hs)).resolve_left apart⟩

theorem same_unsigned : (fixture true).map (List.map Prod.fst) = (fixture false).map (List.map Prod.fst) := rfl

theorem fixture_pins (flipped : Bool) : (fixture flipped).restrictList pins = ring 6 ++ tail flipped := by
  cases flipped <;> decide +kernel

theorem no_units (flipped : Bool) : SevenDiagrams.hasUnit (fixture flipped,pins) = false := by
  cases flipped <;> decide +kernel

private theorem tail_local (flipped : Bool) : Local 6 (tail flipped) := by
  intro v used
  simp [tail,CNF.vars] at used
  · rcases used with h | h | h | h | h | h <;> subst v <;> first
    | exact ⟨0,by decide,rfl⟩
    | exact ⟨1,by decide,rfl⟩
    | exact ⟨2,by decide,rfl⟩
    | exact ⟨3,by decide,rfl⟩
    | exact ⟨4,by decide,rfl⟩
    | exact ⟨5,by decide,rfl⟩

theorem paired_solve (flipped : Bool) : solvePinned (fixture flipped,pins) = some flipped := by
  obtain ⟨b,result⟩ := compact_ring_total (n := 6) (by decide) (tail_local flipped)
  have answered : solvePinned (fixture flipped,pins) = some b := by
    simpa only [solvePinned,fixture_pins] using result
  have phase : (∃ x : Bool, (tail flipped).eval (fun _ => x) = true) ↔ flipped = true := by
    cases flipped <;> decide +kernel
  have key : b = flipped := Bool.eq_iff_iff.mpr
    ((solvePinned_exact answered).trans (by rw [fixture_pins]; exact (ring_join_sat (tail_local flipped)).trans phase))
  simpa only [key] using answered

theorem original_has_model : (fixture false).Satisfiable :=
  ⟨fun v => v == 0 || v == 1 || v == 2,by decide +kernel⟩

theorem original_pins_impossible : ¬ (fixture false |>.restrictList pins).Satisfiable := by
  exact fun model => Bool.false_ne_true ((solvePinned_exact (paired_solve false)).mpr model)

theorem original_entails (a : Nat → Bool) (model : (fixture false).eval a = true) : a 0 = true ∨ a 1 = true := by
  by_contra rejected
  push Not at rejected
  have h0 := Bool.eq_false_iff.mpr rejected.1
  have h1 := Bool.eq_false_iff.mpr rejected.2
  apply original_pins_impossible
  apply (CNF.satisfiable_restrictList_iff _ (by decide +kernel : (pins.map Prod.fst).Nodup)).mpr
  exact ⟨a,fun l used => by
    simp only [pins,twoPins,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with same | same <;> subst l <;> assumption,model⟩

theorem flipped_model_under_pins : ∃ a : Nat → Bool, (fixture true).eval a = true ∧ a 0 = false ∧ a 1 = false :=
  ⟨fun v => decide (2 ≤ v),by decide +kernel⟩

theorem binary_background_open (flipped : Bool) :
    (SemanticSupport.SignedSaturation.smallRows ((fixture flipped).restrictList pins)).Satisfiable := by
  have same : SemanticSupport.SignedSaturation.smallRows ((fixture flipped).restrictList pins) = ring 6 := by
    cases flipped <;> decide +kernel
  rw [same]
  exact ⟨fun _ => false,ring_constant 6 false⟩

theorem all_seven_subsets_open {g : CNF Nat} (small : g ⊆ fixture false) (few : g.length ≤ 7) :
    (g.restrictList pins).Satisfiable :=
  SevenDiagrams.skip_seven_sources (fixtures_linear false) small few 0 1 false false (no_units false)

def unitFreeSizes : Set Nat := {k | ∃ f : CNF Nat, f.length = k ∧ HornPair.LinearThree f ∧ f.Satisfiable ∧
  ∃ (u v : Nat) (a b : Bool), u ≠ v ∧ SevenDiagrams.hasUnit (f,twoPins u v a b) = false ∧
    ¬ (f.restrictList (twoPins u v a b)).Satisfiable}

theorem eight_is_minimum : IsLeast unitFreeSizes 8 := by
  constructor
  · exact ⟨fixture false,rfl,fixtures_linear false,original_has_model,
      0,1,false,false,by decide,no_units false,original_pins_impossible⟩
  · rintro _ ⟨f,rfl,linear,_,u,v,a,b,_,noUnit,impossible⟩
    by_contra fewer
    exact impossible (SevenDiagrams.skip_seven_sources linear (fun _ h => h) (by omega) u v a b noUnit)

end CanonicalResidual.LinearTwoPinMinimum.Ring.Controls
