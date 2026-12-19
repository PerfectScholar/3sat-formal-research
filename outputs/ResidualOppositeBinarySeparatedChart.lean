import ResidualOppositeBinarySeparatedMinimum

/-! Binary implication charts describe mutual signed reachability independently
of the representative chosen by the implementation. -/
namespace CanonicalResidual.OppositeBinaryBalance.Separated

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin
open AffineRows (Eqn Equations)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation
open CanonicalResidual.PinSummary.ExteriorScope
open GuardImplicationTable (Path build)
open Implication (roundTrip compatible representative selected chart equality)

set_option maxRecDepth 8500
set_option maxHeartbeats 2000000

def meet (f : CNF Nat) (x y : Nat) (b : Bool) : Prop :=
  Path f (x,true) (y,b) ∧ Path f (y,b) (x,true)

private theorem meet_bool (f : CNF Nat) (x y : Nat) (b : Bool) :
    roundTrip (build f) x y b = true ↔ meet f x y b :=
  Implication.mutual_paths

private theorem meet_flip {f : CNF Nat} {x y : Nat} {b : Bool} (m : meet f x y b) :
    Path f (x,false) (y,!b) ∧ Path f (y,!b) (x,false) := by
  exact ⟨by simpa [Std.Sat.Literal.negate] using CNF.reach_negate m.2,
    by simpa [Std.Sat.Literal.negate] using CNF.reach_negate m.1⟩

private theorem meet_move {f : CNF Nat} {x y z : Nat} {b : Bool}
    (xy : meet f x y b) (c : Bool) :
    meet f x z c ↔ meet f y z (if b then c else !c) := by
  cases b
  · have crossed : Path f (x,false) (y,true) ∧ Path f (y,true) (x,false) := meet_flip xy
    constructor
    · intro xz
      have out := meet_flip xz
      exact ⟨crossed.2.trans out.1,out.2.trans crossed.1⟩
    · intro yz
      change meet f y z (!c) at yz
      have there := CNF.reach_negate (yz.2.trans crossed.2)
      have back := CNF.reach_negate (crossed.1.trans yz.1)
      exact ⟨by simpa [Std.Sat.Literal.negate] using there,
        by simpa [Std.Sat.Literal.negate] using back⟩
  · exact ⟨fun h => ⟨xy.2.trans h.1,h.2.trans xy.1⟩,
      fun h => ⟨xy.1.trans h.1,h.2.trans xy.2⟩⟩

private theorem meet_truth {f : CNF Nat} {a : Assignment} {x y : Nat} {b : Bool}
    (good : f.eval a = true) (h : meet f x y b) : a x = (a y == b) := by
  have yes : a x = true ↔ a y = b :=
    ⟨CNF.eval_of_reach good h.1,CNF.eval_of_reach good h.2⟩
  apply Bool.eq_iff_iff.mpr
  simpa only [Bool.beq_to_eq] using yes

private theorem meet_unique {f : CNF Nat} (live : f.Satisfiable) {x y : Nat} {b c : Bool}
    (one : meet f x y b) (two : meet f x y c) : b = c := by
  obtain ⟨a,good⟩ := live
  have same := (meet_truth good one).symm.trans (meet_truth good two)
  cases b <;> cases c <;> cases hy : a y <;> simp_all

private theorem meet_representatives {f : CNF Nat} {x y : Nat} {b : Bool} (xy : meet f x y b)
    (ns : List Nat) : representative (build f) ns x = representative (build f) ns y := by
  unfold representative
  congr 1
  funext z
  apply Bool.eq_iff_iff.mpr
  simp only [compatible,Bool.or_eq_true,meet_bool]
  cases b
  · exact ⟨fun h => h.elim (fun h => .inr ((meet_move xy true).mp h))
        (fun h => .inl ((meet_move xy false).mp h)),
      fun h => h.elim (fun h => .inr ((meet_move xy false).mpr h))
        (fun h => .inl ((meet_move xy true).mpr h))⟩
  · exact or_congr (meet_move xy true) (meet_move xy false)

private theorem representative_hit {f : CNF Nat} {x : Nat} (used : x ∈ f.distinctVars) :
    ∃ z, representative (build f) f.distinctVars x = some z := by
  have self : roundTrip (build f) x x true = true := (meet_bool ..).mpr ⟨.refl,.refl⟩
  cases h : representative (build f) f.distinctVars x with
  | none => exact ((List.find?_eq_none.mp h) x used (by simp [compatible,self])).elim
  | some z => exact ⟨z,rfl⟩

private theorem representative_meet {f : CNF Nat} {x z : Nat}
    (hit : representative (build f) f.distinctVars x = some z) :
    meet f x z (roundTrip (build f) x z true) := by
  have test : compatible (build f) x z = true := List.find?_some hit
  rcases Bool.or_eq_true_iff.mp test with pos | neg
  · rw [pos]
    exact (meet_bool ..).mp pos
  · cases pos : roundTrip (build f) x z true
    · exact (meet_bool ..).mp neg
    · exact (meet_bool ..).mp pos

private theorem equality_value (f : CNF Nat) (a : Assignment) (x y : Nat) :
    (equality (build f) x y).Holds a ↔ a x = (a y == roundTrip (build f) x y true) := by
  cases h : roundTrip (build f) x y true <;> cases hx : a x <;> cases hy : a y <;>
    simp [equality,AffineEquation.Holds,h,hx,hy,Bool.add_eq_xor,Bool.zero_eq_false]

def follows (f : CNF Nat) (a : Assignment) : Prop :=
  ∀ x ∈ f.distinctVars, ∀ (y : Nat) (b : Bool), meet f x y b → a x = (a y == b)

theorem chart_exact {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 2) (a : Assignment) :
    (chart (build f) f.distinctVars).Holds a ↔ f.Satisfiable ∧ follows f a := by
  by_cases lives : f.Satisfiable
  · have no : (build f).1 = false := Bool.eq_false_iff.mpr fun clash =>
      (GuardImplicationTable.conflict_exact width).mp clash lives
    have every : (chart (build f) f.distinctVars).Holds a ↔
        ∀ x ∈ f.distinctVars,(selected (build f) f.distinctVars x).Holds a := by
      simp [chart,no,AffineSystem.Holds]
    rw [every]
    refine ⟨fun all => ⟨lives,?_⟩,?_⟩
    · intro x useX y b xy
      have useY : y ∈ f.distinctVars := by
        rcases xy.2.cases_head with eq | ⟨l,first,_⟩
        · have same : y = x := congrArg (fun l : Literal Nat => l.1) eq
          rwa [same]
        · obtain ⟨c,present,inside,_,_⟩ := first
          exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨c,present,(!b),inside⟩)
      obtain ⟨z,atX⟩ := representative_hit useX
      have atY := (meet_representatives xy _).symm.trans atX
      have mX := representative_meet atX
      have mY := representative_meet atY
      let s := roundTrip (build f) x z true
      have bit := meet_unique lives mY ((meet_move xy s).mp mX)
      have vx := (equality_value f a x z).mp (by simpa [selected,atX] using all x useX)
      have vy := (equality_value f a y z).mp (by simpa [selected,atY] using all y useY)
      change a x = (a z == s) at vx
      rw [bit] at vy
      cases b <;> cases s <;> cases vz : a z <;> simp_all
    · rintro ⟨_,followsNow⟩ x useX
      obtain ⟨z,atX⟩ := representative_hit useX
      have good := followsNow x useX z _ (representative_meet atX)
      simpa [selected,atX] using (equality_value f a x z).mpr good
  · have no := (GuardImplicationTable.conflict_exact width).mpr lives
    simp [chart,show (build f).1 = true from no,AffineSystem.Holds,AffineEquation.Holds,
      Bool.zero_eq_false,lives]

theorem learn_exact (f : CNF Nat) (a : Assignment) :
    (Implication.learn f).Holds a ↔ (Implication.binary f).Satisfiable ∧ follows (Implication.binary f) a :=
  chart_exact (Implication.binary_width f) a

theorem learn_board_on {p : Zone} {f : CNF Nat} (scope : bodyOn p f) :
    boardOn p (Implication.learn f) := by
  have localName (n : Nat) (used : n ∈ (Implication.binary f).distinctVars) : p n = true := by
    obtain ⟨r,seen,b,lit⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp used)
    exact scope r (List.mem_filter.mp seen).1 (n,b) lit
  intro e whereSeen n used
  unfold Implication.learn chart at whereSeen
  dsimp only at whereSeen
  split at whereSeen
  · obtain rfl := List.mem_singleton.mp whereSeen
    simp at used
  · obtain ⟨x,usedX,rfl⟩ := List.mem_map.mp whereSeen
    unfold selected at used
    cases hit : representative (build (Implication.binary f)) (Implication.binary f).distinctVars x
    · simp [hit] at used
    · rename_i y
      simp only [hit,Option.elim_some,equality,List.mem_cons,List.not_mem_nil,or_false] at used
      rcases used with rfl | rfl
      · exact localName _ usedX
      · exact localName _ (List.mem_of_find?_eq_some hit)

end CanonicalResidual.OppositeBinaryBalance.Separated
