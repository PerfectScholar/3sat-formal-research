
import ResidualAffineDenialOrbitConditionalOverlap
import ResidualAffineDenialOrbitOrderedOverlapControls

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.ConditionalOverlap.Controls

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open AffineCoverLeaf (Query SAT)
open OrderedOverlap.Controls (pin monochrome)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SmallCoverage (mass)

set_option maxRecDepth 17500
set_option maxHeartbeats 4300000

def agreement (mixed : Bool) : Query :=
  ([],[pin 0 false,pin 1 false,pin 2 false,[⟨[0,1],false⟩,⟨[1,2],mixed⟩]])

def firstThree : List Equations := [pin 0 false,pin 1 false,pin 2 false]

def freeFourth : Query := ([],firstThree ++ [pin 3 false])
def parityFourth : Query := ([],firstThree ++ [[⟨[0,1,2],true⟩]])

def view (q : Query) : List (Option (Nat × Nat × OrderedOverlap.Matrix)) :=
  (List.range q.2.length).map fun j =>
    let p := job q j
    let child := condition p
    if XORSAT.solve child.1 then
      some (p.2.1.length,mass p.2.1.length (p.1,p.2.1),
        OrderedOverlap.matrix child.1 (OrderedOverlap.compileBanks child))
    else none

def stats (q : Query) : Nat × Nat × Option Bool × Option Bool :=
  ((OrderedOverlap.compileBanks q).length,
    (OrderedOverlap.compileBanks (condition (job q (q.2.length-1)))).length,
    OrderedOverlap.run q,run q)

theorem new_answers : SAT OrderedOverlap.Controls.independent ∧ ¬ SAT monochrome ∧ SAT (agreement true) ∧ ¬ SAT (agreement false) := by
  have sat1 : run OrderedOverlap.Controls.independent = some true := by decide +kernel
  have no1 : run monochrome = some false := by decide +kernel
  have sat2 : run (agreement true) = some true := by decide +kernel
  have no2 : run (agreement false) = some false := by decide +kernel
  exact ⟨(run_exact sat1).mp rfl,fun yes => Bool.false_ne_true ((run_exact no1).mpr yes),
    (run_exact sat2).mp rfl,fun yes => Bool.false_ne_true ((run_exact no2).mpr yes)⟩

theorem fourth_views_agree : view freeFourth = view parityFourth := by
  have hit : (view freeFourth == view parityFourth) = true := by decide +kernel
  exact beq_iff_eq.mp hit

theorem freeFourth_sat : SAT freeFourth := by
  refine ⟨fun _ => true,by simp [freeFourth,AffineSystem.Holds],?_⟩
  intro d hd
  simp only [freeFourth,firstThree,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl <;>
    simp [pin,AffineSystem.Holds,AffineEquation.Holds]

theorem parityFourth_unsat : ¬ SAT parityFourth := by
  rintro ⟨a,_,avoid⟩
  have h0 := avoid (pin 0 false) (by simp [parityFourth,firstThree])
  have h1 := avoid (pin 1 false) (by simp [parityFourth,firstThree])
  have h2 := avoid (pin 2 false) (by simp [parityFourth,firstThree])
  have last := avoid [⟨[0,1,2],true⟩] (by simp [parityFourth,firstThree])
  simp [pin,AffineSystem.Holds,AffineEquation.Holds] at h0 h1 h2
  apply last
  simp [AffineSystem.Holds,AffineEquation.Holds,h0,h1,h2]
  decide

theorem no_view_decider :
    ¬ ∃ f : List (Option (Nat × Nat × OrderedOverlap.Matrix)) → Bool, ∀ q : Query, f (view q) = true ↔ SAT q := by
  rintro ⟨f,exactness⟩
  have a := (exactness freeFourth).mpr freeFourth_sat
  exact parityFourth_unsat ((exactness parityFourth).mp (fourth_views_agree ▸ a))

/-- info: [(3, 2, none, some true), (3, 1, none, some false), (4, 1, none, some true), (4, 1, none, some false),
  (4, 3, none, none), (4, 3, none, none)] -/
#guard_msgs in
#eval [OrderedOverlap.Controls.independent,monochrome,agreement true,agreement false,freeFourth,parityFourth].map stats

#print axioms new_answers
#print axioms fourth_views_agree
#print axioms no_view_decider
end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.ConditionalOverlap.Controls
