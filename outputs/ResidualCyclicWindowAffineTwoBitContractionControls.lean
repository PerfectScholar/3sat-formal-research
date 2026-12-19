import ResidualCyclicWindowAffineTwoBitContractionSolver
import ResidualTernaryAuxiliaryLower

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.TwoBitContraction.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open CanonicalResidual.TernaryMixedRelation.Auxiliary (addThree affine_closed)
open Pair (Word)

set_option maxHeartbeats 6200000
set_option maxRecDepth 17000

def leaf : List Nat := [2,3,4]
def core : List Nat := [0,1]

def chain : CNF Nat := [[(2,true),(3,true)],[(3,false),(4,true)]]
def exterior (bad : Bool) : CNF Nat :=
  [[(0,false),(1,true)],[(0,true),(1,false)],[(0,!bad),(1,!bad)]]
def linked (bad : Bool) : State := ([⟨[0,2],false⟩,⟨[1,4],false⟩],exterior bad ++ chain)

theorem two_initial_cuts (bad : Bool) :
    (CutStream.cutRows (linked bad).1 leaf).length = 2 ∧
    (CutStream.cutRows (linked bad).1 core).length = 2 := by
  cases bad <;> decide +kernel

theorem chain_has_three_words (bad : Bool) :
    ((CutStream.axes (linked bad).1 leaf).bind fun p => complete (replies 0 (linked bad) leaf p)) =
    some (false,true,true,true) := by
  cases bad <;> decide +kernel

theorem emits_only_exterior_clause (bad : Bool) :
    ((offer 0 (linked bad) leaf).map Prod.snd) =
      some (exterior bad ++ [[(1,true),(0,true)]]) ∨
    ((offer 0 (linked bad) leaf).map Prod.snd) =
      some (exterior bad ++ [[(0,true),(1,true)]]) := by
  cases bad <;> decide +kernel

theorem prior_unknown (bad : Bool) : LeafContraction.solveResidual 0 (linked bad) = none := by
  cases bad <;> decide +kernel

theorem new_decision (bad : Bool) : solveResidual 0 (linked bad) = some (!bad) := by
  cases bad <;> decide +kernel

def widerRim : State :=
  ([⟨[0,2,5],false⟩,⟨[1,4],false⟩],exterior false ++ chain)

theorem recombined_mask_uses_recycled_name :
    ((CutStream.axes widerRim.1 leaf).bind (exteriorPair leaf)) = none ∧
      ((offer 0 widerRim leaf).map fun out => (out.1.length,out.2.length)) = some (2,4) := by
  decide +kernel

/-- No affine extension, even with arbitrary additional variables, realizes the three-point menu. -/
theorem three_words_not_affine {V : Type} (x y : V) (es : AffineSystem V)
    (claims : ∀ w : Word, (∃ a,es.Holds a ∧ (a x,a y) = w) ↔
      allows (false,true,true,true) w = true) : False := by
  obtain ⟨a,ha,aw⟩ := (claims (false,true)).mpr rfl
  obtain ⟨b,hb,bw⟩ := (claims (true,false)).mpr rfl
  obtain ⟨c,hc,cw⟩ := (claims (true,true)).mpr rfl
  have a₁ : a x = false := congrArg Prod.fst aw
  have a₂ : a y = true := congrArg Prod.snd aw
  have b₁ : b x = true := congrArg Prod.fst bw
  have b₂ : b y = false := congrArg Prod.snd bw
  have c₁ : c x = true := congrArg Prod.fst cw
  have c₂ : c y = true := congrArg Prod.snd cw
  have model : (addThree a b c x,addThree a b c y) = (false,false) := by
    simp only [addThree,a₁,a₂,b₁,b₂,c₁,c₂]
    decide
  exact Bool.false_ne_true ((claims (false,false)).mp
    ⟨addThree a b c,affine_closed es ha hb hc,model⟩)

#print axioms two_initial_cuts
#print axioms chain_has_three_words
#print axioms emits_only_exterior_clause
#print axioms prior_unknown
#print axioms new_decision
#print axioms recombined_mask_uses_recycled_name
#print axioms three_words_not_affine

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.TwoBitContraction.Controls
