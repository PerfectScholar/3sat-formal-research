import ResidualAffineSignalExteriorRelative
import ResidualAffineSignalExteriorPeelControls
import CslibFrontier.Logics.Propositional.CNF.Majority

namespace CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.Controls

open Cslib Cslib.Logic.PL Cslib.Complexity
open Cslib.BitString (median)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank (Extends)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context (Determines)

set_option maxRecDepth 11500
set_option maxHeartbeats 4600000

def localGate (flip : Bool) : State :=
  ([⟨[0,1,2],false⟩],[[(0,false),(10,!flip)],[(1,false),(12,true)],[(2,true),(11,true)]])

def atMostOne : CNF Nat :=
  [[(10,false),(11,false)],[(10,false),(12,false)],[(11,false),(12,false)]]

def equalPorts : CNF Nat := [[(10,false),(12,true)],[(10,true),(12,false)]]
def names : List Nat := [10,11,12]

def withFrame (flip : Bool) (frame : CNF Nat) : State :=
  ((localGate flip).1,(localGate flip).2 ++ frame)

theorem four_profiles :
    (ProjectedPins.run (atMostOne,4) names).map List.length = some 4 ∧
    (ProjectedPins.run (equalPorts,4) names).map List.length = some 4 := by decide +kernel

theorem equality_merges_ports :
    (inspect 1 equalPorts (localGate false) names).map List.length = some 1 ∧
      solve 1 (withFrame false equalPorts) = some true := by decide +kernel

theorem same_four_profiles_selectively_blocked :
    inspect 1 atMostOne (localGate false) names = none ∧
      inspect 1 atMostOne (localGate true) names = some [[(10,false)]] := by decide +kernel

theorem relative_answers :
    solve 1 (withFrame false atMostOne) = none ∧
      solve 1 (withFrame true atMostOne) = some true := by decide +kernel

def signalEquality : CNF Signal :=
  ExteriorPeel.Controls.sample true ++ [[([3],false),([5],true)],[([3],true),([5],false)]]

theorem signal_recovery :
    ExteriorPeel.solveSignals 1 signalEquality = none ∧ solveSignals 1 signalEquality = some true := by
  decide +kernel

private theorem read_gate (x y z : Bool) :
    (∃ p q r : Bool,p + (q + (r + 0)) = false ∧
      ((!p || x) && ((!q || y) && (r || z))) = true) ↔ (x || y || z) = true := by
  cases x <;> cases y <;> cases z <;> decide

theorem localGate_extends (a : Nat → Bool) :
    Extends (localGate false) names a ↔ (a 10 || a 12 || a 11) = true := by
  constructor
  · rintro ⟨w,parity,body,agree⟩
    have a10 := agree 10 (by decide)
    have a11 := agree 11 (by decide)
    have a12 := agree 12 (by decide)
    have even := parity _ (List.mem_cons_self (a := (⟨[0,1,2],false⟩ : AffineEquation Nat)))
    change w 0 + (w 1 + (w 2 + 0)) = false at even
    have b : ((!w 0 || a 10) && ((!w 1 || a 12) && (w 2 || a 11))) = true := by
      simpa [localGate,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval_mk,a10,a11,a12]
        using body
    exact (read_gate _ _ _).mp ⟨w 0,w 1,w 2,even,b⟩
  · intro good
    obtain ⟨p,q,r,even,b⟩ := (read_gate _ _ _).mpr good
    let w : Nat → Bool := fun v => if v = 0 then p else if v = 1 then q else if v = 2 then r else a v
    refine ⟨w,?_,?_,?_⟩
    · intro e used
      have eEq : e = (⟨[0,1,2],false⟩ : AffineEquation Nat) := by simpa [localGate] using used
      subst e
      simpa [AffineEquation.Holds,w] using even
    · simp only [localGate,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,
        Literal.eval_mk,Bool.not_false,Bool.or_false,Bool.and_true]
      simpa [w] using b
    · intro v hv
      have places : v = 10 ∨ v = 11 ∨ v = 12 := by simpa [names] using hv
      rcases places with rfl | rfl | rfl <;> rfl

private def one (v : Nat) : Nat → Bool := fun n => n == v
private def zero : Nat → Bool := fun _ => false

private theorem one_fits {v : Nat} (present : v ∈ names) : atMostOne.eval (one v) = true := by
  have choices : v = 10 ∨ v = 11 ∨ v = 12 := by simpa [names] using present
  rcases choices with rfl | rfl | rfl <;> decide

theorem atMostOne_no_two_keys (keys : List Nat) (small : keys.length ≤ 2) :
    ¬ Determines atMostOne names keys := by
  intro determines
  have missing : ∃ v ∈ names,v ∉ keys := by
    by_contra no
    have contained : names ⊆ keys := fun v hv => by
      by_contra off
      exact no ⟨v,hv,off⟩
    have count := (show names.Nodup by decide).length_le_of_subset contained
    change 3 ≤ keys.length at count
    omega
  obtain ⟨v,hv,off⟩ := missing
  have agree (x : Nat) (hx : x ∈ keys) : zero x = one v x := by
    have apart : x ≠ v := fun eq => off (eq ▸ hx)
    have bit : (x == v) = false := Bool.eq_false_iff.mpr (fun yes => apart (beq_iff_eq.mp yes))
    exact bit.symm
  have impossible := determines zero (one v) (by decide) (one_fits hv) agree v hv
  simp [one,zero] at impossible

private theorem median_zero : median (one 10) (one 11) (one 12) = zero := by
  funext n
  by_cases h₁ : n = 10 <;> by_cases h₂ : n = 11 <;> by_cases h₃ : n = 12 <;>
    simp_all [median,one,zero]

theorem no_binary_summary_on_four_profiles :
    ¬ ∃ g : CNF Nat,(∀ r ∈ g,r.length ≤ 2) ∧
      ∀ a : Nat → Bool,atMostOne.eval a = true →
        (g.eval a = true ↔ Extends (localGate false) names a) := by
  rintro ⟨g,thin,correct⟩
  have t10 := (correct (one 10) (by decide)).mpr ((localGate_extends _).mpr (by decide))
  have t11 := (correct (one 11) (by decide)).mpr ((localGate_extends _).mpr (by decide))
  have t12 := (correct (one 12) (by decide)).mpr ((localGate_extends _).mpr (by decide))
  have keep := (isPolymorphism_majority_iff _).mp (CNF.isPolymorphism_majority thin)
    (one 10) t10 (one 11) t11 (one 12) t12
  have contradiction := (localGate_extends zero).mp
    ((correct zero (by decide)).mp (median_zero ▸ keep))
  simp [zero] at contradiction

end CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.Controls
