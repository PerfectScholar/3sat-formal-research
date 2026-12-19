import ResidualColourPaletteBoundaryGateWitnessConditionalBinaryNative
import ResidualColourPaletteBoundaryGateWitnessPinnedPropagationControls

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay.PrivateBlockers.Joint.Refutation.Synchronized.Pinned.ConditionalBinary.Controls

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (build)
open CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.Shortening (Lit)

set_option maxRecDepth 16000
set_option maxHeartbeats 3500000

def pos (n : Nat) : Lit := (n,true)
def neg (n : Nat) : Lit := (n,false)

def input (rows : CNF Nat) : Input := ((thinPart rows,build (thinPart rows)),rows)

def withPin (rows : CNF Nat) : Query := (input rows,pos 0)

def cascade : CNF Nat :=
  [[pos 0,pos 7,pos 8],
   [neg 0,pos 1,pos 2],[neg 0,pos 1,neg 2],
   [neg 1,pos 3,pos 4],[neg 1,pos 3,neg 4],
   [neg 3,pos 5,pos 6],[neg 3,pos 5,neg 6]]

def oldPool (q : Query) : Clause Nat :=
  Pinned.close ((q.1.1.2,q.1.2),q.2)

def afterOne (q : Query) : CNF Nat :=
  projection q (ConditionalBinary.sweep q (oldPool q))

theorem prior_cascade_silent :
    Pinned.inspect ((build ([] : CNF Nat),cascade),pos 0) = (false,[]) := by
  decide +kernel

theorem first_sweep_cascade :
    (afterOne (withPin cascade)).map List.length = [3,2,2,2,2,3,3] := by
  decide +kernel

theorem one_sweep_insufficient :
    covered (overlay (withPin cascade) (afterOne (withPin cascade)),afterOne (withPin cascade)) = false := by
  decide +kernel

theorem cascade_final_widths :
    (finalRows (withPin cascade)).map List.length = [3,2,2,2,2,2,2] := by
  decide +kernel

theorem cascade_forces_last :
    forced (withPin cascade) (pos 5) = true := by
  decide +kernel

theorem cascade_positive :
    answer (withPin cascade) = some true := by
  decide +kernel

theorem cascade_direct : direct cascade = some true := by
  have live : pos 0 ∈ alphabet cascade := by decide +kernel
  have has : positive (reports (input cascade)) = true :=
    positive_exact.mpr ⟨pos 0,live,cascade_positive⟩
  change conclude (reports (input cascade),cascade) = some true
  simp [conclude,has]

theorem direct_lifts {f : CNF Nat} {ans : Bool} (seen : direct f = some ans) : run f = some ans := by
  have available : (run f).isSome = true := by
    unfold run
    cases Pinned.run f <;> cases attempt (WitnessSplit.prepare f) <;> simp [seen]
  obtain ⟨got,hit⟩ := Option.isSome_iff_exists.mp available
  have same : got = ans := Bool.eq_iff_iff.mpr ((run_exact hit).trans (direct_exact seen).symm)
  simpa only [same] using hit

theorem cascade_raw : run cascade = some true := direct_lifts cascade_direct

theorem prior_square_silent :
    Pinned.inspect ((build ([] : CNF Nat),Pinned.Controls.square),pos 0) = (false,[]) :=
  Pinned.Controls.square_plateau

theorem square_refuted :
    answer ((([],build ([] : CNF Nat)),Pinned.Controls.square),pos 0) = some false := by
  decide +kernel

def squareCNF : CNF Nat := Pinned.Controls.square ++ [[pos 0]]

theorem square_unsat : ¬ squareCNF.Satisfiable := by
  rintro ⟨a,model⟩
  obtain ⟨full,last⟩ := Bool.and_eq_true_iff.mp ((CNF.eval_append ..).symm.trans model)
  have pin : a 0 = true := by simpa [CNF.eval_cons,Clause.eval_cons,Literal.eval,pos] using last
  exact Pinned.Controls.square_pivot_impossible a rfl full pin

theorem squareCNF_refuted : answer (withPin squareCNF) = some false := by
  decide +kernel

theorem square_direct : direct squareCNF = some false := by
  have noPos : positive (reports (input squareCNF)) ≠ true := by
    intro hit
    obtain ⟨_,_,yes⟩ := positive_exact.mp hit
    obtain ⟨a,_,full,_⟩ := answer_true (thinPart_binary squareCNF) yes
    exact square_unsat ⟨a,full⟩
  have member : [pos 0] ∈ squareCNF := by simp [squareCNF]
  have litMember : pos 0 ∈ alphabet squareCNF := by
    exact alphabet_exact.mpr (List.mem_flatten.mpr ⟨[pos 0],member,List.mem_singleton_self _⟩)
  have d : dead (reports (input squareCNF)) (pos 0) = true :=
    dead_exact.mpr ⟨litMember,squareCNF_refuted⟩
  have bad : blocked (reports (input squareCNF),squareCNF) = true :=
    List.any_eq_true.mpr ⟨[pos 0],member,by simpa using d⟩
  change conclude (reports (input squareCNF),squareCNF) = some false
  simp [conclude,noPos,bad]

theorem square_raw : run squareCNF = some false := direct_lifts square_direct

def cube : CNF Nat :=
  [[pos 1,pos 2,pos 3],[pos 1,pos 2,neg 3],[pos 1,neg 2,pos 3],[pos 1,neg 2,neg 3],
   [neg 1,pos 2,pos 3],[neg 1,pos 2,neg 3],[neg 1,neg 2,pos 3],[neg 1,neg 2,neg 3]]

theorem cube_unsat : ¬ cube.Satisfiable := by
  rintro ⟨a,model⟩
  cases h1 : a 1 <;> cases h2 : a 2 <;> cases h3 : a 3 <;>
    simp [cube,CNF.eval_cons,Clause.eval_cons,Literal.eval,pos,neg,h1,h2,h3] at model

theorem cube_pinned_unresolved : answer (withPin cube) = none := by
  decide +kernel

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay.PrivateBlockers.Joint.Refutation.Synchronized.Pinned.ConditionalBinary.Controls
