import ResidualColourCrownAdmissionNative
import ResidualColourPortPhaseJoinNative

namespace CanonicalResidual.ColourApexFold.CrownAdmission

open Cslib.Logic.PL
open Cslib.Complexity hiding Graph
open Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 650000

def afterShrink (g : Graph) : Option Bool := (tryShrink g).bind PortPhaseJoin.solveGraph

def solveGraph (g : Graph) : Option Bool :=
  match PortPhaseJoin.solveGraph g with
  | some verdict => some verdict
  | none => afterShrink g

theorem solve_graph_preserves {g : Graph} {b : Bool} (hit : PortPhaseJoin.solveGraph g = some b) :
    solveGraph g = some b := by simp [solveGraph,hit]

theorem after_shrink_exact {g : Graph} {b : Bool} (hit : afterShrink g = some b) :
    b = true ↔ Colourable g 3 := by
  unfold afterShrink at hit
  cases found : tryShrink g with
  | none => simp [found] at hit
  | some q => exact (PortPhaseJoin.solve_graph_exact (by simpa [found] using hit)).trans (try_shrink_exact found)

theorem solve_graph_exact {g : Graph} {b : Bool} (hit : solveGraph g = some b) : b = true ↔ Colourable g 3 := by
  unfold solveGraph at hit
  cases old : PortPhaseJoin.solveGraph g with
  | none => exact after_shrink_exact (by simpa [old] using hit)
  | some a =>
    have same : a = b := by simpa [old] using hit
    exact PortPhaseJoin.solve_graph_exact (same ▸ old)

private abbrev O := encOption encBool

theorem after_shrink_poly : ComputableInPolyTime afterShrink encGraph O :=
  (optionElimWithInput (body := fun (_ : Graph) g => PortPhaseJoin.solveGraph g) try_shrink_poly
    (const (encOut := O) none) (PortPhaseJoin.solve_graph_poly.comp (snd encGraph encGraph))).of_enc_eq
    (fun g => by cases h : tryShrink g <;> simp [afterShrink,h])

theorem solve_graph_poly : ComputableInPolyTime solveGraph encGraph O :=
  (optionElimWithInput (body := fun (_ : Graph) b => some b) PortPhaseJoin.solve_graph_poly after_shrink_poly
    ((optionSome encBool).comp (snd encGraph encBool))).of_enc_eq
    (fun g => by cases h : PortPhaseJoin.solveGraph g <;> simp [solveGraph,h])

def solveCNF (f : CNF Nat) : Option Bool :=
  solveGraph (WideRelativeCompletion.PairCompatibility.ObservedColour.compactAttack f)

theorem solve_cnf_exact {f : CNF Nat} {b : Bool} (hit : solveCNF f = some b) :
    b = true ↔ f.Satisfiable :=
  (solve_graph_exact hit).trans (WideRelativeCompletion.PairCompatibility.ObservedColour.compact_attack_exact f)

theorem solve_cnf_poly : ComputableInPolyTime solveCNF encCNF O :=
  solve_graph_poly.comp WideRelativeCompletion.PairCompatibility.ObservedColour.compact_attack_poly

def fourClique : Graph := ([0,1,2,3],[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)])

theorem four_clique_no_colouring : ¬ Colourable fourClique 3 := by
  rintro ⟨paint,proper⟩
  let read (i : Fin 4) := paint i.val
  have inj : Function.Injective read := by
    intro i j same
    by_contra off
    have iLive : i.val ∈ fourClique.1 := by fin_cases i <;> decide
    have jLive : j.val ∈ fourClique.1 := by fin_cases j <;> decide
    have edge : adjacent fourClique i.val j.val = true := by fin_cases i <;> fin_cases j <;> first | exact (off rfl).elim | decide
    exact proper _ iLive _ jLive edge same
  have no := Fintype.card_le_of_injective read inj
  simp at no

theorem four_clique_unguarded_erases : CrownRecovery.compress fourClique = ([],[]) := by decide +kernel

theorem four_clique_guard_rejects : tryShrink fourClique = none := by decide +kernel

end CanonicalResidual.ColourApexFold.CrownAdmission
