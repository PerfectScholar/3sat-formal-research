import ResidualAffineLocalRankSharedScaffold
import ResidualColourPairRigidSelectorSaturationNative

/-! Use the shared scaffold in every local summary of the bounded feedback closure. -/
namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues.Selectors.Ownership.Feedback.Saturation.SharedScaffold

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Erase (inspect)
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (encOracle)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

namespace Local
export CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.SharedScaffold
  (build build_eq build_poly attempt attempt_eq attempt_poly)
end Local

def learnedRows (s : Mixed) : CNF Nat :=
  ((Local.build 1 4 s (Reports.layout s)).filterMap id).flatten

theorem learned_eq {s : Mixed} (thin : Binary s.2) : learnedRows s = Feedback.learnedRows s := by
  rw [learnedRows,Feedback.learnedRows,Local.build_eq 1 4 s (Reports.layout s) (Reports.cross_width thin)]

def readouts (s : Mixed) (known : CNF Nat) : CNF Nat :=
  learnedRows (Ground.ground (augment s known))

theorem readouts_eq {s : Mixed} {known : CNF Nat} (thin : Binary s.2) (sub : known ⊆ pool s) :
    readouts s known = Saturation.readouts s known :=
  learned_eq (Ground.rewrite_binary (augment_width thin sub) _)

def round (p : Plan) (known : CNF Nat) : CNF Nat :=
  let seen := readouts p.2 known
  p.1.filter fun c => known.contains c || seen.contains c

theorem round_eq {s : Mixed} {known : CNF Nat} (thin : Binary s.2) (sub : known ⊆ pool s) :
    round (plan s) known = Saturation.round (plan s) known := by
  unfold round Saturation.round
  rw [show (plan s).2 = s from rfl,readouts_eq thin sub]

def tick (p : Plan) (st : Loop) : Loop :=
  if st.1 then
    let next := round p st.2
    (next != st.2,next)
  else st

theorem tick_eq {s : Mixed} {st : Loop} (thin : Binary s.2) (sub : st.2 ⊆ pool s) :
    tick (plan s) st = Saturation.tick (plan s) st := by
  simp only [tick,Saturation.tick,round_eq thin sub]

def close (p : Plan) : CNF Nat := (((tick p)^[p.1.length] (true,[])).2)

theorem close_eq {s : Mixed} (thin : Binary s.2) : close (plan s) = Saturation.close (plan s) := by
  have all (n : Nat) :
      (tick (plan s))^[n] (true,[]) = (Saturation.tick (plan s))^[n] (true,[]) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      let before := (Saturation.tick (plan s))^[n] (true,[])
      have prior : before.2 ⊆ pool s := by
        change (((Saturation.tick (plan s))^[n] (true,[])).2) ⊆ (plan s).1
        rw [Saturation.drive_projects _ n _ (by simp [Stopped])]
        exact (run_sublist (plan s) n).subset
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,tick_eq thin prior]
  exact congrArg Prod.snd (all (plan s).1.length)

def reduced (s : Mixed) : Mixed := Ground.ground (augment s (close (plan s)))

def mixed (s : Mixed) : Option Bool :=
  if s.2.all AffineBinaryAbsorption.binary then Local.attempt 1 4 (reduced s) else none

theorem mixed_eq (s : Mixed) : mixed s = Saturation.mixed s := by
  by_cases ok : s.2.all AffineBinaryAbsorption.binary = true
  · have thin : Binary s.2 := fun r used => decide_eq_true_eq.mp (List.all_eq_true.mp ok r used)
    simp only [mixed,Saturation.mixed,ok,ite_true,Local.attempt_eq,reduced,Saturation.reduced,close_eq thin]
  · simp [mixed,Saturation.mixed,ok]

def once (s : Mixed) : Option Bool :=
  if s.2.all AffineBinaryAbsorption.binary then
    Local.attempt 1 4 (Ground.ground (s.1,s.2 ++ learnedRows s))
  else none

theorem once_eq (s : Mixed) : once s = Feedback.mixed s := by
  by_cases ok : s.2.all AffineBinaryAbsorption.binary = true
  · have thin : Binary s.2 := fun r used => decide_eq_true_eq.mp (List.all_eq_true.mp ok r used)
    simp only [once,Feedback.mixed,ok,ite_true,Local.attempt_eq,learned_eq thin,Feedback.next,Feedback.addRows]
  · simp [once,Feedback.mixed,ok]

def afterLocalization (s : Mixed) : Option Bool :=
  (once s).orElse fun _ => (mixed s).orElse fun _ => Local.attempt 1 4 s

def solveState (s : State) : Option Bool :=
  (Selectors.primary s).orElse fun _ =>
    (afterLocalization (Ownership.localize s)).orElse fun _ => RowValues.solveState s

theorem solve_state_eq (s : State) : solveState s = Saturation.solveState s := by
  simp only [solveState,afterLocalization,Saturation.solveState,Feedback.primary,mixed_eq,once_eq,
    Local.attempt_eq,Saturation.primary,Ownership.primary]
  cases Selectors.primary s <;> cases Feedback.mixed (Ownership.localize s) <;>
    cases Saturation.mixed (Ownership.localize s) <;> cases Zones.attempt 1 4 (Ownership.localize s) <;> rfl

def solveBoard (qs : ChoicesList) : Option Bool := solveState (Contextual.close qs)

def solveWith (c : Context) : Option Bool :=
  if c.1.2.1 then some false else (Contextual.program c).bind solveBoard

def solvePrepared (s : Prepared) : Option Bool := solveWith (s,rigid s)

def attempt (q : Graph × Nat) : Option Bool :=
  let p := inspect q
  if shape p then solvePrepared (prepare p) else none

def answerGraph (g : Graph) : Option Bool := g.1.findSome? fun x => attempt (g,x)

def solveCNF (cap : Nat) (f : CNF Nat) : Option Bool :=
  (answerGraph (OrientationFeedback.compile f)).orElse fun _ => Feedback.solveCNF cap f

theorem solve_prepared_eq (s : Prepared) : solvePrepared s = Saturation.solvePrepared s := by
  have same : solveBoard = Saturation.solveBoard := funext (fun qs => solve_state_eq (Contextual.close qs))
  simp only [solvePrepared,Saturation.solvePrepared,solveWith,Saturation.solveWith,same]

theorem attempt_eq (q : Graph × Nat) : attempt q = Saturation.attempt q := by
  simp only [attempt,Saturation.attempt,solve_prepared_eq]

theorem answer_graph_eq (g : Graph) : answerGraph g = Saturation.answerGraph g := by
  simp only [answerGraph,Saturation.answerGraph,attempt_eq]

theorem solve_cnf_eq (cap : Nat) (f : CNF Nat) : solveCNF cap f = Saturation.solveCNF cap f := by
  simp only [solveCNF,Saturation.solveCNF,answer_graph_eq]

theorem solve_cnf_exact {cap : Nat} {f : CNF Nat} {b : Bool} (found : solveCNF cap f = some b) :
    b = true ↔ f.Satisfiable :=
  Saturation.solve_cnf_exact (by rwa [solve_cnf_eq] at found)

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues.Selectors.Ownership.Feedback.Saturation.SharedScaffold
