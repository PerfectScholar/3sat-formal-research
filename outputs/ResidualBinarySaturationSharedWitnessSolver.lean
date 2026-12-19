
import ResidualBinarySaturationSharedWitnessLift

namespace CanonicalResidual.LocalBinary.SharedAssembly.Witness

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.LinearEncoding (original)
open CanonicalResidual.FourLiteralReturn.BinaryReturn.UnitSimulation.Resolution.Controls (pigeonhole)
open AffineEmptyThreeEncoding.Padding (padded padded_shape pigeonhole_shape)
open Encoding (Site)
open ChainMatching.Layout (Arranged)
open CutScopes (Connected)
open TwoTerminal (Names)
open RelationalPorts (projectRow)

set_option maxHeartbeats 1900000

def candidate (k : Nat) (f : CNF Nat) : Names :=
  let ctx := context k f
  let source := f.filterMap (projectRow ctx)
  let compact := CompanionCollapse.collapse (CompanionSquare.contract source)
  let normalized := ChainMatching.Layout.layout (ChainMatching.Layout.clean compact)
  lift k ctx (ChainMatching.candidate normalized)

def attempt (k : Nat) (f : CNF Nat) : Option Names :=
  let assignment := candidate k f
  if modelEval f assignment then some assignment else none

theorem attempt_exact {k : Nat} {f : CNF Nat} {assignment : Names}
    (success : attempt k f = some assignment) : modelEval f assignment = true := by
  unfold attempt at success
  dsimp only at success
  split at success
  · rename_i yes
    obtain rfl := (Option.some.inj success).symm
    exact yes
  · contradiction

def through : Nat → CNF Nat → Option Names
  | 0, f => attempt 0 f
  | k + 1, f => (attempt (k+1) f).orElse (fun _ => through k f)

theorem through_exact {k : Nat} {f : CNF Nat} {assignment : Names}
    (success : through k f = some assignment) : modelEval f assignment = true := by
  induction k with
  | zero => exact attempt_exact success
  | succ n ih =>
    cases value : attempt (n+1) f with
    | some w => exact attempt_exact (by simpa [through,value] using success : attempt (n+1) f = some assignment)
    | none => exact ih (by simpa [through,value] using success)

theorem through_succeeds {k cap : Nat} {f : CNF Nat} (bound : cap ≤ k)
    {assignment : Names} (hit : attempt cap f = some assignment) : ∃ yes, through k f = some yes := by
  induction k with
  | zero =>
    obtain rfl : cap = 0 := Nat.eq_zero_of_le_zero bound
    exact ⟨_,hit⟩
  | succ n ih =>
    cases now : attempt (n+1) f with
    | some result => exact ⟨result,by simp [through,now]⟩
    | none =>
      have smaller : cap ≤ n := by
        by_contra! fail
        obtain rfl : cap = n+1 := by omega
        simp [now] at hit
      obtain ⟨result,done⟩ := ih smaller
      exact ⟨result,by simp [through,now,done]⟩

def run (k : Nat) (f : CNF Nat) : Option Bool :=
  if (through k f).isSome then some true else SharedAssembly.run k f

theorem run_exact {k : Nat} {f : CNF Nat} {b : Bool} (hit : run k f = some b) :
    b = true ↔ f.Satisfiable := by
  cases branch : through k f with
  | none => exact SharedAssembly.run_exact (by simpa [run,branch] using hit)
  | some assignment =>
    have one : some true = some b := by simpa [run,branch] using hit
    obtain rfl := (Option.some.inj one).symm
    simp [show f.Satisfiable from ⟨assignment.contains,through_exact branch⟩]

theorem run_retains {k : Nat} {f : CNF Nat} {b : Bool} (hit : SharedAssembly.run k f = some b) :
    run k f = some b := by
  cases branch : through k f with
  | none => simp [run,branch,hit]
  | some assignment =>
    have yes := (SharedAssembly.run_exact hit).mpr ⟨assignment.contains,through_exact branch⟩
    simp [run,branch,yes]

theorem attempt_shared_pigeonhole {g : Padding.Gadget} {paint : Site → Nat} {m n : Nat}
    (conn : Connected g) (positive : 0 < n) (room : m ≤ n)
    (sep : Separated (padded (pigeonhole m n)) paint) (name : Nat ↪ Nat) {f : CNF Nat}
    (view : Arranged f ((Encoding.SharedPads.encode g paint (padded (pigeonhole m n))).relabel name)) :
    attempt g.formula.numVars f = some (candidate g.formula.numVars f) := by
  let k := g.formula.numVars
  let ctx := context k f
  let source := prepare k f
  let compact := CompanionCollapse.collapse (CompanionSquare.contract source)
  let thin := ChainMatching.Layout.clean compact
  let normalized := ChainMatching.Layout.layout thin
  let val := ChainMatching.candidate normalized
  let label : Nat ↪ Nat := ⟨name ∘ original,fun _ _ eq => by
    have tag := name.injective eq
    unfold original at tag
    omega⟩
  have width := padded_shape (pigeonhole_shape m n)
  have recovered : Arranged source ((padded (pigeonhole m n)).relabel label) :=
    SharedAssembly.prepare_arranged name conn sep width view
  let names : CNF.PHPExtVar m n ↪ Nat := ⟨fun u => label (2*Encodable.encode u),by
    intro a b equal
    have same := label.injective equal
    exact Encodable.encode_injective (by omega)⟩
  have kept : Arranged thin ((CNF.pigeonholeExt m n).relabel names) :=
    CompanionSquare.PigeonholeMatching.padded_positive_holes_arranged label positive recovered
  have matchModel : thin.eval val.contains = true :=
    ChainMatching.candidate_arranged_pigeonhole names kept positive room
  have sourceModel : modelEval source val = true :=
    (CompanionSquare.contract_exact _ _).mp ((CompanionCollapse.collapse_exact _ _).mp
      ((ChainMatching.Layout.clean_exact _ _).mp matchModel))
  have originalModel := lift_model conn sep width view sourceModel
  change modelEval f (candidate k f) = true at originalModel
  simp [attempt,originalModel,k]

theorem run_shared_pigeonhole {g : Padding.Gadget} {paint : Site → Nat} {k m n : Nat}
    (conn : Connected g) (cap : g.formula.numVars ≤ k) (positive : 0 < n)
    (sep : Separated (padded (pigeonhole m n)) paint) (name : Nat ↪ Nat) {f : CNF Nat}
    (view : Arranged f ((Encoding.SharedPads.encode g paint (padded (pigeonhole m n))).relabel name)) :
    run k f = some (decide (m ≤ n)) := by
  by_cases room : m ≤ n
  · obtain ⟨r,good⟩ := through_succeeds cap (attempt_shared_pigeonhole conn positive room sep name view)
    simp [run,good,room]
  · have previous := SharedAssembly.run_shared_pigeonhole conn cap positive (Nat.lt_of_not_ge room) sep name view
    simpa [room] using run_retains previous

#print axioms attempt_exact
#print axioms run_exact
#print axioms run_retains
#print axioms attempt_shared_pigeonhole
#print axioms run_shared_pigeonhole

end CanonicalResidual.LocalBinary.SharedAssembly.Witness
