
import ResidualChainResourceClass
import ResidualBinarySaturationSharedWitnessSolver

namespace CanonicalResidual.LocalBinary.SharedAssembly.ResourceRoute

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.LinearEncoding (original)
open ChainMatching.Layout (Arranged layout layout_exact)
open ChainMatching.Resource (DistinctNames PairRows Colours formula)
open SemanticSupport.ChoiceMatching.Relations (verified)
open AffineEmptyThreeEncoding.Padding (padded padded_shape)
open Encoding (Site)
open CutScopes (Connected)
open RelationalPorts (Context projectRow)
open TwoTerminal (Names)

set_option maxHeartbeats 1850000

def thin (source : CNF Nat) : CNF Nat :=
  ChainMatching.Layout.clean (CompanionCollapse.collapse (CompanionSquare.contract source))

def projection (ctx : Context) : CNF Nat :=
  ctx.1.filterMap (projectRow ctx)

def withContext (k : Nat) (ctx : Context) : Option Bool :=
  match ChainMatching.Resource.report (layout (thin (projection ctx))) with
  | none => none
  | some none => some false
  | some (some a) => if modelEval ctx.1 (lift k ctx a) then some true else none

def attempt (k : Nat) (f : CNF Nat) : Option Bool := withContext k (context k f)

theorem thin_exact (f : CNF Nat) (a : Nat → Bool) : (thin f).eval a = true ↔ f.eval a = true :=
  (ChainMatching.Layout.clean_exact _ _).trans
    ((CompanionCollapse.collapse_exact _ _).trans (CompanionSquare.contract_exact _ _))

theorem attempt_exact {k : Nat} {f : CNF Nat} {b : Bool} (hit : attempt k f = some b) :
    b = true ↔ f.Satisfiable := by
  let reduced := layout (thin (prepare k f))
  change (match ChainMatching.Resource.report reduced with
    | none => none
    | some none => some false
    | some (some a) => if modelEval f (lift k (context k f) a) then some true else none) = some b at hit
  cases report : ChainMatching.Resource.report reduced with
  | none => simp [report] at hit
  | some answer =>
    cases answer with
    | none =>
      have verdict : some false = some b := by simpa only [report] using hit
      obtain rfl := (Option.some.inj verdict).symm
      have dead := ChainMatching.Resource.report_unsat report
      have fail : ¬ f.Satisfiable := by
        rintro ⟨a,model⟩
        apply dead
        refine ⟨a,?_⟩
        rw [show reduced.eval a = (thin (prepare k f)).eval a from ChainMatching.Layout.layout_exact ..]
        exact (thin_exact _ _).mpr (prepare_entails k model)
      simp [fail]
    | some names =>
      simp only [report] at hit
      split at hit
      · rename_i yes
        obtain rfl := (Option.some.inj hit).symm
        exact ⟨fun _ => ⟨_,yes⟩,fun _ => rfl⟩
      · contradiction

def through : Nat → CNF Nat → Option Bool
  | 0, f => attempt 0 f
  | k + 1, f => (attempt (k+1) f).orElse (fun _ => through k f)

theorem through_exact {k : Nat} {f : CNF Nat} {b : Bool} (hit : through k f = some b) :
    b = true ↔ f.Satisfiable := by
  induction k with
  | zero => exact attempt_exact hit
  | succ n ih =>
    cases found : attempt (n+1) f with
    | none => exact ih (by simpa [through,found] using hit)
    | some v => exact attempt_exact (k := n+1) (by simpa [through,found] using hit)

theorem through_succeeds {k cap : Nat} {f : CNF Nat} (bound : cap ≤ k)
    {b : Bool} (hit : attempt cap f = some b) : ∃ answer, through k f = some answer := by
  induction k with
  | zero =>
    obtain rfl : cap = 0 := Nat.eq_zero_of_le_zero bound
    exact ⟨_,hit⟩
  | succ n ih =>
    cases now : attempt (n+1) f with
    | some b' => exact ⟨b',by simp [through,now]⟩
    | none =>
      have smaller : cap ≤ n := by
        by_contra! fail
        obtain rfl : cap = n+1 := by omega
        simp [now] at hit
      obtain ⟨v,done⟩ := ih smaller
      exact ⟨v,by simp [through,now,done]⟩

def run (k : Nat) (f : CNF Nat) : Option Bool :=
  (through k f).orElse (fun _ => SharedAssembly.Witness.run k f)

theorem run_exact {k : Nat} {f : CNF Nat} {b : Bool} (hit : run k f = some b) :
    b = true ↔ f.Satisfiable := by
  cases localAnswer : through k f with
  | none => exact SharedAssembly.Witness.run_exact (by simpa [run,localAnswer] using hit)
  | some v => exact through_exact (k := k) (by simpa [run,localAnswer] using hit)

theorem run_retains {k : Nat} {f : CNF Nat} {b : Bool} (prior : SharedAssembly.Witness.run k f = some b) :
    run k f = some b := by
  cases localAnswer : through k f with
  | none => simp [run,localAnswer,prior]
  | some v =>
    have eq : v = b := Bool.eq_iff_iff.mpr
      ((through_exact localAnswer).trans (SharedAssembly.Witness.run_exact prior).symm)
    simp [run,localAnswer,eq]

theorem attempt_of_shared_recovery {g : Padding.Gadget} {paint : Site → Nat}
    {f raw : CNF Nat} {name : Nat ↪ Nat} (conn : Connected g) (sep : Separated f paint)
    (width : f.IsExactThreeDistinct)
    (view : Arranged raw ((Encoding.SharedPads.encode g paint f).relabel name))
    {sizes : ChainMatching.Resource.Lengths} {carrier ticket : ChainMatching.Names} {pairs : CNF Nat}
    (ok : DistinctNames sizes carrier ticket) (hp : PairRows sizes ticket pairs)
    (live : ∀ i < sizes.length, 0 < ChainMatching.Resource.Width sizes i)
    (read : Arranged (thin (prepare g.formula.numVars raw)) (formula sizes carrier ticket pairs))
    {colour : Nat → Nat} (law : Colours sizes carrier ticket pairs colour) :
    ∃ b, attempt g.formula.numVars raw = some b := by
  let k := g.formula.numVars
  let arranged := layout (thin (prepare k raw))
  have scheme := ChainMatching.Resource.scheme_from_colours ok hp live
    (ChainMatching.Resource.form_view ok hp read) law
  obtain ⟨answer,report⟩ := ChainMatching.Resource.report_has_answer ok hp read
    (ChainMatching.Resource.palette_checked scheme)
  change ChainMatching.Resource.report arranged = some answer at report
  change ∃ b, (match ChainMatching.Resource.report arranged with
    | none => none
    | some none => some false
    | some (some a) => if modelEval raw (lift k (context k raw) a) then some true else none) = some b
  cases answer with
  | none => exact ⟨false,by rw [report]⟩
  | some names =>
    have thinModel := ChainMatching.Resource.report_sat report
    have keep : (thin (prepare k raw)).eval names.contains = true := by
      simpa only [arranged,layout_exact] using thinModel
    have base : modelEval (prepare k raw) names = true := (thin_exact _ _).mp keep
    have restore : modelEval raw (lift k (context k raw) names) = true :=
      lift_model conn sep width view base
    exact ⟨true,by simp only [report,restore,ite_true]⟩

theorem run_of_shared_recovery {g : Padding.Gadget} {paint : Site → Nat}
    {f raw : CNF Nat} {name : Nat ↪ Nat} {k : Nat} (cap : g.formula.numVars ≤ k)
    (conn : Connected g) (sep : Separated f paint) (width : f.IsExactThreeDistinct)
    (view : Arranged raw ((Encoding.SharedPads.encode g paint f).relabel name))
    {sizes : ChainMatching.Resource.Lengths} {carrier ticket : ChainMatching.Names} {pairs : CNF Nat}
    (ok : DistinctNames sizes carrier ticket) (hp : PairRows sizes ticket pairs)
    (live : ∀ i < sizes.length, 0 < ChainMatching.Resource.Width sizes i)
    (read : Arranged (thin (prepare g.formula.numVars raw)) (formula sizes carrier ticket pairs))
    {colour : Nat → Nat} (law : Colours sizes carrier ticket pairs colour) :
    ∃ b, run k raw = some b ∧ (b = true ↔ raw.Satisfiable) := by
  obtain ⟨_,attempted⟩ := attempt_of_shared_recovery conn sep width view ok hp live read law
  obtain ⟨b,done⟩ := through_succeeds cap attempted
  have answer : run k raw = some b := by simp [run,done]
  exact ⟨b,answer,run_exact answer⟩

#print axioms attempt_exact
#print axioms run_retains
#print axioms run_of_shared_recovery

end CanonicalResidual.LocalBinary.SharedAssembly.ResourceRoute
