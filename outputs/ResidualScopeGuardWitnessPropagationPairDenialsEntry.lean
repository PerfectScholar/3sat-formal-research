import ResidualScopeGuardWitnessPropagationPairDenialsNative
import ResidualScopeGuardWitnessPropagationSignalsEntry

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PairDenials

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Envelope (Good Feasible)

set_option maxHeartbeats 1250000
local notation "normalize" => SemanticSupport.ForcedFlood.Detach.normalize

def decideWith (p : Board × Catalog) : Option Bool :=
  match projectWith p with
  | some f => some (TwoSAT.solve f)
  | none => if TwoSAT.solve (consequences p) then none else some false

def decideBoard (b : Board) : Option Bool := decideWith (b,catalog b)

theorem decideBoard_exact {b : Board} (good : Good b) {bit : Bool} (hit : decideBoard b = some bit) :
    bit = true ↔ Feasible b := by
  cases exactProject : project b with
  | none =>
    have eq : projectWith (b,catalog b) = none := exactProject
    cases result : TwoSAT.solve (consequences (b,catalog b)) with
    | true => simp [decideBoard, decideWith, eq, result] at hit
    | false =>
      have bit_eq : bit = false := by simpa [decideBoard, decideWith, eq, result] using hit.symm
      subst bit
      constructor
      · simp
      · rintro ⟨a,model⟩
        have sat := consequences_sound good a model
        have yes := (TwoSAT.solve_eq_true_iff _).mpr ⟨consequences_width b,a,sat⟩
        simp [result] at yes
  | some f =>
    have eq : projectWith (b,catalog b) = some f := exactProject
    have bit_eq : bit = TwoSAT.solve f := by simpa [decideBoard, decideWith, eq] using hit.symm
    subst bit
    rw [TwoSAT.solve_eq_true_iff,and_iff_right (project_shape exactProject).1]
    exact exists_congr (project_exact good exactProject)

private theorem decideWith_poly : ComputableInPolyTime decideWith (encPair encBoard encCatalog) (encOption encBool) := by
  let P := encPair encBoard encCatalog
  have under := TwoSAT.computableInPolyTime_solve.comp consequences_poly
  have partialReject := under.ite (const (encOut := encOption encBool) none) (const (some false))
  have decide := (optionSome encBool).comp (TwoSAT.computableInPolyTime_solve.comp (snd P encCNF))
  have eval := optionElimWithInput (body := fun (_ : Board × Catalog) f => some (TwoSAT.solve f))
    projectWith_poly partialReject decide
  exact eval.of_enc_eq fun p => by cases h : projectWith p <;> simp [decideWith,h]

theorem decideBoard_poly : ComputableInPolyTime decideBoard encBoard (encOption encBool) :=
  decideWith_poly.comp (id'.prod catalog_poly)

def run (p : Obligations.Input) : Option Bool := (compile p).bind decideBoard

theorem run_exact {p : Obligations.Input} {bit : Bool} (hit : run p = some bit) : bit = true ↔ p.1.Satisfiable := by
  cases h : compile p with
  | none => simp [run,h] at hit
  | some b =>
    refine (decideBoard_exact (Envelope.compile_good h) (by simpa [run,h] using hit)).trans ?_
    constructor
    · rintro ⟨a,yes⟩
      obtain ⟨u,_,model⟩ := (projection_exact h a).mp yes
      exact ⟨u,model⟩
    · rintro ⟨a,model⟩
      exact ⟨a,(projection_exact h a).mpr ⟨a,fun _ _ => rfl,model⟩⟩

theorem run_poly : ComputableInPolyTime run Signals.encInput (encOption encBool) := by
  have code := optionElimWithInput (body := fun (_ : Obligations.Input) b => decideBoard b) compile_poly
    (const none) (decideBoard_poly.comp (snd Signals.encInput encBoard))
  exact code.of_enc_eq fun p => by cases h : compile p <;> simp [run,h]

def automatic (f : CNF Nat) : Option Bool := run (f,pool f)

def solve (k : Nat) (f : CNF Nat) : Option Bool := (automatic (normalize k f)).orElse (fun _ => Signals.solve k f)

theorem solve_exact {k : Nat} {f : CNF Nat} {b : Bool} (hit : solve k f = some b) : b = true ↔ f.Satisfiable := by
  cases h : automatic (normalize k f) with
  | none => exact Signals.solve_exact (by simpa [solve,h] using hit)
  | some a =>
    have eq : a = b := by simpa [solve,h] using hit
    subst b
    have found : run (normalize k f,pool (normalize k f)) = some a := h
    exact (run_exact found).trans (SemanticSupport.ForcedFlood.Detach.normalize_sat k f)

theorem solve_poly (k : Nat) : ComputableInPolyTime (solve k) encCNF (encOption encBool) := by
  have proposed := run_poly.comp (id'.prod pool_poly)
  have attempt := proposed.comp (SemanticSupport.ForcedFlood.Detach.normalize_poly k)
  have code := optionElimWithInput (body := fun (_ : CNF Nat) b => some b) attempt
    (Signals.solve_poly k) ((optionSome encBool).comp (snd encCNF encBool))
  exact code.of_enc_eq fun f => by cases h : run (normalize k f,pool (normalize k f)) <;> simp [solve,automatic,h]

theorem solve_retains {k : Nat} {f : CNF Nat} {b : Bool} (old : Signals.solve k f = some b) : solve k f = some b := by
  cases h : solve k f with
  | none => unfold solve at h; cases hit : automatic (normalize k f) <;> simp [hit,old] at h
  | some a => exact congrArg some (Bool.eq_iff_iff.mpr ((solve_exact h).trans (Signals.solve_exact old).symm))

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PairDenials
