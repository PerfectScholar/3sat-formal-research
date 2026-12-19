import MinimalBoxBridge

namespace CanonicalResidual.Coverage.CoverageWorkPlan

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime SemanticSupport
open EffectiveHandoff (C O)
open ThreeGroupsOneException (Formula Domain)

/-- One transition system carries the correctness invariant and the resource
bounds. A live transition decreases the same rank used to bound execution. -/
structure Plan where
  State : Type
  encode : State ↪ List Bool
  init : Formula → State
  advance : State → State
  answer : State → Option Bool
  fuel : Formula → Nat
  rank : State → Nat
  storage : Formula → Nat
  Inv : Formula → State → Prop
  init_poly : ComputableInPolyTime init C encode
  advance_poly : ComputableInPolyTime advance encode encode
  answer_poly : ComputableInPolyTime answer encode O
  fuel_poly : ComputableInPolyTime fuel C encUnary
  storage_poly : PolyBounded (fun f : Formula => (C f).length) storage
  initial : ∀ f, Inv f (init f)
  preserved : ∀ {f s}, Inv f s → Inv f (advance s)
  bounded : ∀ {f s}, Inv f s → rank s ≤ fuel f ∧ (encode s).length ≤ storage f
  progress : ∀ {f s}, Domain f → Inv f s → answer s = none → rank (advance s) < rank s
  stable : ∀ {s b}, answer s = some b → answer (advance s) = some b
  correct : ∀ {f s b}, Domain f → Inv f s → answer s = some b → (b = true ↔ f.Satisfiable)

namespace Plan

def stateAt (p : Plan) (f : Formula) (n : Nat) : p.State := p.advance^[n] (p.init f)

theorem stateAt_succ (p : Plan) (f : Formula) (n : Nat) :
    p.stateAt f (n + 1) = p.advance (p.stateAt f n) := by
  simp [stateAt, Function.iterate_succ_apply']

theorem valid_at (p : Plan) (f : Formula) (n : Nat) :
    p.Inv f (p.stateAt f n) := by
  induction n with
  | zero => exact p.initial f
  | succ n ih => rw [p.stateAt_succ]; exact p.preserved ih

theorem rank_if_live (p : Plan) {f : Formula} (domain : Domain f) (n : Nat)
    (live : p.answer (p.stateAt f n) = none) :
    p.rank (p.stateAt f n) + n ≤ p.rank (p.init f) := by
  induction n with
  | zero => simp [stateAt]
  | succ n ih =>
    have before : p.answer (p.stateAt f n) = none := by
      cases report : p.answer (p.stateAt f n) with
      | none => rfl
      | some b =>
        rw [p.stateAt_succ, p.stable report] at live
        contradiction
    have bound := ih before
    have step := p.progress domain (p.valid_at f n) before
    rw [p.stateAt_succ]
    omega

def run (p : Plan) (f : Formula) : Option Bool := p.answer (p.stateAt f (p.fuel f))

theorem run_some (p : Plan) {f : Formula} (domain : Domain f) :
    ∃ b, p.run f = some b := by
  cases report : p.run f with
  | some b => exact ⟨b, rfl⟩
  | none =>
    have bound := p.rank_if_live domain (p.fuel f) report
    have start := (p.bounded (p.initial f)).1
    have step := p.progress domain (p.valid_at f (p.fuel f)) report
    omega

theorem run_sound (p : Plan) {f : Formula} {b : Bool}
    (domain : Domain f) (reported : p.run f = some b) : b = true ↔ f.Satisfiable :=
  p.correct domain (p.valid_at f (p.fuel f)) reported

theorem run_poly (p : Plan) : ComputableInPolyTime p.run C O :=
  p.answer_poly.comp (ComputableInPolyTime.iterate p.fuel_poly p.init_poly p.advance_poly
    p.storage_poly (fun f n _ => (p.bounded (p.valid_at f n)).2))

/-- The invariant and polynomially bounded state trajectory jointly give an
executable box that answers every residual passed on by #368. -/
def procedure (p : Plan) : MinimalBoxBridge.Procedure where
  known f := ∃ b, p.run f = some b
  run := p.run
  run_poly := p.run_poly
  sound := p.run_sound
  answers_known _ known := known

theorem no_minimal_escape (p : Plan) : ∀ f, ¬ MinimalBoxBridge.MinimalMissing p.procedure.known f :=
  MinimalBoxBridge.covers_domain_iff_no_minimal.mp (fun _ domain => p.run_some domain)

theorem P_eq_NP (p : Plan) {X : Type} (enc : X ↪ List Bool) : P enc = NP enc :=
  MinimalBoxBridge.P_eq_NP_of_no_minimal_escape p.procedure p.no_minimal_escape enc

end Plan
end CanonicalResidual.Coverage.CoverageWorkPlan

#print axioms CanonicalResidual.Coverage.CoverageWorkPlan.Plan.P_eq_NP
