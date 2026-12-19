import ResidualColourPaletteBoundaryGateWitnessBinaryFeedbackNative

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay.PrivateBlockers.Joint.Refutation.Synchronized.Pinned.ConditionalBinary.Feedback.Controls

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (build vertices)
open CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.Shortening (Lit)

set_option maxRecDepth 20000
set_option maxHeartbeats 5500000

def pos (n : Nat) : Lit := (n,true)
def neg (n : Nat) : Lit := (n,false)

def splitSquare : CNF Nat :=
  [[pos 0,pos 1,pos 2],[pos 0,pos 1,neg 2],
   [pos 0,neg 1,pos 3],[pos 0,neg 1,neg 3],
   [neg 0,pos 1,pos 4],[neg 0,pos 1,neg 4],
   [neg 0,neg 1,pos 5],[neg 0,neg 1,neg 5]]

def squareBase : Input := (([],build ([] : CNF Nat)),splitSquare)

def auxiliary : Clause Nat :=
  [pos 2,neg 2,pos 3,neg 3,pos 4,neg 4,pos 5,neg 5]

def original (q : Query) : Pinned.Query := ((q.1.1.2,q.1.2),q.2)

def initialPool (q : Query) : Clause Nat := Pinned.seed (original q)

def quiet (q : Query) : Prop :=
  let pool := initialPool q
  let rows := projection q pool
  Pinned.sweep (original q).1 pool = pool ∧
    ConditionalBinary.sweep q pool = pool ∧
    (overlay q rows).1 = false ∧ covered (overlay q rows,rows) = false

instance (q : Query) : Decidable (quiet q) := by unfold quiet; infer_instance

theorem quiet_answer {q : Query} (checked : quiet q) : answer q = none := by
  obtain ⟨old,new,sat,uncovered⟩ := checked
  have pClose : Pinned.close (original q) = initialPool q := Function.iterate_fixed old _
  have qClose : ConditionalBinary.close q = initialPool q := by
    change ((ConditionalBinary.sweep q)^[Closure.alphabetCount q.1.2]
      (Pinned.close (original q))) = initialPool q
    rw [pClose,Function.iterate_fixed new]
  simp only [answer,finalRows,qClose,sat,uncovered,Bool.false_eq_true,ite_false]

theorem square_unsat : ¬ splitSquare.Satisfiable := by
  rintro ⟨a,model⟩
  cases h0 : a 0 <;> cases h1 : a 1 <;>
    simp [splitSquare,CNF.eval_cons,Clause.eval_cons,Literal.eval,pos,neg,h0,h1] at model

theorem thin_square : thinPart splitSquare = [] := by decide +kernel

theorem auxiliary_quiet : ∀ l ∈ auxiliary,quiet (squareBase,l) := by
  decide +kernel

theorem auxiliary_answer {l : Lit} (seen : l ∈ auxiliary) : answer (squareBase,l) = none :=
  quiet_answer (auxiliary_quiet l seen)

theorem each_row_has_auxiliary : ∀ r ∈ splitSquare,∃ l ∈ auxiliary,l ∈ r := by
  decide +kernel

theorem prior_direct_declines : ConditionalBinary.direct splitSquare = none := by
  have notPos : positive (reports squareBase) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨_,_,yes⟩ := positive_exact.mp h
    have thin : ∀ r ∈ squareBase.1.1,r.length ≤ 2 := by simp [squareBase]
    obtain ⟨a,_,model,_⟩ := answer_true thin yes
    exact square_unsat ⟨a,model⟩
  have notBlocked : blocked (reports squareBase,splitSquare) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨r,hr,hits⟩ := List.any_eq_true.mp h
    obtain ⟨l,inAux,inRow⟩ := each_row_has_auxiliary r hr
    have no := (dead_exact.mp (List.all_eq_true.mp hits l inRow)).2
    rw [auxiliary_answer inAux] at no
    contradiction
  have verdict : conclude (reports squareBase,splitSquare) = none := by
    simp only [conclude,notPos,notBlocked,Bool.false_eq_true,ite_false]
  simpa [ConditionalBinary.direct,solveInput,squareBase,thin_square] using verdict

theorem initial_base {f : CNF Nat} (thin : thinPart f = []) :
    input (f,catalogue f) = (([],build ([] : CNF Nat)),f) := by
  have no : learned (f,catalogue f) = [] := List.eq_nil_iff_forall_not_mem.mpr fun r has => by
    obtain ⟨e,known,missing,_⟩ := learned_exact.mp has
    exact missing known
  simp [input,background,thin,no]

theorem feedback_of_force {f : CNF Nat} (thin : thinPart f = []) {x y : Lit}
    (liveX : x ∈ vertices f) (liveY : y ∈ vertices f)
    (got : forced ((([],build ([] : CNF Nat)),f),x) y = true) :
    [x.negate,y] ∈ snapshot f := by
  change learnedRow (x,y) ∈ snapshot f
  apply snapshot_contains_first (catalogue_exact.mpr ⟨liveX,liveY⟩)
  rw [initial_base thin]
  exact certified_exact.mpr ⟨liveX,got⟩

def losesAll (q : Query) : Prop :=
  let pool := initialPool q
  Pinned.sweep (original q).1 pool = pool ∧
    ConditionalBinary.sweep q pool = [] ∧ 0 < Closure.alphabetCount q.1.2

instance (q : Query) : Decidable (losesAll q) := by unfold losesAll; infer_instance

theorem close_empty {q : Query} (all : losesAll q) : ConditionalBinary.close q = [] := by
  obtain ⟨old,emptied,fuel⟩ := all
  have pre : Pinned.close (original q) = initialPool q := Function.iterate_fixed old _
  have blank : ConditionalBinary.sweep q [] = [] := rfl
  change ((ConditionalBinary.sweep q)^[Closure.alphabetCount q.1.2]
    (Pinned.close (original q))) = []
  obtain ⟨n,step⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt fuel)
  rw [pre,step,Function.iterate_succ_apply,emptied,Function.iterate_fixed blank]

theorem square_positive_pin_loses_all : losesAll (squareBase,pos 0) := by decide +kernel
theorem square_negative_pin_loses_all : losesAll (squareBase,neg 0) := by decide +kernel

theorem square_force_both_units :
    forced (squareBase,pos 0) (neg 0) = true ∧ forced (squareBase,neg 0) (pos 0) = true := by
  constructor
  · rw [forced,finalRows,close_empty square_positive_pin_loses_all]
    decide +kernel
  · rw [forced,finalRows,close_empty square_negative_pin_loses_all]
    decide +kernel

theorem shared_square_conflict : ¬ (snapshot splitSquare).Satisfiable := by
  have p : pos 0 ∈ vertices splitSquare := by decide +kernel
  have n : neg 0 ∈ vertices splitSquare := by decide +kernel
  have killTrue := feedback_of_force thin_square p n square_force_both_units.1
  have killFalse := feedback_of_force thin_square n p square_force_both_units.2
  rintro ⟨a,model⟩
  have t := (CNF.eval_eq_true_iff ..).mp model _ killFalse
  have b := (CNF.eval_eq_true_iff ..).mp model _ killTrue
  cases pin : a 0 <;> simp [pos,neg,Std.Sat.Literal.negate,Clause.eval_cons,Literal.eval,pin] at t b

theorem feedback_square_decided : solve splitSquare = some false :=
  solve_of_background_conflict shared_square_conflict

theorem full_square_decided : run splitSquare = some false := by
  cases old : ConditionalBinary.run splitSquare with
  | none => simp [run,old,feedback_square_decided]
  | some bit =>
    cases bit
    · simp [run,old]
    · exact (square_unsat ((ConditionalBinary.run_exact old).mp rfl)).elim

def openSquare : CNF Nat := splitSquare.take 6

theorem open_square_model {a : Nat → Bool} (x : a 0 = true) (y : a 1 = true) :
    (snapshot openSquare ++ openSquare).eval a = true := by
  apply (snapshot_exact _ _).mpr
  simp [openSquare,splitSquare,CNF.eval_cons,Clause.eval_cons,Literal.eval,pos,neg,x,y]

theorem open_square_common_unit : [pos 0,pos 0] ∈ snapshot openSquare := by
  have thin : thinPart openSquare = [] := by decide +kernel
  have p : pos 0 ∈ vertices openSquare := by decide +kernel
  have n : neg 0 ∈ vertices openSquare := by decide +kernel
  have all : losesAll ((([],build ([] : CNF Nat)),openSquare),neg 0) := by decide +kernel
  have force : forced ((([],build ([] : CNF Nat)),openSquare),neg 0) (pos 0) = true := by
    rw [forced,finalRows,close_empty all]
    decide +kernel
  exact feedback_of_force thin n p force

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay.PrivateBlockers.Joint.Refutation.Synchronized.Pinned.ConditionalBinary.Feedback.Controls
