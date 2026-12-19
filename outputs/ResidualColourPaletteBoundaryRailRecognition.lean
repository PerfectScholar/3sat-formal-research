import ResidualColourPaletteBoundaryRailInvariants
import CslibFrontier.Computability.Complexity.Classes.NP.Closure

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.RailRecognition

open Cslib.Logic Cslib.Logic.PL Cslib.Complexity
open Turing.MultiTapeTM ComputableInPolyTime
open RailInvariants (Models SelfDual ExactAffineProjection majorityOp parityOp)
open BinaryRelaxation (lockedInput locked_input_width locked_monitor_sound locked_monitor_model)

set_option maxRecDepth 6500
set_option maxHeartbeats 950000

def DisturbsOr {I : Type*} (op : (I → Bool) → Bool) : Prop :=
  ∃ u v, op (fun i => u i || v i) ≠ (op u || op v)

theorem disturbs_or_iff_not_projection {I : Type*} [Finite I] {op : (I → Bool) → Bool}
    (dual : SelfDual op) (zero : op (fun _ => false) = false) :
    DisturbsOr op ↔ ¬ ∃ i, ∀ a, op a = a i := by
  classical
  let _ := Fintype.ofFinite I
  constructor
  · rintro ⟨u,v,different⟩ ⟨i,coord⟩
    exact different (by rw [coord, coord u, coord v])
  · intro nonprojection
    by_contra holds
    have disj (a b : I → Bool) : op (fun i => a i || b i) = (op a || op b) := by
      by_contra different
      exact holds ⟨a,b,different⟩
    let unit (i j : I) : Bool := decide (j = i)
    have one : op (fun _ => true) = true := (dual (fun _ => false)).trans (congrArg Bool.not zero)
    have existsUnit : ∃ i, op (unit i) = true := by
      by_contra no
      have unitsFalse (i : I) : op (unit i) = false :=
        Bool.eq_false_iff.mpr (fun hi => no ⟨i,hi⟩)
      have none (s : Finset I) : op (fun i => decide (i ∈ s)) = false := by
        induction s using Finset.induction_on with
        | empty => simpa using zero
        | @insert i s _ ih =>
          have eq : (fun j => decide (j ∈ insert i s)) = (fun j => unit i j || decide (j ∈ s)) :=
            funext fun j => by simp [unit,Finset.mem_insert]
          rw [eq,disj,unitsFalse i,ih]
          rfl
      have all := none Finset.univ
      simp [one] at all
    obtain ⟨i, live⟩ := existsUnit
    have positive (a : I → Bool) (on : a i = true) : op a = true := by
      have same : (fun j => unit i j || a j) = a := by
        funext j
        by_cases eq : j = i
        · simp [unit,eq,on]
        · simp [unit,eq]
      have h := disj (unit i) a
      rwa [same, live, Bool.true_or] at h
    apply nonprojection
    refine ⟨i, fun a => ?_⟩
    cases val : a i with
    | true => exact positive a val
    | false =>
      have yes := positive (fun j => !a j) (by simp [val])
      rw [dual a] at yes
      cases value : op a <;> simp [value] at yes ⊢

theorem source_breaks_with_or {I : Type*} {op : (I → Bool) → Bool} (law : DisturbsOr op)
    {f : CNF Nat} (sat : f.Satisfiable) : ¬ IsPolymorphism op (Models (lockedInput f)) := by
  classical
  rintro closed
  obtain ⟨u,v,breaks⟩ := law
  choose a ha main left right using fun i => locked_monitor_model sat (u i) (v i)
  have h := locked_monitor_sound (closed a ha)
  change op (fun i => a i 0) = (op (fun i => a i 1) || op (fun i => a i 2)) at h
  rw [funext main, funext left, funext right] at h
  exact breaks h

def reduced (f : CNF Nat) : CNF Nat := RailQuotient.run (BinaryRelaxation.summaryOf f)

theorem reduced_sat (f : CNF Nat) : (reduced f).Satisfiable :=
  (RailQuotient.run_sat _).mpr (BinaryRelaxation.summary_model f)

theorem reduced_width (f : CNF Nat) : ∀ c ∈ reduced f,c.length ≤ 3 :=
  RailQuotient.run_width (observed_summary_width (BinaryRelaxation.observed_result f))

theorem reduced_halves_variables (f : CNF Nat) : 2 * (reduced f).numVars ≤ (BinaryRelaxation.summaryOf f).numVars :=
  (RailQuotient.observed_variable_savings (locked_input_width f) (BinaryRelaxation.observed_result f)).2.2

attribute [local irreducible] ComputableInPolyTime RailQuotient.run BinaryRelaxation.summaryOf in
theorem reduced_poly : ComputableInPolyTime reduced encCNF encCNF := by
  change ComputableInPolyTime (RailQuotient.run ∘ BinaryRelaxation.summaryOf) encCNF encCNF
  exact RailQuotient.run_poly.comp BinaryRelaxation.summary_poly

theorem preservation_iff_unsat {I : Type*} {op : (I → Bool) → Bool} (dual : SelfDual op)
    (zero : op (fun _ => false) = false) (law : DisturbsOr op) (f : CNF Nat) :
    IsPolymorphism op (Models (reduced f)) ↔ ¬f.Satisfiable := by
  have const (b : Bool) : op (fun _ => b) = b := by
    cases b
    · exact zero
    · exact (dual (fun _ => false)).trans (congrArg Bool.not zero)
  constructor
  · intro closed sat
    have same := RailInvariants.observed_quotient_invariant dual (locked_input_width f) (BinaryRelaxation.observed_result f)
    exact source_breaks_with_or law sat (same.mp closed)
  · intro no
    apply (RailInvariants.run_invariant dual _).mpr
    intro a models
    obtain ⟨first, good⟩ := BinaryRelaxation.summary_model f
    have eq (x : Nat) (hx : x ∈ (BinaryRelaxation.summaryOf f).vars) : op (fun i => a i x) = first x :=
      (congrArg op (funext fun i => BinaryRelaxation.unsat_summary_unique no (a i) first (models i) good x hx)).trans
        (const (first x))
    exact (CNF.eval_congr eq).trans good

theorem nonprojection_iff_unsat {I : Type*} [Finite I] {op : (I → Bool) → Bool} (dual : SelfDual op)
    (zero : op (fun _ => false) = false) (nonprojection : ¬ ∃ i, ∀ a, op a = a i) (f : CNF Nat) :
    IsPolymorphism op (Models (reduced f)) ↔ ¬f.Satisfiable :=
  preservation_iff_unsat dual zero ((disturbs_or_iff_not_projection dual zero).mpr nonprojection) f

theorem majority_disturbs_or : DisturbsOr majorityOp :=
  ⟨![true,false,false], ![false,true,false], by decide +kernel⟩

theorem parity_disturbs_or : DisturbsOr parityOp :=
  ⟨![true,false,true], ![false,true,true], by decide +kernel⟩

theorem reduced_binary_iff (f : CNF Nat) :
    AnchorRigidity.ExactBinaryProjection (reduced f) ↔ ¬f.Satisfiable :=
  (RailSemantics.binary_projection_iff_majority _).trans ((RailInvariants.majority_iff _).symm.trans
    (preservation_iff_unsat RailInvariants.majority_dual rfl majority_disturbs_or f))

theorem reduced_affine_iff (f : CNF Nat) : ExactAffineProjection (reduced f) ↔ ¬f.Satisfiable :=
  (RailInvariants.affine_projection_iff _).trans
    (preservation_iff_unsat RailInvariants.parity_dual rfl parity_disturbs_or f)

def EitherExact (s : CNF Nat) : Prop := AnchorRigidity.ExactBinaryProjection s ∨ ExactAffineProjection s

theorem either_iff_unsat (f : CNF Nat) : EitherExact (reduced f) ↔ ¬f.Satisfiable := by
  unfold EitherExact
  rw [reduced_binary_iff,reduced_affine_iff,or_self]

def Language : Set (CNF Nat) := {s | EitherExact s}

theorem either_coNP_hard : coNPHard encCNF Language :=
  CookLevin.UNSAT_coNPComplete.2.trans
    ⟨reduced, reduced_poly, fun f => mem_UNSAT.trans (either_iff_unsat f).symm⟩

theorem affine_mem_coNP : {s | ExactAffineProjection s} ∈ coNP encCNF := by
  let mix (a b c : Bool) := (a ^^ b) ^^ c
  have same : {s | ExactAffineProjection s} = {s | SemanticBinary.TernaryClosed mix s} := by
    ext f
    change ExactAffineProjection f ↔ SemanticBinary.TernaryClosed mix f
    rw [RailInvariants.affine_projection_iff]
    constructor
    · intro closed a b c ha hb hc
      have yes := closed ![a,b,c] (by intro i; fin_cases i <;> assumption)
      exact yes
    · intro closed a ha
      exact closed (a 0) (a 1) (a 2) (ha 0) (ha 1) (ha 2)
  rw [same]
  apply SemanticBinary.ternary_mem_coNP mix
  let tail := encPair encBool encBool
  let input := encPair encBool tail
  let a := fst encBool tail
  let b := (fst encBool encBool).comp (snd encBool tail)
  let c := (snd encBool encBool).comp (snd encBool tail)
  change ComputableInPolyTime (fun b : Bool × Bool × Bool => mix b.1 b.2.1 b.2.2) input encBool
  exact bool_xor.comp ((bool_xor.comp (a.prod b)).prod c)

theorem either_coNP_complete : coNPComplete encCNF Language := by
  have eq : Language = BinaryRecognition.Language ∪ {s | ExactAffineProjection s} := rfl
  refine ⟨?_,either_coNP_hard⟩
  rw [eq]
  exact union_mem_coNP BinaryRecognition.language_coNPComplete.1 affine_mem_coNP

theorem P_eq_NP_of_reduced_recognizer (recognize : CNF Nat → Bool)
    (poly : ComputableInPolyTime recognize encCNF encBool)
    (correct : ∀ f, recognize (reduced f) = true ↔ EitherExact (reduced f))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  apply CookLevin.SAT_npComplete.P_eq_NP_of_mem_P ?_ enc
  refine mem_P.mpr ⟨fun f => !recognize (reduced f), bool_not.comp (poly.comp reduced_poly), ?_⟩
  intro f
  have right := (correct f).trans (either_iff_unsat f)
  constructor
  · intro sat
    have off : recognize (reduced f) = false :=
      Bool.eq_false_iff.mpr (fun hit => right.mp hit (mem_SAT.mp sat))
    simp [off]
  · intro bit
    by_contra fail
    have on := right.mpr (fun yes => fail (mem_SAT.mpr yes))
    simp only [on,Bool.not_true,Bool.false_eq_true] at bit

private def input (sign : Bool) : CNF Nat := [[(0,true)],[(0,sign)]]

theorem matched_controls :
    (reduced (input false)).Satisfiable ∧ (reduced (input true)).Satisfiable ∧
    AnchorRigidity.ExactBinaryProjection (reduced (input false)) ∧ ExactAffineProjection (reduced (input false)) ∧
    ¬ AnchorRigidity.ExactBinaryProjection (reduced (input true)) ∧ ¬ ExactAffineProjection (reduced (input true)) := by
  have no : ¬(input false).Satisfiable := by
    rintro ⟨a,yes⟩
    cases value : a 0 <;> simp [input,CNF.eval_cons,Clause.eval_cons,Literal.eval,value] at yes
  have sat : (input true).Satisfiable := ⟨fun _ => true,by decide +kernel⟩
  exact ⟨reduced_sat _,reduced_sat _,(reduced_binary_iff _).mpr no,(reduced_affine_iff _).mpr no,
    fun exactRows => (reduced_binary_iff _).mp exactRows sat,fun exactRows => (reduced_affine_iff _).mp exactRows sat⟩

end CanonicalResidual.ColourApexFold.PaletteBoundary.RailRecognition
