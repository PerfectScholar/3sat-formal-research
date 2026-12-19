import ResidualAffineBoundarySyndromeGuardPathChoiceDominanceNative
import ResidualAffineBoundarySyndromeGuardPathOneMiddleSerialNative

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceDominance

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open OneMiddle (binaryPart widePart)
open OneMiddle.Serial (within within_exact)
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (build build_poly encOracle)

set_option maxHeartbeats 1150000
set_option maxRecDepth 4400

abbrev Frame := CNF Nat × CNF Nat

private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encList R

abbrev encFrame := encPair C C

def FixedFrame (p : Frame) : Prop :=
  (∀ r ∈ p.1, r.length ≤ 2) ∧ (∀ r ∈ p.2, r.length ≤ 3) ∧
    step (build p.1) p.2 = none

def fixedFlag (p : Frame) : Bool :=
  (p.1.all fun r => decide (r.length ≤ 2)) && within p.2 && (step (build p.1) p.2).isNone

theorem fixedFlag_exact (p : Frame) : fixedFlag p = true ↔ FixedFrame p := by
  simp [fixedFlag,FixedFrame,List.all_eq_true,within_exact,and_assoc]

private theorem bound_poly (n : Nat) :
    ComputableInPolyTime (fun f : CNF Nat => f.all (fun r => decide (r.length ≤ n))) C B :=
  allWithInput (test := fun (_ : CNF Nat) r => decide (r.length ≤ n))
    id' (unary_le' ((length_list L).comp (snd C R)) (const n))

theorem fixedFlag_poly : ComputableInPolyTime fixedFlag encFrame B := by
  let run := step_poly.comp ((build_poly.comp (fst C C)).prod (snd C C))
  have empty : ComputableInPolyTime (fun p : Frame => (step (build p.1) p.2).isNone) encFrame B :=
    (bool_not.comp (optionIsSome run)).of_enc_eq (fun p => by
      cases h : step (build p.1) p.2 <;> simp [Function.comp_apply,h])
  exact bool_and' (bool_and' ((bound_poly 2).comp (fst C C)) ((bound_poly 3).comp (snd C C))) empty

def prepare (f : CNF Nat) : Frame :=
  let base := binaryPart f
  (base,close (build base) (widePart f))

theorem prepare_fixed {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3) : FixedFrame (prepare f) := by
  have wide : ∀ r ∈ widePart f, r.length ≤ 3 := fun r hr => width r (List.mem_filter.mp hr).1
  exact ⟨OneMiddle.binaryPart_width f,close_width wide,close_fixed ..⟩

theorem prepare_exact (f : CNF Nat) : Model (prepare f).1 (prepare f).2 ↔ f.Satisfiable :=
  (close_exact (OneMiddle.binaryPart_width f)).trans (exists_congr (OneMiddle.partition_exact f))

private theorem prepare_poly : ComputableInPolyTime prepare C encFrame := by
  have narrow : ComputableInPolyTime OneMiddle.narrow R B :=
    (unary_le' (length_list L) (const 2)).of_enc_eq (fun _ => by simp only [OneMiddle.narrow])
  let base := filter narrow
  let reduced := close_poly.comp ((build_poly.comp base).prod (filter (bool_not.comp narrow)))
  exact base.prod reduced

def checked (f : CNF Nat) : Frame := if within f then prepare f else ([],[[]])

theorem checked_poly : ComputableInPolyTime checked C encFrame :=
  (bound_poly 3).ite prepare_poly (const ([],[[]]))

theorem checked_fixed (f : CNF Nat) : FixedFrame (checked f) := by
  unfold checked
  split
  · rename_i allowed
    exact prepare_fixed ((within_exact _).mp allowed)
  · exact ⟨by simp,by simp,by rfl⟩

theorem checked_exact (f : CNF Nat) : Model (checked f).1 (checked f).2 ↔ f ∈ ThreeSAT := by
  change Model (checked f).1 (checked f).2 ↔ (∀ r ∈ f, r.length ≤ 3) ∧ f.Satisfiable
  by_cases narrow : within f = true
  · rw [checked,ite_eq_left narrow, and_iff_right ((within_exact _).mp narrow)]
    exact prepare_exact f
  · have wide : ¬ ∀ r ∈ f, r.length ≤ 3 := fun width => narrow ((within_exact _).mpr width)
    simp [checked,narrow,wide,Model,CNF.eval_cons,Clause.eval_nil]

def Language : Set Frame := {p | FixedFrame p ∧ Model p.1 p.2}

theorem language_hard : NPHard encFrame Language := by
  apply ThreeSAT_npHard.trans ⟨checked,checked_poly,?_⟩
  intro f
  change f ∈ ThreeSAT ↔ FixedFrame (checked f) ∧ Model (checked f).1 (checked f).2
  rw [and_iff_right (checked_fixed f)]
  exact (checked_exact f).symm

def recover (p : Frame) : CNF Nat := if fixedFlag p then p.1 ++ p.2 else [[]]

theorem recover_poly : ComputableInPolyTime recover encFrame C :=
  fixedFlag_poly.ite (listAppend' (fst C C) (snd C C)) (const [[]])

theorem recover_exact (p : Frame) : recover p ∈ ThreeSAT ↔ p ∈ Language := by
  change ((∀ r ∈ recover p,r.length ≤ 3) ∧ (recover p).Satisfiable) ↔ FixedFrame p ∧ Model p.1 p.2
  by_cases valid : fixedFlag p = true
  · have fixed := (fixedFlag_exact p).mp valid
    have small : ∀ r ∈ p.1 ++ p.2,r.length ≤ 3 := by
      intro r hr
      exact (List.mem_append.mp hr).elim (fun h => (fixed.1 r h).trans (by decide)) (fixed.2.1 r)
    rw [recover,ite_eq_left valid,and_iff_right small,and_iff_right fixed]
    simp [CNF.Satisfiable,Model,CNF.eval_append,Bool.and_eq_true]
  · have invalid : ¬ FixedFrame p := fun h => valid ((fixedFlag_exact p).mpr h)
    simp [recover,valid,invalid,CNF.Satisfiable,CNF.eval_cons,Clause.eval_nil]

theorem language_complete : NPComplete encFrame Language := by
  have back : PolyTimeReducible encFrame C Language ThreeSAT :=
    ⟨recover,recover_poly,fun p => (recover_exact p).symm⟩
  exact ⟨back.mem_NP ThreeSAT_npComplete.1,language_hard⟩

theorem P_eq_NP_of_fixed_decider (ask : Frame → Bool)
    (time : ComputableInPolyTime ask encFrame B)
    (correct : ∀ p, FixedFrame p → (ask p = true ↔ Model p.1 p.2))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (ask ∘ checked) (time.comp checked_poly) _ enc
  intro f
  exact (correct _ (checked_fixed f)).trans (checked_exact f)

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceDominance
