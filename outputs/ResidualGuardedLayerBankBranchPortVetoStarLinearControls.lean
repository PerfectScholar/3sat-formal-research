import ResidualGuardedLayerBankBranchPortVetoStarLinearSkip
import ResidualSignedIncidenceCoreHardness

namespace CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.PortFactor.Ternary.VetoPair.Star.Linear

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PinSummary.ExteriorScope.GuardMiddleCut
open TwoTerminal
open TwoTerminal.SignedIncidence

set_option maxHeartbeats 750000

private theorem toCore_nonempty (f : CNF Nat) : (Components.toCore f).1 ≠ [] := by
  obtain ⟨r,used⟩ := List.exists_mem_of_ne_nil _ (StarConsequences.LinearEncoding.reduce_linear f).2
  have source := List.mem_map_of_mem (f := Clause.relabel ThreeBoundaryPadding.source) used
  have padded : r.relabel ThreeBoundaryPadding.source ∈
      ThreeBoundaryPadding.pad 0 (StarConsequences.LinearEncoding.reduce f) :=
    List.mem_append_left _ source
  have retained : r.relabel ThreeBoundaryPadding.source ∈ (Components.toCore f).1 := List.mem_dedup.mpr padded
  intro none
  exact List.not_mem_nil (none ▸ retained)

theorem core_image_still_open (f : CNF Nat) :
    solve ((Components.toCore f).1) = none ∧ ((Components.toCore f).1.Satisfiable ↔ f ∈ EUThreeSAT) :=
  ⟨solve_declines (of_linear (Components.toCore f).2.1) (toCore_nonempty f),Components.toCore_correct f⟩

def openSAT : Set (CNF Nat) :=
  {f | (∀ r ∈ f,r.length ≤ 3) ∧ solve f = none ∧ f.Satisfiable}

private def openCheck (f : CNF Nat) : Bool := StarConsequences.widthCheck f && (solve f == none)

private theorem openCheck_exact (f : CNF Nat) :
    openCheck f = true ↔ (∀ r ∈ f,r.length ≤ 3) ∧ solve f = none := by
  simp [openCheck,StarConsequences.widthCheck,List.all_eq_true]

private theorem openCheck_poly : ComputableInPolyTime openCheck encCNF encBool :=
  bool_and' (computableInPolyTime_all_length_le 3) (beq solve_poly (const none))

theorem openSAT_complete : NPComplete encCNF openSAT := by
  have hard : NPHard encCNF openSAT := by
    have poly : ComputableInPolyTime (fun f => (Components.toCore f).1) encCNF encCNF :=
      Components.toCore_poly.of_enc_eq (fun _ => rfl)
    apply EUThreeSAT_npHard.trans
    refine ⟨fun f => (Components.toCore f).1,poly,?_⟩
    intro f
    have core := core_image_still_open f
    have width (r : Clause Nat) (used : r ∈ (Components.toCore f).1) : r.length ≤ 3 :=
      ((Components.toCore f).2.1.1 r used).1.le
    exact ⟨fun yes => ⟨width,core.1,core.2.mpr yes⟩,fun h => core.2.mp h.2.2⟩
  have upper : PolyTimeReducible encCNF encCNF openSAT ThreeSAT := by
    refine ⟨fun f => if openCheck f then f else ([[]] : CNF Nat),openCheck_poly.ite id' (const [[]]),?_⟩
    intro f
    cases h : openCheck f with
    | true =>
      have spec := (openCheck_exact f).mp h
      change _ ↔ (if openCheck f then f else [[]]) ∈ ThreeSAT
      rw [h,ite_eq_left rfl]
      exact ⟨fun yes => ⟨yes.1,yes.2.2⟩,fun yes => ⟨spec.1,spec.2,yes.2⟩⟩
    | false =>
      have no : ¬ ((∀ r ∈ f,r.length ≤ 3) ∧ solve f = none) := fun valid =>
        Bool.false_ne_true (h.symm.trans ((openCheck_exact f).mpr valid))
      have notOpen : f ∉ openSAT := fun yes => no ⟨yes.1,yes.2.1⟩
      simp [h,notOpen,ThreeSAT,CNF.Satisfiable,CNF.eval_cons]
  exact ⟨upper.mem_NP ThreeSAT_npComplete.1,hard⟩

theorem P_eq_NP_if_open_decided (ask : CNF Nat → Bool) (native : ComputableInPolyTime ask encCNF encBool)
    (correct : ∀ f, (∀ r ∈ f,r.length ≤ 3) → solve f = none → (ask f = true ↔ f.Satisfiable))
    {X : Type} (enc : X ↪ List Bool) : P enc = NP enc := by
  have mem : openSAT ∈ P encCNF := by
    refine mem_P.mpr ⟨fun f => openCheck f && ask f,bool_and' openCheck_poly native,?_⟩
    intro f
    rw [Bool.and_eq_true,openCheck_exact]
    change ((∀ r ∈ f,r.length ≤ 3) ∧ solve f = none ∧ f.Satisfiable) ↔
      ((∀ r ∈ f,r.length ≤ 3) ∧ solve f = none) ∧ ask f = true
    exact ⟨fun yes => ⟨⟨yes.1,yes.2.1⟩,(correct f yes.1 yes.2.1).mpr yes.2.2⟩,
      fun yes => ⟨yes.1.1,yes.1.2,(correct f yes.1.1 yes.1.2).mp yes.2⟩⟩
  exact openSAT_complete.P_eq_NP_of_mem_P mem enc

def paired (bit : Bool) : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(0,bit),(1,bit),(2,false)]]

theorem same_supports :
    (paired false).map (fun r => r.map Prod.fst) = (paired true).map (fun r => r.map Prod.fst) := rfl

theorem opposite_rows_nonlinear : ¬ HornPair.LinearThree (paired false) := by
  intro shape
  have small := shape.2 [(0,true),(1,true),(2,true)] (by decide)
    [(0,false),(1,false),(2,false)] (by decide) (by decide)
  have three : (DistinctSupports.support ([(0,true),(1,true),(2,true)] : Clause Nat) ∩
      DistinctSupports.support ([(0,false),(1,false),(2,false)] : Clause Nat)).card = 3 := by decide +kernel
  omega

theorem control_skips : shapeCheck (paired false) = true ∧ solve (paired false) = none :=
  ⟨by decide +kernel,solve_declines ((shapeCheck_exact _).mp (by decide +kernel)) (by decide +kernel)⟩

theorem changed_pair_learned : shapeCheck (paired true) = false ∧
    [(0,true),(1,true)] ∈ grow (setup (paired true)) [] := by
  refine ⟨by decide +kernel,?_⟩
  have width : ∀ r ∈ paired true,r.length ≤ 3 := by
    have pass : StarConsequences.widthCheck (paired true) = true := by decide +kernel
    simpa [StarConsequences.widthCheck,List.all_eq_true] using pass
  apply (grow_mem width (List.nil_subset _) _).mpr
  refine ⟨by decide +kernel,Or.inr ⟨(0,true),by decide +kernel,Or.inr ⟨(1,true),rfl⟩,?_⟩⟩
  intro a _ both
  have whole : star (paired true) (0,true) = paired true := by decide +kernel
  rw [whole] at both
  cases a0 : a 0 <;> cases a1 : a 1 <;> cases a2 : a 2 <;>
    simp_all [paired,CNF.eval_cons,Clause.eval_cons,Clause.eval_nil,Literal.eval]

end CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.PortFactor.Ternary.VetoPair.Star.Linear
