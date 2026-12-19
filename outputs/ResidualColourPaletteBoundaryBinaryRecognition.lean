import ResidualColourPaletteBoundaryAnchorRigidity
import ResidualSemanticBinaryVerifier

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.BinaryRecognition

open Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Complexity
open BoundaryStates (MajorityClosed)
open AnchorRigidity (ExactBinaryProjection)
open GuardedCoreProjection (Projects modelTable)
open TerminalPadding.PairBank.Choice

set_option maxRecDepth 6000
set_option maxHeartbeats 750000

def source (f : CNF Nat) : CNF Nat := SemanticBinary.native (toThreeSAT f)

theorem source_width (f : CNF Nat) : ∀ c ∈ source f,c.length ≤ 3 :=
  SemanticBinary.guarded_width _

theorem source_model (f : CNF Nat) : (source f).eval (fun _ => false) = true :=
  SemanticBinary.zero_model _

theorem source_majority_iff (f : CNF Nat) :
    MajorityClosed (fun a => (source f).eval a = true) ↔ ¬ f.Satisfiable := by
  have normalizes : toThreeSAT f ∈ ThreeSAT ↔ f.Satisfiable :=
    (mem_ThreeSAT_toThreeSAT_iff f).trans mem_SAT
  have gate := SemanticBinary.native_iff (toThreeSAT f)
  constructor
  · intro closed sat
    exact (gate.mp ⟨source_width f,source_model f,closed⟩) (normalizes.mpr sat)
  · intro unsat
    exact (gate.mpr (fun sat => unsat (normalizes.mp sat))).2.2

theorem source_poly : ComputableInPolyTime source encCNF encCNF :=
  SemanticBinary.native_poly.comp computableInPolyTime_toThreeSAT

def summaryOf (f : CNF Nat) : CNF Nat := (observedSummary (AnchorRigidity.pad (source f))).getD [[]]

theorem observed_result (f : CNF Nat) :
    observedSummary (AnchorRigidity.pad (source f)) = some (summaryOf f) := by
  obtain ⟨s,hit⟩ := AnchorRigidity.padded_observation_total (source_width f)
  simp [summaryOf,hit]

theorem summary_width (f : CNF Nat) : ∀ c ∈ summaryOf f,c.length ≤ 3 :=
  observed_summary_width (observed_result f)

theorem summary_model (f : CNF Nat) : (summaryOf f).Satisfiable := by
  apply (observed_summary_exact (observed_result f)).mpr
  exact ⟨fun _ => false,(AnchorRigidity.pad_eval _ _).trans (source_model f)⟩

theorem summary_exact (f : CNF Nat) : ExactBinaryProjection (summaryOf f) ↔ ¬ f.Satisfiable :=
  (AnchorRigidity.actual_padded_binary_iff (source_width f) (observed_result f)).trans (source_majority_iff f)

attribute [local irreducible] ComputableInPolyTime encOption observedSummary source AnchorRigidity.pad in
theorem summary_poly : ComputableInPolyTime summaryOf encCNF encCNF :=
  optionGetDWithInput (AnchorRigidity.padded_observation_poly.comp source_poly) (const (encOut := encCNF) [[]])

def Language : Set (CNF Nat) := {s | ExactBinaryProjection s}

theorem unsat_reduces : PolyTimeReducible encCNF encCNF UNSAT Language :=
  ⟨summaryOf,summary_poly,fun f => mem_UNSAT.trans (summary_exact f).symm⟩

theorem language_coNPHard : coNPHard encCNF Language :=
  CookLevin.UNSAT_coNPComplete.2.trans unsat_reduces

theorem language_coNPComplete : coNPComplete encCNF Language := by
  have eq : Language = SemanticBinary.MajorityLanguage := by
    ext f
    exact RailSemantics.binary_projection_iff_majority f
  exact ⟨eq.symm ▸ SemanticBinary.majority_mem_coNP,language_coNPHard⟩

theorem exact_projection_quadratic {s : CNF Nat} (yes : ExactBinaryProjection s) :
    let names := s.vars.dedup
    ∃ b : CNF Nat,b.vars ⊆ names ∧ (∀ r ∈ b,r.length ≤ 2) ∧
      b.length ≤ 1 + 2 * names.length + 4 * names.length ^ 2 ∧ ∀ a,b.eval a = s.eval a := by
  let names := s.vars.dedup
  have scope : names ⊆ s.vars := fun _ h => List.mem_dedup.mp h
  have self (a : Nat → Bool) : Projects s names a ↔ s.eval a = true := by
    constructor
    · rintro ⟨v,hit,agree⟩
      exact (CNF.eval_congr (fun x hx => agree x (List.mem_dedup.mpr hx))).symm.trans hit
    · intro hit
      exact ⟨a,hit,fun _ _ => rfl⟩
  have sameMajority := (RailSemantics.binary_projection_iff_majority s).mp yes
  have projected : MajorityClosed (Projects s names) := by
    intro a b c ha hb hc
    exact (self _).mpr (sameMajority _ _ _ ((self _).mp ha) ((self _).mp hb) ((self _).mp hc))
  let b := BinaryCoreSummary.summary (modelTable s) names
  have exactRows := (BinaryCoreSummary.exactCheck_iff s names scope).mp
    (BinaryCoreSummary.exact_if_majority s names scope projected)
  refine ⟨b,BinaryCoreSummary.summary_scope _ _,BinaryCoreSummary.summary_width _ _,?_,?_⟩
  · exact BinaryCoreSummary.summary_length _ _
  · intro a
    exact Bool.eq_iff_iff.mpr ((exactRows a).trans (self a))

theorem exact_projection_cubic_bits {s : CNF Nat} (yes : ExactBinaryProjection s) :
    let n := (encCNF s).length
    ∃ b : CNF Nat,(∀ r ∈ b,r.length ≤ 2) ∧ (∀ a,b.eval a = s.eval a) ∧
      (encCNF b).length ≤ (1 + 2 * n + 4 * n ^ 2) * (16 * n + 21) := by
  obtain ⟨b,scope,width,rows,same⟩ := exact_projection_quadratic yes
  let n := (encCNF s).length
  let lit := encPair encNat encBool
  let row := encList lit
  have names : s.vars.dedup.length ≤ n :=
    (List.dedup_sublist s.vars).length_le.trans (SAT.length_vars_le s)
  have rowBudget : b.length ≤ 1 + 2 * n + 4 * n ^ 2 := rows.trans
    (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 2 names) 1)
      (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left names 2)))
  have rowBits (r : Clause Nat) (hr : r ∈ b) : (row r).length ≤ 2 * (4 * n + 5) := by
    have litBits (l : Literal Nat) (hl : l ∈ r) : (lit l).length ≤ 2 * n + 2 := by
      have inSource : l.1 ∈ s.vars := List.mem_dedup.mp (scope (CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩))
      obtain ⟨c,hc,b,hit⟩ := CNF.mem_vars.mp inSource
      have bounded : (encNat l.1).length ≤ n := by
        calc
          _ ≤ (lit (l.1,b)).length := length_le_encPair_left encNat encBool _
          _ ≤ (row c).length := length_le_encList_of_mem lit hit
          _ ≤ n := length_le_encList_of_mem row hc
      change (encPair encNat encBool l).length ≤ 2 * n + 2
      rw [length_encPair]
      simp only [encBool_apply,List.length_singleton]
      omega
    calc
      _ ≤ r.length * (2 * (2 * n + 2) + 1) := length_encList_le lit r litBits
      _ = r.length * (4 * n + 5) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (width r hr)
  refine ⟨b,width,same,?_⟩
  change (encList row b).length ≤ (1 + 2 * n + 4 * n ^ 2) * (16 * n + 21)
  calc
    _ ≤ b.length * (2 * (2 * (4 * n + 5)) + 1) := length_encList_le row b rowBits
    _ = b.length * (16 * n + 21) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ rowBudget

theorem P_eq_NP_of_summary_recognizer (recognize : CNF Nat → Bool)
    (poly : ComputableInPolyTime recognize encCNF encBool)
    (correct : ∀ f,recognize (summaryOf f) = true ↔ ExactBinaryProjection (summaryOf f))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  apply CookLevin.SAT_npComplete.P_eq_NP_of_mem_P ?_ enc
  refine mem_P.mpr ⟨fun f => !recognize (summaryOf f),bool_not.comp (poly.comp summary_poly),?_⟩
  intro f
  have matchAnswer := (correct f).trans (summary_exact f)
  constructor
  · intro sat
    have off : recognize (summaryOf f) = false :=
      Bool.eq_false_iff.mpr (fun hit => matchAnswer.mp hit (mem_SAT.mp sat))
    simp [off]
  · intro bit
    by_contra fail
    have hit := matchAnswer.mpr (fun yes => fail (mem_SAT.mpr yes))
    simp only [hit,Bool.not_true,Bool.false_eq_true] at bit

private def control (b : Bool) : CNF Nat := [[(0,true)],[(0,b)]]

theorem matched_controls :
    (summaryOf (control false)).Satisfiable ∧ (summaryOf (control true)).Satisfiable ∧
      ExactBinaryProjection (summaryOf (control false)) ∧ ¬ ExactBinaryProjection (summaryOf (control true)) := by
  have conflict : ¬ (control false).Satisfiable := by
    rintro ⟨a,yes⟩
    cases h : a 0 <;> simp [control,CNF.eval_cons,Clause.eval_cons,Literal.eval,h] at yes
  have model : (control true).Satisfiable := ⟨fun _ => true,by decide +kernel⟩
  exact ⟨summary_model _,summary_model _,(summary_exact _).mpr conflict,
    fun yes => (summary_exact _).mp yes model⟩

end CanonicalResidual.ColourApexFold.PaletteBoundary.BinaryRecognition
