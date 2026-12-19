import ResidualIncidenceClauseSquare
import SupportBlindNative

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence

open Cslib.Logic.PL Cslib.Complexity
open scoped List

set_option maxRecDepth 19500
set_option maxHeartbeats 1750000

def center (p : Mode) : Nat := (choiceIndex (median p (false,false) (false,true) (true,false))).val

def spokeTemplate (k : Fin 3) (polarity : Bool) : Relation :=
  choicePairs.filter fun c =>
    decide ((choiceIndex c.1).val < 3) && !c.2.1 &&
      (((choiceIndex c.1).val != k.val) || (polarity == c.2.2))

theorem center_range : ∀ p : Mode, center p < 3 := by decide +kernel

theorem spoke_mode_exact : ∀ (k : Fin 3) (b : Bool) (p q : Mode),
    checks (spokeTemplate k b) p q = true ↔ center p ≠ k.val := by decide +kernel

theorem each_spoke_recodes : ∀ (k : Fin 3) (b : Bool),
    ∃ p q : Mode, checks (spokeTemplate k b) p q = true := by decide +kernel

def ternaryLiteral (q : Clause Nat × Nat) (span : q.1.length = 3) (k : Fin 3) : Literal Nat :=
  q.1[k.val]'(by simpa only [span] using k.isLt)

theorem clean_spoke_template {f : CNF Nat} {q : Clause Nat × Nat} (used : q ∈ f.zipIdx)
    (span : q.1.length = 3) (unique : (q.1.map Prod.fst).Nodup) (k : Fin 3) :
    relation (build f) (clauseId q.2) (variableId (ternaryLiteral q span k).1) =
      spokeTemplate k (ternaryLiteral q span k).2 := by
  let l := ternaryLiteral q span k
  have present : l ∈ q.1 := List.getElem_mem _
  have names : l.1 ∈ localVars q.1 := List.mem_dedup.mpr (List.mem_map_of_mem present)
  unfold relation spokeTemplate
  apply List.filter_congr
  intro ⟨a,b⟩ _
  change legalPair (build f) (clauseId q.2) (variableId l.1) a b =
    (decide ((choiceIndex a).val < 3) && !b.1 && (((choiceIndex a).val != k.val) || (l.2 == b.2)))
  rw [spoke_exact used names]
  by_cases inside : (choiceIndex a).val < 3
  · have loc : (choiceIndex a).val < q.1.length := by simpa only [span] using inside
    have place : slot q.1 a = some q.1[(choiceIndex a).val] := List.getElem?_eq_getElem loc
    have same : q.1[(choiceIndex a).val].1 = l.1 ↔ (choiceIndex a).val = k.val := by
      constructor
      · intro equals
        have iBound : (choiceIndex a).val < (q.1.map Prod.fst).length := by simpa only [List.length_map] using loc
        have kBound : k.val < (q.1.map Prod.fst).length := by simpa only [List.length_map,span] using k.isLt
        have eqs : (q.1.map Prod.fst)[(choiceIndex a).val]'iBound = (q.1.map Prod.fst)[k.val]'kBound := by
          simp only [List.getElem_map]
          exact equals
        exact unique.getElem_inj_iff.mp eqs
      · intro equal
        simp only [l,ternaryLiteral,equal]
    by_cases eq : (choiceIndex a).val = k.val
    · simp [allowed,place,eq,l,ternaryLiteral]
    · have neq : q.1[(choiceIndex a).val].1 ≠ l.1 := fun h => eq (same.mp h)
      have miss : (q.1[(choiceIndex a).val].1 != l.1) = true := bne_iff_ne.mpr neq
      have other : ((choiceIndex a).val != k.val) = true := bne_iff_ne.mpr eq
      simp [allowed,place,inside,miss,other]
  · have off : slot q.1 a = none := List.getElem?_eq_none (by omega)
    simp [allowed,off,inside]

theorem no_recoding_at_ternary {f : CNF Nat} {q : Clause Nat × Nat} (used : q ∈ f.zipIdx)
    (span : q.1.length = 3) (unique : (q.1.map Prod.fst).Nodup) : ¬ ∃ w, IsRecoding (build f) w := by
  rintro ⟨w,recodes⟩
  let p := w (clauseId q.2)
  let k : Fin 3 := ⟨center p,center_range p⟩
  let l := ternaryLiteral q span k
  have hq : q.1 ∈ f := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp used)
  have hl : l ∈ q.1 := List.getElem_mem _
  have hx : l.1 ∈ f.vars := CNF.mem_vars.mpr ⟨q.1,hq,l.2,by simpa only [Prod.mk.eta] using hl⟩
  have ci : clauseId q.2 ∈ (build f).1 := List.mem_append_right _ (List.mem_map_of_mem used)
  have vi : variableId l.1 ∈ (build f).1 := List.mem_append_left _ (List.mem_map_of_mem (List.mem_dedup.mpr hx))
  have check : checks (relation (build f) (clauseId q.2) (variableId l.1)) p (w (variableId l.1)) = true := by
    apply checks_exact.mpr
    simpa only [Compatible,relation,List.mem_filter,mem_choicePairs,true_and] using
      recodes _ ci _ vi
  rw [clean_spoke_template used span unique k] at check
  exact ((spoke_mode_exact k l.2 p (w (variableId l.1))).mp check) rfl

theorem abstains_at_ternary {f : CNF Nat} {q : Clause Nat × Nat} (used : q ∈ f.zipIdx)
    (span : q.1.length = 3) (unique : (q.1.map Prod.fst).Nodup) :
    solveSquareInput (build f) = none := by
  cases hit : solveSquareInput (build f) with
  | none => rfl
  | some b =>
    have found := (solve_squared_defined (build f)).mp (by simp [hit])
    exact (no_recoding_at_ternary used span unique found).elim

def hardSource (f : CNF Nat) : CNF Nat := SupportBlindReduction.reduceThreeSAT f

theorem hard_source_clean (f : CNF Nat) (r : Clause Nat) (hr : r ∈ hardSource f) :
    r.length = 3 ∧ (r.map Prod.fst).Nodup := by
  obtain ⟨length,card⟩ := (SupportBlindReduction.reduceThreeSAT_shape f).1 r hr
  refine ⟨length,?_⟩
  apply (Multiset.toFinset_card_eq_card_iff_nodup (m := (r.map Prod.fst : Multiset Nat))).mp
  change (DistinctSupports.support r).card = (r.map Prod.fst).length
  simpa only [List.length_map,length] using card

theorem hard_source_width (f : CNF Nat) : ∀ r ∈ hardSource f, r.length ≤ 3 :=
  fun r hr => (hard_source_clean f r hr).1.le

theorem hard_source_nonempty (f : CNF Nat) : hardSource f ≠ [] := by
  have enough (g : CNF Nat) : 0 < (SupportBlindReduction.native g).length := by
    unfold SupportBlindReduction.native
    rw [List.length_append]
    have anchors : (DistinctSupportPins.pins.relabel Fin.val).length = 13 := rfl
    rw [anchors]
    omega
  have positive : 0 < (hardSource f).length := by
    unfold hardSource SupportBlindReduction.reduceThreeSAT
    split <;> exact enough _
  intro empty
  rw [empty] at positive
  exact Nat.lt_irrefl _ positive

theorem hard_source_exact (f : CNF Nat) : f ∈ ThreeSAT ↔ (hardSource f).Satisfiable :=
  (SupportBlindReduction.reduceThreeSAT_correct f).trans
    (and_iff_right (SupportBlindReduction.reduceThreeSAT_shape f))

def hardSquare (f : CNF Nat) : SquareInput := build (hardSource f)

def UnresolvedSAT : Set SquareInput := {s | (∃ a, SquareModel s a) ∧ solveSquareInput s = none}

theorem hard_square_abstains (f : CNF Nat) : solveSquareInput (hardSquare f) = none := by
  have existsRow := List.exists_mem_of_ne_nil _ (hard_source_nonempty f)
  obtain ⟨r,found⟩ := existsRow
  obtain ⟨i,position⟩ := List.mem_iff_getElem?.mp found
  have used : (r,i) ∈ (hardSource f).zipIdx := List.mem_zipIdx_iff_getElem?.mpr position
  have clean := hard_source_clean f r found
  exact abstains_at_ternary used clean.1 clean.2

theorem hard_square_exact (f : CNF Nat) : f ∈ ThreeSAT ↔ hardSquare f ∈ UnresolvedSAT := by
  have semantic := (hard_source_exact f).trans (build_exact _ (hard_source_width f)).symm
  change f ∈ ThreeSAT ↔ (∃ a, SquareModel (hardSquare f) a) ∧ solveSquareInput (hardSquare f) = none
  rw [hard_square_abstains]
  exact semantic.trans ⟨fun h => ⟨h,rfl⟩,And.left⟩

#print axioms spoke_mode_exact
#print axioms each_spoke_recodes
#print axioms clean_spoke_template
#print axioms no_recoding_at_ternary
#print axioms hard_source_clean
#print axioms hard_square_abstains
#print axioms hard_square_exact

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence
