
import DirectLabelOptimal
import DirectCoverageExact
import BicliqueCoverageCap

namespace CanonicalResidual.Coverage.DirectRecognition

open Cslib.Logic.PL Cslib.Complexity
open SemanticSupport ProjectionWidth
open ConflictTransversal ConflictTransversal.ClassRelaxation
open ChoiceCapacity.Transversal.Deficit

def blockedBase (f : CNF Nat) : Bool := BinaryAffine.blocked (ChoiceLearning.context f).1 []

theorem base_blocked_iff (f : CNF Nat) :
    blockedBase f = true ↔ ¬ (BinaryAffine.binaryCore f).Satisfiable := by
  change BinaryAffine.blocked (BinaryAffine.summary (BinaryAffine.binaryCore f) (BinaryAffine.boundary f)) [] = true ↔ _
  rw [BinaryAffine.summary_blocks_iff (BinaryAffine.binaryCore_width f) (by simp)]
  simp [BoundaryStates.Fits,CNF.Satisfiable]

private theorem base_live {f : CNF Nat} (guard : blockedBase f = false) :
    (BinaryAffine.binaryCore f).Satisfiable := by
  classical
  by_contra h
  rw [(base_blocked_iff f).mpr h] at guard
  contradiction

private theorem impossible_of_base {f : CNF Nat} (guard : blockedBase f = true) : ¬ f.Satisfiable := by
  rintro ⟨a,ha⟩
  refine ((base_blocked_iff f).mp guard) ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro r hr
  exact (CNF.eval_eq_true_iff ..).mp ha r (List.mem_filter.mp hr).1

/-- Decision on the residual without adding or replacing a single graph vertex or edge. -/
def solve (cap : Nat) (f : CNF Nat) : Option Bool :=
  if blockedBase f then some false
  else (recognize (directGraph f)).bind (HallProbe.Induced.solveTrim cap)

def normalizedSolve (cap : Nat) (f : CNF Nat) : Option Bool :=
  solve cap (ChoiceLearning.prepareThree 1 f)

theorem sound {cap : Nat} {f : CNF Nat} {b : Bool} (hit : solve cap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases guard : blockedBase f
  · cases report : recognize (directGraph f) with
    | none => simp [solve,guard,report] at hit
    | some q =>
      have pass : HallProbe.Induced.solveTrim cap q = some b := by
        simpa [solve,guard,report] using hit
      obtain ⟨same,shape⟩ := recognized_shape report
      rcases q with ⟨g,ls⟩
      change g = directGraph f at same
      subst g
      exact direct_core_sound (base_live guard) shape pass
  · have no := impossible_of_base guard
    have answer : b = false := by simpa [solve,guard] using hit.symm
    simp [answer,no]

theorem normalized_sound {cap : Nat} {f : CNF Nat} {b : Bool}
    (hit : normalizedSolve cap f = some b) : b = true ↔ f ∈ ThreeSAT :=
  (sound hit).trans (ChoiceLearning.prepareThree_exact 1 f)

/-- Among all possible admissible labels of the exact same rows, slots, and conflicts,
the executable labeling answers whenever any labeling would meet the supplied cap. -/
theorem returns_iff (cap : Nat) (f : CNF Nat) :
    (∃ b, solve cap f = some b) ↔ blockedBase f = true ∨
      ∃ ls : Labels, Shape (directGraph f,ls) ∧ within (directGraph f,ls) cap = true := by
  constructor
  · rintro ⟨b,hit⟩
    cases guard : blockedBase f
    · cases h : recognize (directGraph f) with
      | none => simp [solve,guard,h] at hit
      | some q =>
        obtain ⟨g,ls⟩ := q
        obtain ⟨same,shape⟩ := recognized_shape h
        change g = directGraph f at same
        subst g
        have ans : HallProbe.Induced.solveTrim cap (directGraph f,ls) = some b := by
          simpa [solve,guard,h] using hit
        exact .inr ⟨ls,shape,(BicliqueRelay.core_returns_iff _ shape _).mp ⟨b,ans⟩⟩
    · exact .inl rfl
  · rintro (guard | ⟨ls,shape,withinCap⟩)
    · exact ⟨false,by simp [solve,guard]⟩
    · cases guard : blockedBase f
      · have ok : check (directGraph f) = true := (check_exact _).mpr
          ⟨shape.bounded,DirectShape.small_components_of_shape shape⟩
        have report : recognize (directGraph f) = some (tagged (directGraph f)) := by
          simp [recognize,ok]
        have answer := (BicliqueRelay.core_returns_iff _ (recognized_shape report).2 cap).mpr
          (cap_optimal ok shape withinCap)
        obtain ⟨b,hit⟩ := answer
        exact ⟨b,by simpa [solve,guard,report] using hit⟩
      · exact ⟨false,by simp [solve,guard]⟩

theorem normalized_returns_iff (cap : Nat) (f : CNF Nat) :
    (∃ b, normalizedSolve cap f = some b) ↔
      let f' := ChoiceLearning.prepareThree 1 f
      blockedBase f' = true ∨ ∃ ls : Labels,
        Shape (directGraph f',ls) ∧ within (directGraph f',ls) cap = true :=
  returns_iff cap _

theorem k33_direct_declined : recognize (directGraph K33.formula) = none := by
  rw [none_iff,K33.literal_graph]
  exact fun ⟨ls,hit⟩ => K33.no_shape ls hit

end CanonicalResidual.Coverage.DirectRecognition

#print axioms CanonicalResidual.Coverage.DirectRecognition.normalized_sound
#print axioms CanonicalResidual.Coverage.DirectRecognition.normalized_returns_iff
