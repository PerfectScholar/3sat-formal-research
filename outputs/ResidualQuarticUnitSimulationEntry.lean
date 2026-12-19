import ResidualQuarticUnitSimulation
import ResidualQuarticBinaryReturnNative
import ResidualSemanticSupportFloodClosureNative

namespace CanonicalResidual.FourLiteralReturn.BinaryReturn.UnitSimulation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ProjectionWidth
open CanonicalResidual.ProjectionWidth.RelativeBorder

set_option maxHeartbeats 440000

def unitLearned (f : CNF Nat) : CNF Nat :=
  ((candidates f).filter (unitRejects f)).map fun e => [e.1,e.2]

theorem unitLearned_includes {f : CNF Nat} (wide : ∀ r ∈ f, r.length ≤ 3) : learned f ⊆ unitLearned f := by
  intro r hr
  obtain ⟨e,used,rfl⟩ := List.mem_map.mp hr
  obtain ⟨candidate,old⟩ := List.mem_filter.mp used
  have distinct := Nat.ne_of_lt (mem_candidates.mp candidate).2.2
  exact List.mem_map_of_mem (List.mem_filter.mpr ⟨candidate,unitRejects_dominates wide distinct old⟩)

theorem unitLearned_entails {f : CNF Nat} {a : Nat → Bool} (model : f.eval a = true) :
    (unitLearned f).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
  exact unitRejects_entails (List.mem_filter.mp he).2 model

def unitFrame (f : CNF Nat) : CNF Nat := HornHull.binaryPart f ++ unitLearned f

theorem unitFrame_width (f : CNF Nat) : ∀ r ∈ unitFrame f,r.length ≤ 2 := by
  intro r hr
  rcases List.mem_append.mp hr with original | inferred
  · exact Obstruction.binary_width f r original
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp inferred
    exact Nat.le_refl 2

theorem unitFrame_includes {f : CNF Nat} (wide : ∀ r ∈ f, r.length ≤ 3) : frame f ⊆ unitFrame f := by
  intro r used
  exact (List.mem_append.mp used).elim (List.mem_append_left _) (fun h =>
    List.mem_append_right _ (unitLearned_includes wide h))

theorem unitFrame_entails {f : CNF Nat} {a : Nat → Bool} (model : f.eval a = true) :
    (unitFrame f).eval a = true := by
  rw [unitFrame,CNF.eval_append,Bool.and_eq_true]
  exact ⟨(CNF.eval_eq_true_iff ..).mpr (fun r hr =>
    (CNF.eval_eq_true_iff ..).mp model r (List.mem_filter.mp hr).1),unitLearned_entails model⟩

def unitReject (f : CNF Nat) : Bool := !TwoSAT.solve (unitFrame f)

theorem unitReject_iff (f : CNF Nat) : unitReject f = true ↔ ¬ (unitFrame f).Satisfiable := by
  have answer := (TwoSAT.solve_eq_true_iff _).trans (and_iff_right (unitFrame_width f))
  unfold unitReject
  cases h : TwoSAT.solve (unitFrame f) <;> simp [answer.symm,h]

theorem unitReject_sound {f : CNF Nat} (bad : unitReject f = true) : ¬ f.Satisfiable :=
  fun ⟨a,yes⟩ => (unitReject_iff f).mp bad ⟨a,unitFrame_entails yes⟩

attribute [local irreducible] unitReject reject unitFrame frame in
theorem unitReject_dominates {f : CNF Nat} (wide : ∀ r ∈ f, r.length ≤ 3) (old : reject f = true) :
    unitReject f = true := by
  apply (unitReject_iff f).mpr
  rintro ⟨a,model⟩
  exact (reject_iff f).mp old ⟨a,(CNF.eval_eq_true_iff ..).mpr fun r used =>
    (CNF.eval_eq_true_iff ..).mp model r (unitFrame_includes wide used)⟩

def unitSolve (f : CNF Nat) : Option Bool :=
  if unitReject f then some false else LiteralSelector.NAEGuardQuotient.Closure.solve f

attribute [local irreducible] unitReject LiteralSelector.NAEGuardQuotient.Closure.solve in
theorem unitSolve_exact {f : CNF Nat} {b : Bool} (found : unitSolve f = some b) :
    b = true ↔ f.Satisfiable := by
  cases h : unitReject f
  · exact LiteralSelector.NAEGuardQuotient.Closure.solve_exact (by simpa [unitSolve,h] using found)
  · have verdict : b = false := by simpa [unitSolve,h] using found.symm
    simp [verdict,unitReject_sound h]

attribute [local irreducible] unitReject reject LiteralSelector.NAEGuardQuotient.Closure.solve in
theorem unitSolve_extends {f : CNF Nat} {b : Bool} (wide : ∀ r ∈ f, r.length ≤ 3)
    (old : solve f = some b) : unitSolve f = some b := by
  cases newer : unitReject f
  · have noOld : reject f = false := Bool.eq_false_of_not_eq_true fun h =>
      Bool.false_ne_true (newer.symm.trans (unitReject_dominates wide h))
    simpa [solve,noOld,unitSolve,newer] using old
  · have no : b ≠ true := fun yes => unitReject_sound newer ((solve_exact old).mp yes)
    simp [unitSolve,newer,Bool.eq_false_of_not_eq_true no]

private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev P := encPair L L
private abbrev Ps := encList P
private abbrev B := encBool

private theorem denial_poly : ComputableInPolyTime denial P R :=
  cons' (LiteralSelector.NAEMotif.neg_poly.comp (fst L L))
    (cons' (LiteralSelector.NAEMotif.neg_poly.comp (snd L L)) (const []))

attribute [local irreducible] denial CNF.unitPropagate HornHull.binaryPart in
theorem unitBoard_poly : ComputableInPolyTime (fun p : CNF Nat × Pair => unitBoard p.1 p.2) (encPair C P) C := by
  have pins : ComputableInPolyTime (fun p : CNF Nat × Pair => (p.1,denial p.2))
      (encPair C P) (encPair C R) := (fst C P).prod (denial_poly.comp (snd C P))
  have cut := SemanticSupport.FloodClosure.restrictList_poly.comp pins
  exact (ForcedBatch.binary_poly.comp (Probe.unit_poly.comp cut)).of_enc_eq (fun _ => rfl)

attribute [local irreducible] unitBoard in
theorem unitRejects_poly : ComputableInPolyTime (fun p : CNF Nat × Pair => unitRejects p.1 p.2) (encPair C P) B :=
  (bool_not.comp (TwoSAT.computableInPolyTime_solve.comp unitBoard_poly)).of_enc_eq (fun _ => rfl)

private theorem pair_poly : ComputableInPolyTime (fun e : Pair => [e.1,e.2]) P R :=
  cons' (fst L L) (cons' (snd L L) (const []))

attribute [local irreducible] unitRejects candidates in
theorem unitLearned_poly : ComputableInPolyTime unitLearned C C := by
  have filtered := filterWithInput (test := unitRejects) candidates_poly unitRejects_poly
  exact ((ComputableInPolyTime.map pair_poly).comp filtered).of_enc_eq (fun _ => rfl)

theorem unitFrame_poly : ComputableInPolyTime unitFrame C C :=
  listAppend' ForcedBatch.binary_poly unitLearned_poly

attribute [local irreducible] unitFrame in
theorem unitReject_poly : ComputableInPolyTime unitReject C B :=
  (bool_not.comp (TwoSAT.computableInPolyTime_solve.comp unitFrame_poly)).of_enc_eq (fun _ => rfl)

attribute [local irreducible] unitReject LiteralSelector.NAEGuardQuotient.Closure.solve in
theorem unitSolve_poly : ComputableInPolyTime unitSolve C (encOption B) := by
  unfold unitSolve
  exact unitReject_poly.ite (const (some false)) LiteralSelector.NAEGuardQuotient.Closure.solve_poly

end CanonicalResidual.FourLiteralReturn.BinaryReturn.UnitSimulation
