import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedSignedQuotientNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.Reuse

open Cslib.Logic.PL
open CommonQuotient (Plan lookup)
open SignedPropagationSubstitution (signedValue)

set_option maxHeartbeats 1100000

def Restricts (t s : State) : Prop := t.1 = s.1 ∧ t.2.Sublist s.2

theorem vars_of_formula (s : State) {x : Nat} (named : x ∈ (formula s).vars) :
    x ∈ keys s := by
  obtain ⟨c,used,b,atX⟩ := CNF.mem_vars.mp named
  apply List.mem_dedup.mpr
  rcases List.mem_append.mp used with binary | source
  · exact List.mem_append_left _ (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨c,binary,b,atX⟩))
  · obtain ⟨t,fromRow,made⟩ := List.mem_flatMap.mp source
    apply List.mem_append_right _
    refine List.mem_flatMap.mpr ⟨t,fromRow,?_⟩
    simp only [Anchors.rowCNF,List.mem_cons,List.not_mem_nil,or_false] at made
    rcases made with rfl | rfl
    all_goals
      simp only [Pivot.rowNames,List.mem_cons,List.not_mem_nil,or_false] at atX ⊢
      exact atX.imp (congrArg Prod.fst) (fun h => h.imp (congrArg Prod.fst) (congrArg Prod.fst))

private theorem keys_mono {s t : State} (sub : Restricts t s) : keys t ⊆ keys s := by
  intro x seen
  apply List.mem_dedup.mpr
  rcases List.mem_append.mp (List.mem_dedup.mp seen) with board | body
  · exact List.mem_append_left _ (sub.1 ▸ board)
  · exact List.mem_append_right _ ((sub.2.flatMap Pivot.rowNames).subset body)

theorem plan_valid_for_restriction {s t : State} (width : Width s) (sub : Restricts t s) :
    (contract (buildPlan s) (formula t)).Satisfiable ↔ Sat t := by
  have exactModel (a : Nat → Bool) : (contract (buildPlan s) (formula t)).eval a = true ↔
      Model t (SignedPropagationSubstitution.restore (substitution s) a) := by
    rw [contract,HornPair.clean_eval,SignedPropagationSubstitution.rewrite_eval,formula_model]
    rfl
  constructor
  · rintro ⟨a,yes⟩
    exact ⟨_,(exactModel a).mp yes⟩
  · rintro ⟨a,model⟩
    have valid : s.1.eval a = true := sub.1 ▸ model.1
    have same : (formula t).eval (SignedPropagationSubstitution.restore (substitution s) a) =
        (formula t).eval a := CNF.eval_congr (fun x seen =>
      (board_restores width valid (keys_mono sub (vars_of_formula t seen))).symm)
    refine ⟨a,(exactModel a).mpr ((formula_model ..).mp ?_)⟩
    exact same.trans ((formula_model ..).mpr model)

private theorem off_board_is_singleton {f : CNF Nat} (live : f.Satisfiable) {x y : Nat}
    (off : x ∉ f.vars) (rel : Related f x y) : x = y := by
  by_contra diff
  obtain ⟨a,yes⟩ := live
  obtain ⟨bit,matchValue⟩ := rel
  let v := signedValue (a y) bit
  let changed := Function.update a x (!v)
  have copy : f.eval changed = f.eval a := by
    apply CNF.eval_congr
    intro z seen
    have away : z ≠ x := fun eq => off (eq ▸ seen)
    exact Function.update_of_ne away (!v) a
  have broken := matchValue changed (copy.trans yes)
  change Function.update a x (!v) x = signedValue (Function.update a x (!v) y) bit at broken
  rw [Function.update_self,Function.update_of_ne (show y ≠ x from fun eq => diff eq.symm)] at broken
  exact (show ∀ b : Bool, (!b) ≠ b by decide) v broken

theorem same_substitution {s t : State} (width : Width s) (sub : Restricts t s)
    (live : s.1.Satisfiable) {x : Nat} (inT : x ∈ keys t) :
    substitution s x = substitution t x := by
  have inS := keys_mono sub inT
  have wide : Width t := by intro c used; exact width c (sub.1 ▸ used)
  obtain ⟨repS,relS,minS⟩ := substitution_spec width inS
  obtain ⟨repT,relT,minT⟩ := substitution_spec wide inT
  have keepS : (substitution s x).1 ∈ keys t := by
    by_cases listed : (substitution s x).1 ∈ s.1.vars
    · have listedT : (substitution s x).1 ∈ t.1.vars := sub.1.symm ▸ listed
      exact List.mem_dedup.mpr (List.mem_append_left _ (CNF.mem_distinctVars.mpr listedT))
    · have same := off_board_is_singleton live listed (related_symm ⟨_,relS⟩)
      rw [same]
      exact inT
  have nameEq : (substitution s x).1 = (substitution t x).1 := Nat.le_antisymm
    (minS _ (keys_mono sub repT) ⟨_,sub.1 ▸ relT⟩) (minT _ keepS ⟨_,sub.1.symm ▸ relS⟩)
  rw [substitution_lookup inS,substitution_lookup inT] at nameEq ⊢
  simp only [choose] at nameEq
  simp only [choose,nameEq,sub.1]

theorem contract_agrees {s t : State} (width : Width s) (sub : Restricts t s)
    (live : s.1.Satisfiable) : contract (buildPlan s) (formula t) = reduce t := by
  unfold contract reduce contract SignedPropagationSubstitution.rewrite
  have maps :
      (formula t).map (fun c => c.map (SignedPropagationSubstitution.rename (lookup (buildPlan s)))) =
      (formula t).map (fun c => c.map (SignedPropagationSubstitution.rename (lookup (buildPlan t)))) := by
    apply List.map_congr_left
    intro c used
    apply List.map_congr_left
    intro l listed
    obtain ⟨x,b⟩ := l
    have named := vars_of_formula t (CNF.mem_vars.mpr ⟨c,used,b,listed⟩)
    have equal := same_substitution width sub live named
    change lookup (buildPlan s) x = lookup (buildPlan t) x at equal
    simp only [SignedPropagationSubstitution.rename,equal]
  rw [maps]

theorem contract_sublist (p : Plan) {small big : CNF Nat} (sub : small.Sublist big) :
    (contract p small).Sublist (contract p big) := by
  unfold contract SignedPropagationSubstitution.rewrite HornPair.clean
  exact (((sub.map fun (c : Cslib.Logic.PL.Clause Nat) =>
    c.map (SignedPropagationSubstitution.rename (lookup p))).filter
    fun c => !SignedPropagationSubstitution.tautology c).map List.dedup)

theorem formula_sublist {s t : State} (sub : Restricts t s) : (formula t).Sublist (formula s) := by
  unfold formula
  rw [sub.1]
  exact (sub.2.flatMap Anchors.rowCNF).append_left _

theorem reduce_sublist {s t : State} (width : Width s) (sub : Restricts t s)
    (live : s.1.Satisfiable) : (reduce t).Sublist (reduce s) := by
  rw [← contract_agrees width sub live]
  exact contract_sublist _ (formula_sublist sub)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.Reuse
