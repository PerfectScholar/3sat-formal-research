import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedSignedRelativeEntry

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.RelativeEntry

open Cslib.Logic.PL
open SignedSharing (Triple Form)
open SignedPropagationSubstitution (signedValue tautology)

set_option maxHeartbeats 1600000

def prepared (q : Query) : State := UnitGround.prepare (encode q)

private theorem learns_nothing {s : State} (width : Width s) (free : BasisCovers.Free s.1) :
    UnitGround.learn s.1 = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro l forced
  obtain ⟨a,valid,no⟩ := free l.negate
  have yes := (UnitGround.learn_exact width l).mp forced |>.2 a valid
  exact (holds_negate a l).mp no yes

theorem unit_pass_id {s : State} (width : Width s) (free : BasisCovers.Free s.1) :
    UnitGround.normalize s = s := by
  unfold UnitGround.normalize
  rw [learns_nothing width free]
  clear width free
  rcases s with ⟨f,rs⟩
  have keepBoard : f.flatMap (UnitGround.reduceClause []) = f := by
    induction f with
    | nil => rfl
    | cons r more prev => simp [UnitGround.reduceClause,prev]
  have noHarvest : rs.flatMap (UnitGround.harvest []) = [] := by
    induction rs with
    | nil => rfl
    | cons r more prev => simp [UnitGround.harvest,UnitGround.touched,prev]
  simp [UnitGround.rewrite,UnitGround.units,UnitGround.touched,keepBoard,noHarvest]

attribute [local irreducible] Projected.core in
theorem prepared_shape {q : Query} (apart : q.2.1 ≠ q.2.2) :
    (prepared q).2 = Reachable.keptRows q ∧
      ∀ a,(prepared q).1.eval a = true ↔ a (high q) = !(a (low q)) := by
  have frameFree : BasisCovers.Free (frame q) := by
    have h := (HardImage.seed_shape (Reachable.payload q)).2.1
    rw [HardImage.seed,ite_eq_right (Reachable.payload_pins_apart apart)] at h
    exact h
  let base := (Projected.normalize (encode q)).1
  have width : Width base := core_width (initial_width (encode q))
  have free : BasisCovers.Free base.1 := by
    intro l
    obtain ⟨a,valid,yes⟩ := frameFree l
    exact ⟨a,((projected_shape apart).2 a).mpr valid,yes⟩
  change (UnitGround.normalize base).2 = _ ∧
    ∀ a,(UnitGround.normalize base).1.eval a = true ↔ a (high q) = !(a (low q))
  rw [unit_pass_id width free]
  exact ⟨(projected_shape apart).1,fun a => ((projected_shape apart).2 a).trans (frame_exact q a)⟩

theorem prepared_width (q : Query) : Width (prepared q) := UnitGround.prepare_width _

attribute [local irreducible] prepared

private theorem absent_update {f : CNF Nat} {x : Nat} (off : x ∉ f.vars)
    (a : Nat → Bool) (b : Bool) : f.eval (Function.update a x b) = f.eval a :=
  CNF.eval_congr (fun y used => by
    have away : y ≠ x := fun eq => off (eq ▸ used)
    exact Function.update_of_ne away b a)

private theorem reference_model {q : Query} (apart : q.2.1 ≠ q.2.2) :
    (prepared q).1.eval (fun v => v == high q) = true := by
  have diff : low q ≠ high q := (Reachable.payload_pins_apart apart).symm
  exact ((prepared_shape apart).2 _).mpr (by simp [diff])

private theorem ports_active {q : Query} (apart : q.2.1 ≠ q.2.2) :
    high q ∈ keys (prepared q) ∧ low q ∈ keys (prepared q) := by
  have key {x : Nat} (v : x ∈ (prepared q).1.vars) : x ∈ keys (prepared q) :=
    List.mem_dedup.mpr (List.mem_append_left _ (CNF.mem_distinctVars.mpr v))
  have diff : high q ≠ low q := Reachable.payload_pins_apart apart
  let a : Nat → Bool := fun v => v == high q
  have yes : a (high q) = true := by simp [a]
  have no : a (low q) = false := by simp [a,diff.symm]
  constructor <;> apply key <;> by_contra off
  · have model : (prepared q).1.eval (Function.update a (high q) false) = true :=
      (absent_update off a false).trans (reference_model apart)
    have proof := ((prepared_shape apart).2 _).mp model
    simp [Function.update_of_ne diff.symm,no] at proof
  · have model : (prepared q).1.eval (Function.update a (low q) true) = true :=
      (absent_update off a true).trans (reference_model apart)
    have proof := ((prepared_shape apart).2 _).mp model
    simp [Function.update_of_ne diff,yes] at proof

theorem forced_class {q : Query} (apart : q.2.1 ≠ q.2.2) :
    (substitution (prepared q) (high q)).1 = (substitution (prepared q) (low q)).1 ∧
      (substitution (prepared q) (high q)).2 ≠ (substitution (prepared q) (low q)).2 := by
  obtain ⟨keyHi,keyLo⟩ := ports_active apart
  have equal := (class_exact (prepared_width q) keyHi keyLo).mpr
    ⟨true,fun a p => ((prepared_shape apart).2 a).mp p⟩
  refine ⟨equal,fun h => ?_⟩
  let a : Nat → Bool := fun v => v == high q
  have good : (prepared q).1.eval a = true := reference_model apart
  have yes : a (high q) = true := by simp [a]
  have no : a (low q) = false := by
    have diff : low q ≠ high q := (Reachable.payload_pins_apart apart).symm
    simp [a,diff]
  have v₁ := board_restores (prepared_width q) good keyHi
  have v₂ := board_restores (prepared_width q) good keyLo
  unfold SignedPropagationSubstitution.restore at v₁ v₂
  rw [equal,h] at v₁
  have clash := v₁.trans v₂.symm
  simp [yes,no] at clash

private theorem nontrivial_clause {c : Row} (keep : tautology c = false) :
    c.eval (fun v => c.contains (v,false)) = false := by
  apply Bool.eq_false_iff.mpr
  intro model
  obtain ⟨⟨v,b⟩,used,read⟩ := (Cslib.Logic.PL.Clause.eval_eq_true_iff ..).mp model
  cases b
  · have seen : c.contains (v,false) = true := List.contains_iff_mem.mpr used
    change c.contains (v,false) = false at read
    exact Bool.noConfusion (seen.symm.trans read)
  · change c.contains (v,false) = true at read
    have taut : tautology c = true := List.any_eq_true.mpr ⟨(v,true),used,read⟩
    rw [keep] at taut
    contradiction

private theorem universally_true_contract {s : State}
    (all : ∀ a, (Board.normalized s).eval a = true) : Board.normalized s = [] := by
  unfold Board.normalized contract at all ⊢
  have empty : SignedPropagationSubstitution.rewrite (CommonQuotient.lookup (buildPlan s)) s.1 = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r used
    have keep : tautology r = false := by simpa using (List.mem_filter.mp used).2
    let a : Nat → Bool := fun v => r.contains (v,false)
    have every := all a
    rw [HornPair.clean_eval] at every
    have live := (CNF.eval_eq_true_iff ..).mp every r used
    rw [nontrivial_clause keep] at live
    contradiction
  simp [empty,HornPair.clean]

theorem signed_board_empty {q : Query} (apart : q.2.1 ≠ q.2.2) :
    Board.normalized (prepared q) = [] := by
  apply universally_true_contract
  intro a
  rw [Board.normalized_eval,(prepared_shape apart).2]
  obtain ⟨same,diff⟩ := forced_class apart
  unfold SignedPropagationSubstitution.restore
  rw [same]
  cases e₁ : (substitution (prepared q) (high q)).2 <;>
    cases e₂ : (substitution (prepared q) (low q)).2 <;> simp_all [signedValue]

private theorem cannot_share_when_outside {q : Query} (apart : q.2.1 ≠ q.2.2) {x y : Nat}
    (diff : x ≠ y) (offHi : x ≠ high q) (offLo : x ≠ low q) :
    ¬ Related (prepared q).1 x y := by
  rintro ⟨s,forced⟩
  let a : Nat → Bool := fun v => v == high q
  let b := signedValue (a y) s
  have old := reference_model apart
  have still : (prepared q).1.eval (Function.update a x (!b)) = true := by
    apply ((prepared_shape apart).2 _).mpr
    simpa only [Function.update_of_ne offHi.symm,Function.update_of_ne offLo.symm] using
      ((prepared_shape apart).2 a).mp old
  have wrong := forced _ still
  rw [Function.update_self,Function.update_of_ne diff.symm] at wrong
  change (!b) = b at wrong
  exact (show ∀ v : Bool, (!v) ≠ v by decide) b wrong

theorem only_paired_names_share {q : Query} (apart : q.2.1 ≠ q.2.2) {x y : Nat}
    (dist : x ≠ y) (same : Related (prepared q).1 x y) :
    (x = high q ∧ y = low q) ∨ (x = low q ∧ y = high q) := by
  have on (u v : Nat) (diff : u ≠ v) (same : Related (prepared q).1 u v) :
      u = high q ∨ u = low q := by
    by_contra h
    push Not at h
    exact cannot_share_when_outside apart diff h.1 h.2 same
  rcases on x y dist same with h | h <;> rcases on y x dist.symm (related_symm same) with k | k
  · exact (dist (h.trans k.symm)).elim
  · exact .inl ⟨h,k⟩
  · exact .inr ⟨h,k⟩
  · exact (dist (h.trans k.symm)).elim

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.RelativeEntry
