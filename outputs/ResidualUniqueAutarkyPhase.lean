import ResidualUniqueAutarkyBlocks

/-! The distinct voting rows still permit arbitrary main-block models in each live phase. -/
namespace CanonicalResidual.AutarkyProfile.UniqueBlocks

open Cslib.Logic.PL ScopePadding BinaryLookahead BoundaryStates
open SignedPropagationSubstitution (signedValue)

private def guardPin (v : Nat) (b : Bool) : Nat → Bool :=
  let bit := signedValue b (parityMask v)
  PolarityChange.assignment parityMask (liftPinned 8 (fun _ => bit) v bit)

private theorem guardPin_model (v : Nat) (b : Bool) : guard.eval (guardPin v b) = true := by
  unfold guard guardPin parityImage
  rw [PolarityChange.formula_eval,PolarityChange.assignment_inverse]
  exact autarkyPad_liftPinned 8 [] _ _ _ rfl

private theorem guardPin_value (v : Nat) (b : Bool) : guardPin v b v = b := by
  have fixed := liftPinned_value 8 (fun _ => signedValue b (parityMask v)) v
    (signedValue b (parityMask v)) (Or.inr rfl)
  change signedValue (liftPinned 8 (fun _ => signedValue b (parityMask v)) v
    (signedValue b (parityMask v)) v) (parityMask v) = b
  rw [fixed]
  cases parityMask v <;> simp [signedValue]

private theorem guardPin_anchor (v : Nat) (b : Bool) :
    guardPin v b 2 = false ∨ guardPin v b 4 = false := by
  by_cases first : v = 2
  · right
    simp [guardPin,first,liftPinned,fenceSize,autarkyCap,PolarityChange.assignment,parityMask,signedValue]
  · left
    have ne : 2 ≠ v := Ne.symm first
    simp [guardPin,ne,liftPinned,fenceSize,autarkyCap,PolarityChange.assignment,parityMask,signedValue]

private def glue (x : Nat → Bool) (outside : Nat → Nat → Bool) (a : Nat) : Bool :=
  if (Nat.unpair a).1 = 0 then x (Nat.unpair a).2 else outside (Nat.unpair a).1 (Nat.unpair a).2

private theorem glue_zero (x : Nat → Bool) (outside : Nat → Nat → Bool) :
    glue x outside ∘ tag 0 = x := by
  funext v
  simp [glue,Nat.unpair_pair]

private theorem glue_other (x : Nat → Bool) (outside : Nat → Nat → Bool)
    {i : Nat} (pos : i ≠ 0) : glue x outside ∘ tag i = outside i := by
  funext v
  simp [glue,Nat.unpair_pair,pos]

private theorem glue_model {f : CNF Nat} {x : Nat → Bool} {outside : Nat → Nat → Bool}
    (local_ : (main f).eval x = true) (models : ∀ i ≠ 0, guard.eval (outside i) = true)
    (anchors : ∀ i ≠ 0, outside i 2 = false ∨ outside i 4 = false) :
    (image f).eval (glue x outside) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  rcases List.mem_append.mp (List.mem_dedup.mp hr) with core | link
  · obtain ⟨i,_,present⟩ := List.mem_flatMap.mp core
    have model : (copy f i).eval (glue x outside) = true := by
      rw [copy,CNF.eval_relabel]
      by_cases hi : i = 0
      · subst i
        simpa only [block,ite_true,glue_zero] using local_
      · rw [glue_other _ _ hi,block,ite_eq_right hi]
        exact models i hi
    exact (CNF.eval_eq_true_iff ..).mp model r present
  · obtain ⟨i,_,v,_,_,_,j,_,pos,_,rfl⟩ := boost_origin link
    apply (Clause.eval_eq_true_iff ..).mpr
    rcases anchors j pos with h | h
    · exact ⟨(tag j 2,false),by simp [boost],by simpa [glue,Nat.unpair_pair,pos] using h⟩
    · exact ⟨(tag j 4,false),by simp [boost],by simpa [glue,Nat.unpair_pair,pos] using h⟩

private theorem project_model {f : CNF Nat} {a : Nat → Bool} (model : (image f).eval a = true) :
    (main f).eval (a ∘ tag 0) = true := by
  have copyTrue : (copy f 0).eval a = true :=
    (CNF.eval_eq_true_iff ..).mpr fun r hr =>
      (CNF.eval_eq_true_iff ..).mp model r (copy_mem (by simp [indices]) hr)
  simpa only [copy,CNF.eval_relabel,block,ite_true] using copyTrue

/-- Every satisfying assignment of the main block has a full extension, and every
    full model restricts to one. This keeps the complete visible relation. -/
theorem exact_main_projection (f : CNF Nat) (x : Nat → Bool) :
    (∃ a, (image f).eval a = true ∧ a ∘ tag 0 = x) ↔ (main f).eval x = true := by
  constructor
  · rintro ⟨a,model,rfl⟩
    exact project_model model
  · intro model
    have anchors : guardModel 2 = false ∨ guardModel 4 = false := Or.inl rfl
    exact ⟨glue x (fun _ => guardModel),glue_model model (fun _ _ => guard_model) (fun _ _ => anchors),
      glue_zero ..⟩

theorem exact_source_projection (f : CNF Nat) (x : Nat → Bool) :
    (∃ a, (image f).eval a = true ∧
      PolarityChange.assignment parityMask (a ∘ tag 0) ∘ renamed (autarkyCap 8) = x) ↔
      f.eval x = true := by
  constructor
  · rintro ⟨a,model,projection⟩
    have h := project_model model
    rw [main,parityImage,PolarityChange.formula_eval] at h
    rw [← projection]
    exact autarkyPad_projects 8 f _ h
  · intro model
    let inner := lift (autarkyCap 8) x
    let signed := PolarityChange.assignment parityMask inner
    have good : (main f).eval signed = true := by
      rw [main,parityImage,PolarityChange.formula_eval,
        show PolarityChange.assignment parityMask signed = inner from PolarityChange.assignment_inverse ..]
      exact autarkyPad_lift 8 f x model
    obtain ⟨a,ha,equals⟩ := (exact_main_projection f signed).mpr good
    refine ⟨a,ha,?_⟩
    rw [equals,show PolarityChange.assignment parityMask signed = inner from PolarityChange.assignment_inverse ..]
    exact lift_read _ _

private theorem main_phase_nonclosed {f : CNF Nat} {v : Nat} {b : Bool}
    (live : (pin (main (protect f)) v b).Satisfiable) :
    ¬MajorityClosed (fun x => (pin (main (protect f)) v b).eval x = true) := by
  obtain ⟨a,model⟩ := live
  have src := (PolarityChange.pin_eval parityMask (autarkyPad 8 (protect f)) v b a).mp model
  intro closed
  exact PureSweep.padded_phase_nonclosed 8 ⟨_,src⟩ (PolarityChange.pin_closed_to_original closed)

theorem phase_nonclosed {f : CNF Nat} {v : Nat} {b : Bool}
    (live : (pin (image (protect f)) v b).Satisfiable) :
    ¬MajorityClosed (fun x => (pin (image (protect f)) v b).eval x = true) := by
  obtain ⟨a,model⟩ := live
  obtain ⟨pivot,bit⟩ : ∃ i w, v = tag i w :=
    ⟨(Nat.unpair v).1,(Nat.unpair v).2,(Nat.pair_unpair v).symm⟩
  obtain ⟨w,rfl⟩ := bit
  obtain ⟨pv,model⟩ := (pin_eval ..).mp model
  let ac := a ∘ tag 0
  let outside (i : Nat) := if i = pivot then guardPin w b else guardModel
  have models (i : Nat) (_ : i ≠ 0) : guard.eval (outside i) = true := by
    by_cases h : i = pivot
    · simpa only [outside,h,ite_true] using guardPin_model w b
    · simpa only [outside,h,ite_false] using guard_model
  have anchors (i : Nat) (_ : i ≠ 0) : outside i 2 = false ∨ outside i 4 = false := by
    by_cases h : i = pivot
    · simpa only [outside,h,ite_true] using guardPin_anchor w b
    · left
      simp [outside,h,guardModel,PolarityChange.assignment,parityMask,signedValue]
  let small := pin (main (protect f)) w (ac w)
  have smallLive : small.Satisfiable := ⟨ac,(pin_eval ..).mpr ⟨rfl,project_model model⟩⟩
  intro closed
  apply main_phase_nonclosed smallLive
  intro x y z hx hy hz
  have lift (p : Nat → Bool) (hp : small.eval p = true) :
      (pin (image (protect f)) (tag pivot w) b).eval (glue p outside) = true := by
    obtain ⟨equal,body⟩ := (pin_eval ..).mp hp
    apply (pin_eval ..).mpr
    refine ⟨?_,glue_model body models anchors⟩
    by_cases mainPin : pivot = 0
    · subst pivot
      exact (congrFun (glue_zero p outside) w).trans (equal.trans pv)
    · exact (congrFun (glue_other p outside mainPin) w).trans
        (by simpa only [outside,ite_true] using guardPin_value w b)
  have major := (pin_eval ..).mp (closed _ _ _ (lift x hx) (lift y hy) (lift z hz))
  have eq : (fun u => majority (glue x outside u) (glue y outside u) (glue z outside u)) ∘ tag 0 =
      fun u => majority (x u) (y u) (z u) := by
    funext u
    change majority ((glue x outside ∘ tag 0) u) ((glue y outside ∘ tag 0) u)
      ((glue z outside ∘ tag 0) u) = _
    rw [glue_zero,glue_zero,glue_zero]
  have sat := project_model major.2
  rw [eq] at sat
  exact (pin_eval ..).mpr
    ⟨majorityFirstSecond _ _ _ _ ((pin_eval ..).mp hx).1 ((pin_eval ..).mp hy).1,sat⟩

end CanonicalResidual.AutarkyProfile.UniqueBlocks

#print axioms CanonicalResidual.AutarkyProfile.UniqueBlocks.phase_nonclosed
#print axioms CanonicalResidual.AutarkyProfile.UniqueBlocks.exact_main_projection
#print axioms CanonicalResidual.AutarkyProfile.UniqueBlocks.exact_source_projection
