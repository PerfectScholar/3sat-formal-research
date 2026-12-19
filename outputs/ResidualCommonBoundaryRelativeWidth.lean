import ResidualCommonBoundaryRelativeUnits
import ResidualCommonBoundaryWidthCriterion

namespace CanonicalResidual.PrivateLinkComponents.Projection.CommonBoundary.RelativeWidth

open Cslib.Logic.PL
open WidthCriterion (headFalse supportedAway attach attach_eval attach_width drop_length head_eval_false removed_eval)
open SignedPropagationSubstitution (tautology tautology_true)

set_option maxHeartbeats 1450000

private def clamp (names : List Nat) (a : Nat → Bool) (v : Nat) : Bool :=
  if v ∈ names then a v else false

private def clipRow (names : List Nat) : Clause Nat → CNF Nat
  | [] => [[]]
  | [l] => if l.1 ∈ names then [[l]] else if l.2 then [[]] else []
  | _ => []

private def clip (names : List Nat) (u : CNF Nat) : CNF Nat := u.flatMap (clipRow names)

private theorem clip_shape {names : List Nat} {u : CNF Nat} {r : Clause Nat} (used : r ∈ clip names u) :
    r.length ≤ 1 ∧ ∀ l ∈ r,l.1 ∈ names := by
  obtain ⟨s,_,hit⟩ := List.mem_flatMap.mp used
  rcases s with _ | ⟨l,_ | ⟨m,rs⟩⟩
  · obtain rfl := List.mem_singleton.mp hit
    simp
  · simp only [clipRow] at hit
    split at hit
    · rename_i inside
      obtain rfl := List.mem_singleton.mp hit
      simpa using inside
    · split at hit
      · obtain rfl := List.mem_singleton.mp hit
        simp
      · contradiction
  · contradiction

private theorem clip_eval {names : List Nat} {u : CNF Nat} (thin : ∀ r ∈ u,r.length ≤ 1) (a : Nat → Bool) :
    (clip names u).eval a = true ↔ u.eval (clamp names a) = true := by
  simp only [clip,CNF.eval_eq_true_iff,List.forall_mem_flatMap]
  apply forall_congr'
  intro r
  apply imp_congr_right
  intro hr
  have width := thin r hr
  rcases r with _ | ⟨l,_ | ⟨m,rs⟩⟩
  · simp [clipRow,Clause.eval_nil]
  · by_cases inside : l.1 ∈ names
    · simp [clipRow,clamp,inside,Clause.eval_cons,Clause.eval_nil,Literal.eval]
    · cases flag : l.2 <;> simp [clipRow,clamp,inside,flag,Clause.eval_cons,Clause.eval_nil,Literal.eval]
  · simp at width

private theorem guarded_row {key : Key} {base g : CNF Nat} {P : WidthCriterion.Predicate}
    (noHead : supportedAway key base.vars)
    (same : ∀ a, base.eval a = true → (g.eval a = true ↔ (pairRow key).eval a = true ∨ P a))
    {r : Clause Nat} (row : r ∈ g) (required : ¬ ∀ a, base.eval a = true → r.eval a = true)
    {pin : Lit} (selected : pin ∈ pairRow key) : pin ∈ r := by
  classical
  push Not at required
  obtain ⟨a,baseModel,off⟩ := required
  let b := Function.update a pin.1 pin.2
  have away : pin.1 ∉ base.vars := by
    rcases List.mem_pair.mp selected with rfl | rfl
    · exact noHead.1
    · exact noHead.2
  have frame : base.eval b = base.eval a := CNF.eval_congr (fun v hv =>
    Function.update_of_ne (show v ≠ pin.1 from fun eq => away (eq ▸ hv)) pin.2 a)
  have guard : (pairRow key).eval b = true :=
    (Clause.eval_eq_true_iff ..).mpr ⟨pin,selected,Function.update_self ..⟩
  have paid := (CNF.eval_eq_true_iff ..).mp ((same b (frame.trans baseModel)).mpr (.inl guard)) r row
  obtain ⟨l,hl,value⟩ := (Clause.eval_eq_true_iff ..).mp paid
  have name : l.1 = pin.1 := by
    by_contra other
    have unchanged : b l.1 = a l.1 := Function.update_of_ne other pin.2 a
    exact off ((Clause.eval_eq_true_iff ..).mpr ⟨l,hl,unchanged.symm.trans value⟩)
  exact (Prod.ext name (by simpa [b,name] using value.symm) : l = pin) ▸ hl

private theorem project_congr {f : CNF Nat} {names : List Nat} {a b : Nat → Bool}
    (same : ∀ v ∈ names, a v = b v) :
    GuardedCoreProjection.Projects f names a ↔ GuardedCoreProjection.Projects f names b := by
  constructor
  · rintro ⟨w,model,kept⟩
    exact ⟨w,model,fun v hv => (kept v hv).trans (same v hv)⟩
  · rintro ⟨w,model,kept⟩
    exact ⟨w,model,fun v hv => (kept v hv).trans (same v hv).symm⟩

theorem width_three_iff_relative_units {key : Key} {base tail : CNF Nat} {names : List Nat}
    (apart : key.1.1 ≠ key.2.1) (away : supportedAway key names) (scope : base.vars ⊆ names) :
    (∃ g : CNF Nat, (∀ r ∈ g,r.length ≤ 3) ∧ ∀ a, base.eval a = true →
      (g.eval a = true ↔ (pairRow key).eval a = true ∨ GuardedCoreProjection.Projects tail names a)) ↔
    ∃ u : CNF Nat, (∀ r ∈ u,r.length ≤ 1 ∧ ∀ l ∈ r,l.1 ∈ names) ∧ ∀ a, base.eval a = true →
      (u.eval a = true ↔ GuardedCoreProjection.Projects tail names a) := by
  classical
  constructor
  · rintro ⟨g,width,same⟩
    let required (r : Clause Nat) := ¬ ∀ a, base.eval a = true → r.eval a = true
    let keep : CNF Nat := g.filter (fun r => decide (required r))
    let u : CNF Nat := keep.map (remove key)
    have noHead : supportedAway key base.vars :=
      ⟨fun h => away.1 (scope h),fun h => away.2 (scope h)⟩
    have keyAway (a : Nat → Bool) (v : Nat) (hv : v ∈ names) : headFalse key a v = a v := by
      have lo : v ≠ key.1.1 := fun eq => away.1 (eq ▸ hv)
      have hi : v ≠ key.2.1 := fun eq => away.2 (eq ▸ hv)
      simp [headFalse,lo,hi]
    have keptModel {a : Nat → Bool} (on : base.eval a = true) :
        keep.eval a = true ↔ g.eval a = true := by
      simp only [CNF.eval_eq_true_iff]
      constructor
      · intro stays r hr
        by_cases active : required r
        · exact stays r (List.mem_filter.mpr ⟨hr,decide_eq_true active⟩)
        · exact (Classical.not_not.mp active) a on
      · exact fun all r hr => all r (List.mem_filter.mp hr).1
    have rowShape (r : Clause Nat) (hr : r ∈ keep) :
        r ∈ g ∧ tautology r = false ∧ key.1 ∈ r ∧ key.2 ∈ r := by
      obtain ⟨used,flag⟩ := List.mem_filter.mp hr
      have active : required r := of_decide_eq_true flag
      have plain : tautology r = false := Bool.eq_false_iff.mpr (fun yes => active (fun a _ => tautology_true r a yes))
      exact ⟨used,plain,guarded_row noHead same used active (by simp [pairRow]),
        guarded_row noHead same used active (by simp [pairRow])⟩
    have thin (r : Clause Nat) (hr : r ∈ u) : r.length ≤ 1 := by
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
      obtain ⟨old,_,lo,hi⟩ := rowShape s hs
      exact drop_length apart (width s old) lo hi
    have relative (a : Nat → Bool) (ctx : base.eval a = true) :
        u.eval a = true ↔ GuardedCoreProjection.Projects tail names a := by
      have guardOff (v : Nat) (hv : v ∈ base.vars) : headFalse key a v = a v := keyAway a v (scope hv)
      have here : base.eval (headFalse key a) = true := (CNF.eval_congr guardOff).trans ctx
      have eq : u.eval a = true ↔ keep.eval (headFalse key a) = true := by
        simp only [u,CNF.eval_eq_true_iff,List.forall_mem_map]
        apply forall_congr'
        intro r
        apply imp_congr_right
        intro hr
        obtain ⟨_,plain,lo,hi⟩ := rowShape r hr
        exact removed_eval apart plain lo hi a
      rw [eq,keptModel here,same _ here,head_eval_false apart,Bool.false_eq_true,false_or]
      exact project_congr (keyAway a)
    refine ⟨clip names u,fun _ => clip_shape,?_⟩
    intro a ctx
    have values (v : Nat) (hv : v ∈ names) : clamp names a v = a v := ite_eq_left hv
    have still : base.eval (clamp names a) = true := (CNF.eval_congr (fun v h => values v (scope h))).trans ctx
    exact (clip_eval thin a).trans ((relative _ still).trans (project_congr values))
  · rintro ⟨u,shape,same⟩
    exact ⟨attach key u,attach_width (fun r hr => (shape r hr).1),
      fun a ctx => (attach_eval key u a).trans (or_congr_right (same a ctx))⟩

theorem contextual_auxiliary_free_iff_run {key : Key} {base tail : CNF Nat} {names : List Nat}
    (binary : RelativeUnits.Binary base) (localBinary : RelativeUnits.Binary tail)
    (apart : key.1.1 ≠ key.2.1) (away : supportedAway key names) (scope : base.vars ⊆ names) :
    (∃ g,RelativeUnits.run ((base,tail),names) = some g) ↔
    ∃ g : CNF Nat, (∀ r ∈ g,r.length ≤ 3) ∧ ∀ a, base.eval a = true →
      (g.eval a = true ↔ (pairRow key).eval a = true ∨ GuardedCoreProjection.Projects tail names a) :=
  (RelativeUnits.run_iff_relative_units _ binary localBinary (fun _ h _ => scope h)).trans
    (width_three_iff_relative_units apart away scope).symm

theorem contextual_one_selector {key : Key} {base tail : CNF Nat} {names : List Nat} {x : Nat}
    (binary : RelativeUnits.Binary tail) (freshHead : ∀ l ∈ pairRow key,l.1 ≠ x)
    (freshSurface : x ∉ names) :
    ∃ g : CNF Nat, (∀ r ∈ g,r.length ≤ 3) ∧ ∀ a, base.eval a = true →
      (WideAuxiliary.ExtendsBy g {x} a ↔
        (pairRow key).eval a = true ∨ GuardedCoreProjection.Projects tail names a) := by
  let occurring := names.filter (fun v => tail.distinctVars.contains v)
  have inside : occurring ⊆ tail.vars := fun _ h =>
    CNF.mem_distinctVars.mp (List.contains_iff_mem.mp (List.mem_filter.mp h).2)
  have restrict (a : Nat → Bool) :
      GuardedCoreProjection.Projects tail occurring a ↔ GuardedCoreProjection.Projects tail names a := by
    constructor
    · rintro ⟨b,model,kept⟩
      let c (v : Nat) := if v ∈ tail.vars then b v else a v
      have same : tail.eval c = tail.eval b := CNF.eval_congr (fun _ h => ite_eq_left h)
      refine ⟨c,same.trans model,fun v hv => ?_⟩
      by_cases used : v ∈ tail.vars
      · have listed : v ∈ occurring :=
          List.mem_filter.mpr ⟨hv,List.contains_iff_mem.mpr (CNF.mem_distinctVars.mpr used)⟩
        exact (ite_eq_left used).trans (kept v listed)
      · exact ite_eq_right used
    · rintro ⟨b,model,kept⟩
      exact ⟨b,model,fun v hv => kept v (List.mem_filter.mp hv).1⟩
  obtain ⟨g,width,exact⟩ := WidthCriterion.one_selector_suffices binary inside freshHead
    (fun h => freshSurface (List.mem_filter.mp h).1)
  exact ⟨g,width,fun a _ => (exact a).trans (or_congr_right (restrict a))⟩

#print axioms width_three_iff_relative_units
#print axioms contextual_auxiliary_free_iff_run
#print axioms contextual_one_selector

end CanonicalResidual.PrivateLinkComponents.Projection.CommonBoundary.RelativeWidth
