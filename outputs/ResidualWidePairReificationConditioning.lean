import ResidualWidePairReification
import ResidualWidePairConditionalCapacity
import ResidualTrailRestriction

/-! A single-row derivation transports through an arbitrary literal cofactor.
This also transports every pass of the binary reification derivation. -/
namespace CanonicalResidual.WidePairSupport.Reification.Conditioning

open Cslib.Logic.PL
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open ImplicationCover (base base_width)
open TwoClauseConsequences (wideRows denial)
open TwoWideBinaryClosure.Cached (Family Support)
open OneRowAbsorption (ready Consequence ready_append_iff inspect_eq_of_ready)
open TrailRestriction (list_distribute list_sublist)

set_option maxHeartbeats 2200000
set_option maxRecDepth 18500

def FrameConsequence (f : CNF Nat) (q : Clause Nat) : Prop :=
  ∀ a : Nat → Bool, (base f).eval a = true → q.eval a = true

def LocalConsequence (f : CNF Nat) (q : Clause Nat) : Prop :=
  FrameConsequence f q ∨ ∃ r ∈ wideRows f, Consequence f r q

def compileWith (f context : CNF Nat) : CNF Nat := (f ++ context) ++ blocks (alphabet f) (ready f)

private theorem singleton_width {q : Clause Nat} (short : q.length ≤ 2) : ∀ r ∈ [q], r.length ≤ 2 :=
  fun _ used => (List.mem_singleton.mp used).symm ▸ short

private theorem restriction_mono {f g : CNF Nat} (included : f ⊆ g) (pins : Clause Nat) :
    f.restrictList pins ⊆ g.restrictList pins := by
  induction pins generalizing f g with
  | nil => exact included
  | cons p ps ih => exact ih (Probe.restrict_mono included p.1 p.2)

private theorem restrict_small {f : CNF Nat} (short : ∀ r ∈ f, r.length ≤ 2) (pins : Clause Nat) :
    ∀ r ∈ f.restrictList pins, r.length ≤ 2 := by
  induction pins generalizing f with
  | nil => exact short
  | cons l ls ih =>
    rw [CNF.restrictList_cons]
    apply ih
    intro r used
    obtain ⟨q,old,_,rfl⟩ := CNF.mem_restrict.mp used
    exact (List.length_filter_le ..).trans (short q old)

private theorem restricted_singleton (r pins : Clause Nat) :
    CNF.restrictList [r] pins = [] ∨ ∃ s, CNF.restrictList [r] pins = [s] := by
  have small := CNF.length_restrictList_le ([r] : CNF Nat) pins
  generalize eq : CNF.restrictList [r] pins = out at small ⊢
  rcases out with _ | ⟨q,_ | ⟨s,qs⟩⟩
  · exact .inl rfl
  · exact .inr ⟨q,rfl⟩
  · simp at small

private theorem restricted_origin {f : CNF Nat} {pins q : Clause Nat} (used : q ∈ f.restrictList pins) :
    ∃ r ∈ f, CNF.restrictList [r] pins = [q] := by
  induction f with
  | nil =>
    have empty := CNF.length_restrictList_le ([] : CNF Nat) pins
    rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero empty)] at used
    exact (List.not_mem_nil used).elim
  | cons r rs ih =>
    rw [show r :: rs = [r] ++ rs by rfl,list_distribute] at used
    rcases List.mem_append.mp used with head | tail
    · rcases restricted_singleton r pins with gone | ⟨s,kept⟩
      · rw [gone] at head
        exact (List.not_mem_nil head).elim
      · rw [kept] at head
        obtain rfl := List.mem_singleton.mp head
        exact ⟨r,List.mem_cons_self,kept⟩
    · obtain ⟨s,old,kept⟩ := ih tail
      exact ⟨s,List.mem_cons_of_mem _ old,kept⟩

private theorem base_model_mono {f g : CNF Nat} (sub : f ⊆ g) {a : Nat → Bool}
    (model : (base g).eval a = true) : (base f).eval a = true :=
  (CNF.eval_eq_true_iff ..).mpr fun r used => by
    obtain ⟨row,width⟩ := List.mem_filter.mp used
    exact (CNF.eval_eq_true_iff ..).mp model _ (List.mem_filter.mpr ⟨sub row,width⟩)

private theorem lift_base {f : CNF Nat} {pins : Clause Nat} {a : Nat → Bool}
    (model : (base (f.restrictList pins)).eval a = true) : (base f).eval (CNF.applyAssignList pins a) = true := by
  rw [← CNF.eval_restrictList]
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  have listed := restriction_mono (f := base f) (g := f) (fun _ h => (List.mem_filter.mp h).1) pins used
  have thin := restrict_small (base_width f) pins r used
  exact (CNF.eval_eq_true_iff ..).mp model _ (List.mem_filter.mpr ⟨listed,decide_eq_true thin⟩)

private theorem row_image {r s pins : Clause Nat} (kept : CNF.restrictList [r] pins = [s])
    (a : Nat → Bool) : s.eval a = r.eval (CNF.applyAssignList pins a) := by
  have eval := CNF.eval_restrictList ([r] : CNF Nat) pins a
  rw [kept] at eval
  simpa [CNF.eval_cons] using eval

private theorem row_erased {r pins : Clause Nat} (gone : CNF.restrictList [r] pins = [])
    (a : Nat → Bool) : r.eval (CNF.applyAssignList pins a) = true := by
  have eval := CNF.eval_restrictList ([r] : CNF Nat) pins a
  rw [gone] at eval
  simpa [CNF.eval_cons] using eval.symm

theorem local_mono {f g : CNF Nat} {q : Clause Nat} (sub : f ⊆ g) (localProof : LocalConsequence f q) :
    LocalConsequence g q := by
  rcases localProof with frame | ⟨r,wide,pays⟩
  · exact .inl fun a model => frame a (base_model_mono sub model)
  · obtain ⟨seen,width⟩ := List.mem_filter.mp wide
    exact .inr ⟨r,List.mem_filter.mpr ⟨sub seen,width⟩,fun a model => pays a (base_model_mono sub model)⟩

theorem local_restrict {f : CNF Nat} {q s pins : Clause Nat} (localProof : LocalConsequence f q)
    (kept : CNF.restrictList [q] pins = [s]) : LocalConsequence (f.restrictList pins) s := by
  rcases localProof with frame | ⟨r,wide,pays⟩
  · exact .inl fun a model => (row_image kept a).trans (frame _ (lift_base model))
  · rcases restricted_singleton r pins with gone | ⟨c,stays⟩
    · exact .inl fun a model => (row_image kept a).trans (pays _ (lift_base model) (row_erased gone a))
    · have source : c ∈ f.restrictList pins := by
        have sub : [r] ⊆ f := fun d used =>
          (List.mem_singleton.mp used).symm ▸ (List.mem_filter.mp wide).1
        exact restriction_mono sub pins (stays.symm ▸ List.mem_cons_self)
      by_cases small : c.length ≤ 2
      · refine .inl fun a model => (row_image kept a).trans (pays _ (lift_base model) ?_)
        exact (row_image stays a).symm.trans
          ((CNF.eval_eq_true_iff ..).mp model c (List.mem_filter.mpr ⟨source,decide_eq_true small⟩))
      · refine .inr ⟨c,List.mem_filter.mpr ⟨source,decide_eq_true (by omega)⟩,fun a model holds => ?_⟩
        exact (row_image kept a).trans (pays _ (lift_base model) ((row_image stays a).symm.trans holds))

private theorem same_ready {f g : CNF Nat} (wide : wideRows f = wideRows g)
    (frame : ∀ a : Nat → Bool, (base f).eval a = true ↔ (base g).eval a = true) (e : Support) :
    e ∈ ready f ↔ e ∈ ready g := ⟨fun h => ready_subset_of_frames wide (fun a => (frame a).mp) h,
      fun h => ready_subset_of_frames wide.symm (fun a => (frame a).mpr) h⟩

private theorem ready_append_frame {f : CNF Nat} {q : Clause Nat} (short : q.length ≤ 2)
    (pays : FrameConsequence f q) (e : Support) : e ∈ ready (f ++ [q]) ↔ e ∈ ready f := by
  apply same_ready (wide_append (singleton_width short))
  intro a
  rw [base_append (singleton_width short),CNF.eval_append,Bool.and_eq_true_iff]
  simp only [CNF.eval_cons,CNF.eval_nil,Bool.and_true]
  exact ⟨And.left,fun h => ⟨h,pays a h⟩⟩

private theorem ready_append_local {f : CNF Nat} {q : Clause Nat} (short : q.length ≤ 2)
    (pays : LocalConsequence f q) (e : Support) : e ∈ ready (f ++ [q]) ↔ e ∈ ready f := by
  rcases pays with frame | ⟨r,wide,pays⟩
  · exact ready_append_frame short frame e
  · exact ready_append_iff wide short pays e

theorem ready_append_locals {f extra : CNF Nat} (short : ∀ q ∈ extra,q.length ≤ 2)
    (pays : ∀ q ∈ extra, LocalConsequence f q) (e : Support) : e ∈ ready (f ++ extra) ↔ e ∈ ready f := by
  induction extra generalizing f with
  | nil => simp
  | cons q qs ih =>
    rw [show f ++ q :: qs = (f ++ [q]) ++ qs by simp]
    rw [ih (fun r used => short r (List.mem_cons_of_mem _ used)) ?_,
      ready_append_local (short q (by simp)) (pays q (by simp))]
    exact fun r used => local_mono (fun _ seen => List.mem_append_left _ seen)
      (pays r (List.mem_cons_of_mem _ used))

private theorem ready_restrict_locals {f extra : CNF Nat} (short : ∀ r ∈ extra,r.length ≤ 2)
    (pays : ∀ q ∈ extra, LocalConsequence f q) (pins : Clause Nat) (e : Support) :
    e ∈ ready ((f ++ extra).restrictList pins) ↔ e ∈ ready (f.restrictList pins) := by
  rw [list_distribute]
  apply ready_append_locals (restrict_small short pins) _ e
  intro q used
  obtain ⟨r,row,kept⟩ := restricted_origin used
  exact local_restrict (pays r row) kept

private theorem ready_append_duplicate {f old extra : CNF Nat} (shortOld : ∀ r ∈ old,r.length ≤ 2)
    (shortExtra : ∀ r ∈ extra,r.length ≤ 2) (sub : old ⊆ extra) (e : Support) :
    e ∈ ready ((f ++ old) ++ extra) ↔ e ∈ ready (f ++ extra) := by
  have wide : wideRows ((f ++ old) ++ extra) = wideRows (f ++ extra) := by
    rw [wide_append shortExtra,wide_append shortOld,wide_append shortExtra]
  apply same_ready wide _ e
  intro a
  rw [base_append shortExtra,base_append shortOld,base_append shortExtra,
    CNF.eval_append,CNF.eval_append,CNF.eval_append]
  simp only [Bool.and_eq_true_iff]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(CNF.eval_eq_true_iff ..).mpr fun r used =>
    (CNF.eval_eq_true_iff ..).mp h.2 _ (sub used)⟩,h.2⟩⟩

private theorem retained_blocks (f : CNF Nat) (edges : Family) :
    blocks (alphabet f) edges ⊆ blocks (alphabet f) (step (prepare f).2.1 edges) := by
  intro q used
  obtain ⟨e,hl,hr,absent,rfl⟩ := blocks_mem.mp used
  exact blocks_mem.mpr ⟨e,hl,hr,fun hit => absent ((step_sublist ..).subset hit),rfl⟩

theorem ready_restrict_step_iff (f context : CNF Nat) (edges : Family) (pins : Clause Nat) (e : Support) :
    e ∈ ready (((f ++ context) ++ blocks (alphabet f) (step (prepare f).2.1 edges)).restrictList pins) ↔
    e ∈ ready (((f ++ context) ++ blocks (alphabet f) edges).restrictList pins) := by
  let raw := f ++ context
  let old := blocks (alphabet f) edges
  let extra := blocks (alphabet f) (step (prepare f).2.1 edges)
  have shortOld := restrict_small (blocks_width (alphabet f) edges) pins
  have shortExtra := restrict_small (blocks_width (alphabet f) (step (prepare f).2.1 edges)) pins
  have repeated : e ∈ ready (((raw ++ old) ++ extra).restrictList pins) ↔
      e ∈ ready ((raw ++ extra).restrictList pins) := by
    rw [list_distribute (raw ++ old) extra pins,list_distribute raw old pins,list_distribute raw extra pins]
    exact ready_append_duplicate shortOld shortExtra (restriction_mono (retained_blocks f edges) pins) e
  have pays : ∀ q ∈ extra, LocalConsequence (raw ++ old) q := by
    intro q used
    apply local_mono (f := attach f edges) (fun r row => ?_) (.inr (after_step_entails used))
    change r ∈ f ++ old at row
    exact (List.mem_append.mp row).elim
      (fun hit => List.mem_append_left _ (List.mem_append_left _ hit)) (List.mem_append_right _)
  exact repeated.symm.trans
    (ready_restrict_locals (blocks_width (alphabet f) (step (prepare f).2.1 edges)) pays pins e)

theorem ready_restrict_iter_iff (f context : CNF Nat) (pins : Clause Nat) (i : Nat) (e : Support) :
    e ∈ ready (((f ++ context) ++ blocks (alphabet f) ((step (prepare f).2.1)^[i] (prepare f).2.2)).restrictList pins) ↔
    e ∈ ready ((f ++ context).restrictList pins) := by
  induction i with
  | zero =>
    apply ready_restrict_locals (blocks_width (alphabet f) (prepare f).2.2) _ pins e
    intro q used
    refine .inl fun a model => (CNF.eval_eq_true_iff ..).mp ((blocks_eval_iff ..).mpr ?_) q used
    have before := base_model_mono (f := f) (g := f ++ context) (fun _ h => List.mem_append_left _ h) model
    exact ((frame_attach_iff f (prepare f).2.2 a).mp ((initial_frame f a).mpr before)).2
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (ready_restrict_step_iff ..).trans ih

theorem ready_compileWith_restrict_iff (f context : CNF Nat) (pins : Clause Nat) (e : Support) :
    e ∈ ready ((compileWith f context).restrictList pins) ↔ e ∈ ready ((f ++ context).restrictList pins) := by
  have asIteration : ready f = (step (prepare f).2.1)^[(prepare f).2.2.length] (prepare f).2.2 :=
    (run_repr ..).1
  have atLast := ready_restrict_iter_iff f context pins (prepare f).2.2.length e
  rw [← asIteration] at atLast
  exact atLast

theorem compileWith_eval (f context : CNF Nat) (a : Nat → Bool) :
    (compileWith f context).eval a = (f ++ context).eval a := by
  have unchanged := compile_eval f a
  unfold compile attach at unchanged
  rw [CNF.eval_append] at unchanged
  simp only [compileWith,CNF.eval_append]
  cases h : f.eval a
  · simp
  · simp [h] at unchanged
    simp [unchanged]

private theorem base_of_no_wide {f : CNF Nat} (empty : wideRows f = []) : base f = f := by
  apply List.filter_eq_self.mpr
  intro r used
  apply decide_eq_true
  by_contra bigger
  have row : r ∈ wideRows f := List.mem_filter.mpr ⟨used,decide_eq_true (by omega)⟩
  rw [empty] at row
  exact List.not_mem_nil row

theorem inspect_compileWith_restrict_eq (f context : CNF Nat) (pins : Clause Nat) :
    Capacity.inspect ((compileWith f context).restrictList pins) = Capacity.inspect ((f ++ context).restrictList pins) := by
  let before := (f ++ context).restrictList pins
  let after := (compileWith f context).restrictList pins
  let bans := (blocks (alphabet f) (ready f)).restrictList pins
  have short := restrict_small (blocks_width (alphabet f) (ready f)) pins
  have decomposed : after = before ++ bans := list_distribute ..
  have wide : wideRows after = wideRows before := by rw [decomposed,wide_append short]
  refine inspect_eq_of_ready (f := before) (g := after) wide (ready_compileWith_restrict_iff f context pins) ?_ ?_
  · intro a model
    rw [decomposed,base_append short,CNF.eval_append,Bool.and_eq_true_iff] at model
    exact model.1
  · rintro empty ⟨a,model⟩
    have full : before.eval a = true := (base_of_no_wide empty) ▸ model
    have afterFull : after.eval a = true := by
      change ((compileWith f context).restrictList pins).eval a = true
      rw [CNF.eval_restrictList,compileWith_eval,← CNF.eval_restrictList]
      exact full
    exact ⟨a,(base_of_no_wide (wide.trans empty)).symm ▸ afterFull⟩

theorem inspect_compile_restrict_eq (f : CNF Nat) (pins : Clause Nat) :
    Capacity.inspect ((compile f).restrictList pins) = Capacity.inspect (f.restrictList pins) := by
  simpa [compileWith,compile,attach] using inspect_compileWith_restrict_eq f [] pins

def replayUnits (p : CNF Nat × Clause Nat) : CNF Nat :=
  let pins := denial p.2
  let more := sourceUnits ((compile p.1).restrictList pins)
  (p.1.restrictList pins).restrictList more

theorem inspect_replayed_units_eq (f : CNF Nat) (q : Clause Nat) :
    Capacity.inspect (ConditionalCapacity.residual (compile f) q) = Capacity.inspect (replayUnits (f,q)) := by
  unfold ConditionalCapacity.residual unitPrep replayUnits
  simpa only [CNF.restrictList,List.foldl_append] using
    inspect_compile_restrict_eq f (denial q ++ sourceUnits ((compile f).restrictList (denial q)))

theorem inspect_residual_eq_of_same_units (f : CNF Nat) (q : Clause Nat)
    (same : sourceUnits ((compile f).restrictList (denial q)) = sourceUnits (f.restrictList (denial q))) :
    Capacity.inspect (ConditionalCapacity.residual (compile f) q) =
      Capacity.inspect (ConditionalCapacity.residual f q) := by
  rw [inspect_replayed_units_eq,replayUnits]
  simp [ConditionalCapacity.residual,unitPrep,same]

def inspectBranch (p : CNF Nat × Clause Nat) : Option Bool :=
  (Capacity.inspect (ConditionalCapacity.residual p.1 p.2)).orElse fun _ =>
    Capacity.inspect (replayUnits p)

theorem inspectBranch_retains {f : CNF Nat} {q : Clause Nat} {b : Bool}
    (prior : Capacity.inspect (ConditionalCapacity.residual f q) = some b) : inspectBranch (f,q) = some b := by
  simp [inspectBranch,prior]

private theorem branch_compile_sat (f : CNF Nat) (q : Clause Nat) :
    ((compile f).restrictList (denial q)).Satisfiable ↔ (f.restrictList (denial q)).Satisfiable := by
  have same (a : Nat → Bool) : ((compile f).restrictList (denial q)).eval a =
      (f.restrictList (denial q)).eval a := by rw [CNF.eval_restrictList,CNF.eval_restrictList,compile_eval]
  exact ⟨fun ⟨a,model⟩ => ⟨a,(same a).symm.trans model⟩,fun ⟨a,model⟩ => ⟨a,(same a).trans model⟩⟩

theorem inspectBranch_exact {f : CNF Nat} {q : Clause Nat} {b : Bool} (hit : inspectBranch (f,q) = some b) :
    b = true ↔ (f.restrictList (denial q)).Satisfiable := by
  cases prior : Capacity.inspect (ConditionalCapacity.residual f q) with
  | none =>
    have after : Capacity.inspect (ConditionalCapacity.residual (compile f) q) = some b :=
      by simpa [inspectBranch,prior,← inspect_replayed_units_eq f q] using hit
    exact (Capacity.inspect_exact after).trans ((unitPrep_exact _).trans (branch_compile_sat f q))
  | some b₀ =>
    have same : b₀ = b := by simpa [inspectBranch,prior] using hit
    subst b₀
    exact (Capacity.inspect_exact prior).trans (unitPrep_exact _)

end CanonicalResidual.WidePairSupport.Reification.Conditioning
