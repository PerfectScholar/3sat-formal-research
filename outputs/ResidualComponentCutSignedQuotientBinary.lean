import ResidualComponentCutLocalClosure
import ResidualSemanticSupportSplitDerivation

/-! Exact projection of 2-CNF gives proofs of every consequence on at most two names. -/
namespace CanonicalResidual.ComponentCutSignedQuotient

open Cslib.Logic.PL Finset
open SemanticSupport
open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.ComponentCuts.Width

private theorem binary_phase {f : CNF Nat} (width : RowBound f 2) (v : Nat) (b : Bool) :
    RowBound (BoundedPivot.phase (f,v) b) 1 := by
  intro r used
  obtain ⟨c,source,omitted,rfl⟩ := CNF.mem_restrict.mp used
  have inside := List.mem_filter.mp source
  have touched : PairProjection.touches (v,v) c = true := inside.2
  obtain ⟨l,hl,atSite⟩ := List.any_eq_true.mp touched
  have name : l.1 = v := by simpa using atSite
  have other : l.2 ≠ b := by
    intro same
    have identity : l = (v,b) := Prod.ext name same
    exact omitted (identity ▸ hl)
  have bit : l.2 = !b := by cases b <;> cases hb : l.2 <;> simp_all
  have identity : l = (v,!b) := Prod.ext name bit
  have deleted : (v,!b) ∈ c := identity ▸ hl
  have less : (c.filter (fun l => decide (l ≠ (v,!b)))).length < c.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨_,deleted,by simp⟩
  have room := width c inside.1
  change (c.filter (fun l => decide (l ≠ (v,!b)))).length ≤ 1
  omega

private theorem binary_summary {f : CNF Nat} (width : RowBound f 2) (v : Nat) :
    RowBound (BoundedPivot.summary (f,v)) 2 := by
  intro r used
  obtain ⟨word,fromSummary,rfl⟩ := List.mem_map.mp used
  obtain ⟨p,hp,right⟩ := List.mem_flatMap.mp fromSummary
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp right
  have first := binary_phase width v false p hp
  have second := binary_phase width v true q hq
  apply (List.dedup_sublist _).length_le.trans
  simp only [List.length_append]
  omega

private theorem binary_output {f : CNF Nat} (width : RowBound f 2) (v : Nat) :
    RowBound (BoundedPivot.output (f,v)) 2 := by
  intro r used
  rcases List.mem_append.mp used with old | added
  · exact width r (List.mem_filter.mp old).1
  · exact binary_summary width v r added

private theorem output_vars {f : CNF Nat} {v x : Nat} (used : x ∈ (BoundedPivot.output (f,v)).vars) :
    x ∈ f.vars ∧ x ≠ v := by
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp used
  obtain ⟨c,hc,lit⟩ := List.mem_flatten.mp
    (BoundedPivot.output_literals (p := (f,v)) (List.mem_flatten.mpr ⟨r,hr,hl⟩))
  exact ⟨CNF.mem_vars.mpr ⟨c,hc,b,lit⟩,fun same => BoundedPivot.output_notMem (f,v) (same ▸ used)⟩

private def project (f : CNF Nat) (xs : List Nat) : CNF Nat :=
  xs.foldl (fun g x => BoundedPivot.output (g,x)) f

private theorem project_rows {input : Fact Nat → Prop} (f : CNF Nat) (xs : List Nat)
    (width : RowBound f 2) (rows : RowsFrom input 2 f) :
    RowBound (project f xs) 2 ∧ RowsFrom input 2 (project f xs) := by
  induction xs generalizing f with
  | nil => exact ⟨width,rows⟩
  | cons x xs ih =>
    exact ih (BoundedPivot.output (f,x)) (binary_output width x)
      (ComponentCutLocalClosure.project_rows (binary_summary width x) rows)

private theorem project_vars (f : CNF Nat) (xs : List Nat) {v : Nat}
    (used : v ∈ (project f xs).vars) : v ∈ f.vars ∧ v ∉ xs := by
  induction xs generalizing f with
  | nil => exact ⟨used,by simp⟩
  | cons x xs ih =>
    have rest := ih (BoundedPivot.output (f,x)) used
    have here := output_vars rest.1
    exact ⟨here.1,by simp [here.2,rest.2]⟩

private theorem project_lift (f : CNF Nat) (xs : List Nat) (a : Nat → Bool)
    (model : (project f xs).eval a = true) :
    ∃ b : Nat → Bool, f.eval b = true ∧ ∀ v ∉ xs, b v = a v := by
  induction xs generalizing f with
  | nil => exact ⟨a,model,fun _ _ => rfl⟩
  | cons x xs ih =>
    obtain ⟨b,rest,agree⟩ := ih (BoundedPivot.output (f,x)) model
    obtain ⟨bit,yes⟩ := (BoundedPivot.output_exact (f,x) b).mp rest
    refine ⟨Function.update b x bit,yes,fun v outside => ?_⟩
    have other : v ≠ x ∧ v ∉ xs := by simpa only [List.mem_cons,not_or] using outside
    rw [Function.update_of_ne other.1]
    exact agree v other.2

theorem binary_consequence {f : CNF Nat} (width : RowBound f 2) (p : Fact Nat)
    (small : p.scope.card ≤ 2) (entails : ∀ a, f.eval a = true → p.holds a) :
    Derivation (ClauseInputs f) 2 2 p := by
  let hidden := f.distinctVars.filter fun x => decide (x ∉ p.scope)
  let g := project f hidden
  let items := g.map clauseFact
  have scope : ∀ q ∈ items, q.scope ⊆ p.scope := by
    intro q hq v hv
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    have seen : l.1 ∈ g.vars := CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩
    obtain ⟨source,kept⟩ := project_vars f hidden seen
    by_contra outside
    exact kept (List.mem_filter.mpr ⟨CNF.mem_distinctVars.mpr source,decide_eq_true outside⟩)
  have roots : RowsFrom (ClauseInputs f) 2 g := (project_rows f hidden width (row_input width)).2
  have derivation := derive_conjunction (input := ClauseInputs f) (by decide : 2 ≤ 2) small items scope (by
    intro q hq
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
    exact roots r hr)
  apply infer_one small derivation
  intro a claims
  have yes : g.eval a = true := (CNF.eval_eq_true_iff ..).mpr fun r hr =>
    claims (clauseFact r) (List.mem_map_of_mem hr)
  obtain ⟨b,model,agrees⟩ := project_lift f hidden a yes
  apply (p.equalOn (a := b) (b := a) ?_).mp (entails b model)
  intro x hx
  apply agrees x
  intro removed
  exact (of_decide_eq_true (List.mem_filter.mp removed).2 : x ∉ p.scope) hx

end CanonicalResidual.ComponentCutSignedQuotient
