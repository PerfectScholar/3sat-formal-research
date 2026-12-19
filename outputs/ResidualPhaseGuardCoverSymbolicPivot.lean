import ResidualPhaseGuardCoverQueries
import ResidualBoundedPivot

namespace CanonicalResidual.ProjectionWidth.GuardCover.Symbolic

open Cslib.Logic.PL
open WideAuxiliary.JointBoundary.GuardTable (active rowGuard)

private theorem phase_binary (p : BoundedPivot.Input) (bit : Bool)
    (wide : ∀ c ∈ p.1, c.length ≤ 3) : Binary (BoundedPivot.phase p bit) := by
  intro c hc
  obtain ⟨src,h,_,trim⟩ := CNF.mem_restrict.mp hc
  have keep : c.Sublist src := by rw [← trim]; exact List.filter_sublist
  have size := wide src (List.mem_filter.mp h).1
  obtain ⟨l,hl,atPivot⟩ := List.any_eq_true.mp (List.mem_filter.mp h).2
  simp only [BoundedPivot.endpoints,Bool.or_self,beq_iff_eq] at atPivot
  have different : c ≠ src := by
    intro eq
    have appears : l ∈ c := eq ▸ hl
    have used : l.1 ∈ (BoundedPivot.phase p bit).vars := CNF.mem_vars.mpr ⟨c,hc,l.2,appears⟩
    exact CNF.notMem_vars_restrict _ _ _ (atPivot ▸ used)
  have strict := keep.length_le.lt_of_ne (fun eq => different (keep.eq_of_length eq))
  omega

def pivotSides (p : BoundedPivot.Input) : Unate.Phases :=
  (BoundedPivot.phase p false,BoundedPivot.phase p true)

theorem pivotSides_binary (p : BoundedPivot.Input) (wide : ∀ c ∈ p.1, c.length ≤ 3) :
    Binary (pivotSides p).1 ∧ Binary (pivotSides p).2 :=
  ⟨phase_binary p false wide,phase_binary p true wide⟩

theorem pivot_faces_exact (p : BoundedPivot.Input) (cut : Cut) (a : Nat → Bool) :
    (BoundedPivot.output p).eval a = true ↔
      (BoundedPivot.outsideRows p).eval a = true ∧ Model (faces cut (pivotSides p)) a := by
  rw [faces_exact]
  simp [BoundedPivot.output,CNF.eval_append,BoundedPivot.summary_eval,Unate.model,pivotSides,
    BoundedPivot.phase,CNF.eval_restrict,Bool.exists_bool]

theorem bodyOptions_width {cut : Cut} {p : Unate.Phases} (first : Binary p.1) (second : Binary p.2) :
    ∀ r ∈ bodyOptions cut p, r.length ≤ 4 := by
  intro r hr
  obtain ⟨u,hu,tail⟩ := List.mem_flatMap.mp hr
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp tail
  have left : (outside cut u).length ≤ 2 := (List.length_filter_le _ _).trans (first u hu)
  have right : (outside cut v).length ≤ 2 := (List.length_filter_le _ _).trans (second v hv)
  have kept := (List.dedup_sublist ((outside cut u) ++ (outside cut v))).length_le
  rw [List.length_append] at kept
  omega

theorem width_three_body_test {cut : Cut} {p : Unate.Phases} {r : Clause Nat} {guards : CNF Nat}
    (first : Binary p.1) (second : Binary p.2) (source : r ∈ bodyOptions cut p) (nonempty : r ≠ [])
    (fits : ∀ g ∈ guards, r.length + g.length ≤ 3) (scope : ∀ g ∈ guards, ∀ l ∈ g, l.1 ∈ cut) :
    hasMiss cut p r guards = true ↔
      ∃ b, r.toFinset ∈ minimal (faces cut p b) ∧
        ∀ g ∈ guards, ¬ active (rowGuard cut.toFinset g) b := by
  have positive : 0 < r.length := List.length_pos_iff.mpr nonempty
  exact hasMiss_phase first second (fun g hg => by have h := fits g hg; omega)
    (bodyOptions_width first second r source) scope

private theorem selected_scope {cut : Cut} {f : CNF Nat} {r c : Clause Nat} (hc : c ∈ selected cut r f) :
    ∀ l ∈ c, l.1 ∈ cut := by
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp hc
  exact fun l hl => List.contains_iff_mem.mp (List.mem_filter.mp hl).2

theorem empty_covered_by_short_pairs {cut : Cut} {p : Unate.Phases}
    (fits : ∀ u ∈ selected cut [] p.1, ∀ v ∈ selected cut [] p.2, ∀ a : Nat → Bool,
      u.eval a = false → v.eval a = false → (u ++ v).dedup.length ≤ 3)
    (b : Context cut.toFinset) (need : (∅ : Row) ∈ minimal (faces cut p b)) :
    ∃ u ∈ selected cut [] p.1, ∃ v ∈ selected cut [] p.2,
      (u ++ v).dedup.length ≤ 3 ∧ Legal (faces cut p) ⟨∅,rowGuard cut.toFinset (u ++ v).dedup⟩ ∧
      active (rowGuard cut.toFinset (u ++ v).dedup) b := by
  let a := paste b (fun _ => false)
  have phase : phaseOf cut.toFinset a = b := phaseOf_paste ..
  have wanted : ([] : Clause Nat).toFinset ∈ minimal (faces cut p (phaseOf cut.toFinset a)) :=
    phase.symm ▸ need
  obtain ⟨left,right,_⟩ := (demand_iff cut p [] a).mp wanted
  obtain ⟨u,hu,noU⟩ := clause_false_iff.mp left
  obtain ⟨v,hv,noV⟩ := clause_false_iff.mp right
  have scope : ∀ l ∈ (u ++ v).dedup, l.1 ∈ cut := fun l hl =>
    (List.mem_append.mp (List.mem_dedup.mp hl)).elim (selected_scope hu l) (selected_scope hv l)
  refine ⟨u,hu,v,hv,fits u hu v hv a noU noV,
    (legal_iff_implications cut p [] (u ++ v).dedup scope).mpr ⟨?_,?_⟩,?_⟩
  · intro x yes
    obtain ⟨l,hl,good⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp yes u hu)
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,List.mem_dedup.mpr (List.mem_append_left _ hl),good⟩
  · intro x yes
    obtain ⟨l,hl,good⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp yes v hv)
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,List.mem_dedup.mpr (List.mem_append_right _ hl),good⟩
  · apply phase ▸ (active_clause scope a).mpr ?_
    apply Unate.clause_failed.mpr
    intro l hl
    exact (List.mem_append.mp (List.mem_dedup.mp hl)).elim
      (Unate.clause_failed.mp noU l) (Unate.clause_failed.mp noV l)

end CanonicalResidual.ProjectionWidth.GuardCover.Symbolic
