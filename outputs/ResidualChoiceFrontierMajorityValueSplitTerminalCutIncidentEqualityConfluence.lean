import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityProjection

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality

open SignedSharing (Triple Form)
open Ports.Closure (cleaned tautology coalesce withoutRow quotient cleanStep equalityRow)

structure Reduction (input output : Query) (ρ : Nat → Nat) : Prop where
  projection : Projection input output ρ
  decreases : ∀ x,ρ x ≤ x
  absorbs : ∀ target σ, select target = none → Projection input target σ → ∀ x,σ (ρ x) = σ x

theorem Reduction.refl (q : Query) : Reduction q q id :=
  ⟨Projection.refl _,fun _ => le_rfl,fun _ _ _ _ _ => rfl⟩

theorem Reduction.trans {a b c : Query} {ρ σ : Nat → Nat}
    (l : Reduction a b ρ) (r : Reduction b c σ) : Reduction a c (σ ∘ ρ) := by
  refine ⟨l.projection.trans r.projection,fun x => (r.decreases (ρ x)).trans (l.decreases x),?_⟩
  intro target τ fixed transported x
  have first := l.absorbs target τ fixed transported
  have second := r.absorbs target τ fixed (l.projection.factor transported first)
  exact (second (ρ x)).trans (first x)

private theorem coalesce_factor {p : Nat × Nat} {σ : Nat → Nat} (hit : σ p.1 = σ p.2) (x : Nat) :
    σ (coalesce p x) = σ x := by
  by_cases largest : x = max p.1 p.2
  · rw [coalesce,ite_eq_left largest,largest]
    rcases Nat.le_total p.1 p.2 with le | ge
    · simpa only [min_eq_left le,max_eq_right le] using hit
    · simpa only [min_eq_right ge,max_eq_left ge] using hit.symm
  · rw [coalesce,ite_eq_right largest]

theorem reduction_cleaned (q : Query) : Reduction q (cleaned q.1,q.2) id := by
  have idRows := (Projection.refl q).rows
  exact ⟨⟨(cleaned_idempotent _).trans idRows,rfl⟩,fun _ => le_rfl,fun _ _ _ _ _ => rfl⟩

theorem reduction_quotient {q : Query} {p x : Nat} (hit : recognizes q.1 p x = true) :
    Reduction q (quotient q (p,x)) (coalesce (p,x)) := by
  refine ⟨⟨rfl,rfl⟩,Ports.Closure.coalesce_le _,?_⟩
  intro out σ fixed proof y
  exact coalesce_factor (p := (p,x)) (σ := σ) (proof.fixed_absorbs fixed hit) y

private theorem cleaned_map_without {f : Form} {r : Triple} {ρ : Nat → Nat}
    (gone : tautology (Pivot.rename ρ r) = true) :
    cleaned ((withoutRow f r).map (Pivot.rename ρ)) = cleaned (f.map (Pivot.rename ρ)) := by
  simp only [cleaned,withoutRow,List.filter_map,List.filter_filter]
  apply congrArg (List.map (Pivot.rename ρ))
  apply List.filter_congr
  intro t _
  by_cases h : t = r <;> simp [h,gone]

theorem reduction_unit {q : Query} {r : Triple} (listed : r ∈ q.1) (unit : equalityRow r = true) :
    Reduction q (quotient (withoutRow (cleaned q.1) r,q.2) (r.1,r.2.1))
      (coalesce (r.1,r.2.1)) := by
  let p := (r.1,r.2.1)
  let ρ := coalesce p
  have gone : tautology (Pivot.rename ρ r) = true :=
    (tautology_exact _).mpr (Or.inl (Ports.Closure.coalesce_ports p))
  refine ⟨⟨?_,rfl⟩,Ports.Closure.coalesce_le p,?_⟩
  · change cleaned ((withoutRow (cleaned q.1) r).map (Pivot.rename ρ)) =
      cleaned (q.1.map (Pivot.rename ρ))
    rw [cleaned_map_without gone,cleaned_map_cleaned]
  · intro out σ fixed proof y
    exact coalesce_factor (p := p) (σ := σ) (proof.fixed_absorbs fixed (unit_recognized listed unit)) y

theorem cleanStep_reduces {q out : Query} (hit : cleanStep q = some out) : ∃ ρ,Reduction q out ρ := by
  cases h : (cleaned q.1).find? equalityRow with
  | none =>
    by_cases shorter : (cleaned q.1).length < q.1.length
    · have eq : (cleaned q.1,q.2) = out := by simpa [cleanStep,h,shorter] using hit
      exact ⟨_,eq ▸ reduction_cleaned q⟩
    · simp [cleanStep,h,shorter] at hit
  | some r =>
    have eq : quotient (withoutRow (cleaned q.1) r,q.2) (r.1,r.2.1) = out := by
      simpa [cleanStep,h] using hit
    have listed := (Ports.Closure.cleaned_sublist q.1).subset (List.mem_of_find?_eq_some h)
    exact ⟨_,eq ▸ reduction_unit listed (List.find?_some h)⟩

theorem select_reduces {q out : Query} (hit : select q = some out) : ∃ ρ,Reduction q out ρ := by
  rcases select_cases hit with early | ⟨p,x,pair,clean⟩
  · exact cleanStep_reduces early
  · obtain ⟨σ,post⟩ := cleanStep_reduces clean
    exact ⟨_,(reduction_quotient (first_hit pair).2.2.2).trans post⟩

theorem step_reduces (q : Query) : ∃ ρ,Reduction q (step q) ρ := by
  cases h : select q with
  | none => exact ⟨id,by simpa [step,h] using Reduction.refl q⟩
  | some out => simpa only [step,h,Option.getD_some] using select_reduces h

theorem iterate_reduces (q : Query) (n : Nat) : ∃ ρ,Reduction q (step^[n] q) ρ := by
  induction n with
  | zero => exact ⟨_,Reduction.refl q⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨ρ,prior⟩ := ih
    obtain ⟨σ,post⟩ := step_reduces (step^[k] q)
    exact ⟨_,prior.trans post⟩

theorem core_reduces (q : Query) : ∃ ρ,Reduction q (core q) ρ :=
  iterate_reduces q q.1.length

theorem fixed_cleaned {q : Query} (stop : select q = none) : cleaned q.1 = q.1 := by
  have clean := ((select_none _).mp stop).1
  apply (Ports.Closure.cleaned_sublist _).eq_of_length_le
  by_contra! short
  cases h : (cleaned q.1).find? equalityRow <;> simp [cleanStep,h,short] at clean

theorem Reduction.normal_unique {q a b : Query} {ρ σ : Nat → Nat}
    (l : Reduction q a ρ) (r : Reduction q b σ) (la : select a = none) (rb : select b = none) :
    ρ = σ ∧ a = b := by
  have left := r.absorbs a ρ la l.projection
  have right := l.absorbs b σ rb r.projection
  have mapEq : ρ = σ := funext fun x => Nat.le_antisymm
    ((left x).ge.trans (l.decreases (σ x))) ((right x).ge.trans (r.decreases (ρ x)))
  refine ⟨mapEq,?_⟩
  subst σ
  apply Prod.ext
  · rw [← fixed_cleaned la,← fixed_cleaned rb,l.projection.rows,r.projection.rows]
  · rw [l.projection.pins,r.projection.pins]

theorem Reduction.normal_least {q out : Query} {ρ : Nat → Nat}
    (path : Reduction q out ρ) (stop : select out = none) (x : Nat) :
    ρ (ρ x) = ρ x ∧ ∀ y,ρ y = ρ x → ρ x ≤ y := by
  refine ⟨path.absorbs out ρ stop path.projection x,?_⟩
  intro y same
  rw [← same]
  exact path.decreases y

theorem Reduction.normal_recognizes {q out : Query} {ρ : Nat → Nat}
    (path : Reduction q out ρ) (stop : select out = none) {p x : Nat}
    (hit : recognizes q.1 p x = true) : ρ p = ρ x :=
  path.projection.fixed_absorbs stop hit

theorem Reduction.normal_rows {q out : Query} {ρ : Nat → Nat}
    (path : Reduction q out ρ) (stop : select out = none) :
    out.1 = cleaned (q.1.map (Pivot.rename ρ)) :=
  (fixed_cleaned stop).symm.trans path.projection.rows

theorem core_after_reduction {q middle : Query} {ρ : Nat → Nat} (prior : Reduction q middle ρ) :
    core middle = core q := by
  obtain ⟨σ,post⟩ := core_reduces middle
  obtain ⟨τ,baseline⟩ := core_reduces q
  exact ((prior.trans post).normal_unique baseline (core_fixed middle) (core_fixed q)).2

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality
