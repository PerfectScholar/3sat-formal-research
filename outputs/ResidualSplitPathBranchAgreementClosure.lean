import ResidualSplitPathBranchAgreementSound

namespace CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BranchAgreement

open Cslib.Logic.PL
open SeedBoundary (Context)

private theorem canonical_filter (base : Facts) (test : Fact → Bool) :
    base.filter test = base.filter (base.filter test).contains := by
  apply List.filter_congr
  intro e inBase
  simp [inBase]

private theorem reaches_fixed {base : Facts} {step : Facts → Facts}
    (canonical : ∀ s, step s = base.filter (step s).contains)
    (inflates : ∀ s, s ⊆ base → s ⊆ step s)
    {s : Facts} (initial : s = base.filter s.contains) {n : Nat}
    (budget : base.toFinset.card ≤ s.toFinset.card+n) :
    step (step^[n] s) = step^[n] s := by
  have strict {s : Facts} (hs : s = base.filter s.contains) (different : step s ≠ s) :
      s.toFinset.card < (step s).toFinset.card := by
    have sub : s ⊆ base := fun e he => List.mem_of_mem_filter (hs ▸ he)
    have inclusion : s.toFinset ⊆ (step s).toFinset := fun e he =>
      List.mem_toFinset.mpr (inflates s sub (List.mem_toFinset.mp he))
    apply Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨inclusion,?_⟩)
    intro same
    apply different
    have filterEq : base.filter (step s).contains = base.filter s.contains := by
      apply List.filter_congr
      intro e _
      apply Bool.eq_iff_iff.mpr
      simpa only [List.contains_iff_mem,List.mem_toFinset] using
        (show e ∈ (step s).toFinset ↔ e ∈ s.toFinset from same ▸ Iff.rfl)
    exact (canonical s).trans (filterEq.trans hs.symm)
  induction n generalizing s with
  | zero =>
    change step s = s
    by_contra different
    have larger := strict initial different
    have cap : (step s).toFinset.card ≤ base.toFinset.card := Finset.card_le_card fun e he =>
      List.mem_toFinset.mpr (List.mem_of_mem_filter (canonical s ▸ List.mem_toFinset.mp he))
    omega
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    by_cases same : step s = s
    · rw [same,Function.iterate_fixed same n,same]
    · have larger := strict initial same
      exact ih (canonical _) (by omega)

theorem close_fixed (ctx : Context) (p : Lit) : share ctx (close ctx p) = close ctx p := by
  rw [close,run_eq]
  exact reaches_fixed (fun _ => canonical_filter _ _)
    (fun s sub _ h => List.mem_filter.mpr
      ⟨sub h,Bool.or_eq_true_iff.mpr (.inl (List.contains_iff_mem.mpr h))⟩)
    (canonical_filter _ _) (by have h := List.toFinset_card_le (roster ctx.2.2); omega)

theorem initial_sub_close (ctx : Context) (p : Lit) : initial ctx p ⊆ close ctx p := by
  rw [close,run_eq]
  have on (i : Nat) : ((share ctx)^[i] (initial ctx p)).Sublist (roster ctx.2.2) := by
    cases i with
    | zero => exact List.filter_sublist
    | succ n => rw [Function.iterate_succ_apply']; exact share_sublist _ _
  have always (i : Nat) : initial ctx p ⊆ (share ctx)^[i] (initial ctx p) := by
    induction i with
    | zero => exact fun _ h => h
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      intro e he
      exact List.mem_filter.mpr ⟨(on n).subset (ih he),Bool.or_eq_true_iff.mpr (.inl (List.contains_iff_mem.mpr (ih he)))⟩
  exact always _

theorem common_at_fixed {ctx : Context} {p : Lit} {e : Fact} {r : Clause Nat}
    (live : e ∈ roster ctx.2.2) (row : r ∈ ctx.1.1)
    (hit : SeedAutarky.trigger (chosen (close ctx p)) r = true)
    (each : common (table ctx (close ctx p)) e r = true) : e ∈ close ctx p := by
  rw [← close_fixed ctx p]
  exact List.mem_filter.mpr ⟨live,Bool.or_eq_true_iff.mpr
    (.inr (List.any_eq_true.mpr ⟨r,row,Bool.and_eq_true_iff.mpr ⟨hit,each⟩⟩))⟩

end CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BranchAgreement
