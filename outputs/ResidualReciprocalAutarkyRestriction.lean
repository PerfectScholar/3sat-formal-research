import ResidualReciprocalAutarkyErase

/-! A smaller formula cannot keep a clause that had a two-name autarky witness before deletion. -/
namespace CanonicalResidual.ReciprocalAutarky

open Cslib.Logic.PL

set_option maxHeartbeats 580000

private theorem bad_subset {g f : CNF Nat} (sub : g ⊆ f) (l : Literal Nat) : bad g l ⊆ bad f l := by
  intro r hr
  obtain ⟨used,denied,absent⟩ := bad_mem.mp hr
  exact bad_mem.mpr ⟨sub used,denied,absent⟩

theorem live_domain_restrict {g f : CNF Nat} (sub : g ⊆ f) {v : Nat} (live : v ∈ g.vars) :
    v ∈ domain f → v ∈ domain g := by
  rintro old
  obtain ⟨l,rfl,mark⟩ := mem_domain.mp old
  have adverse := bad_subset sub l
  have accepts : bad g l = [] ∨ ∃ q : Literal Nat,q.1 ∈ g.vars ∧ q.1 ≠ l.1 ∧ Needs g l q ∧ Needs g q l := by
    rcases ((marked_exact f l).mp mark).2 with pure | ⟨q,_,apart,left,right⟩
    · exact .inl (List.eq_nil_iff_forall_not_mem.mpr fun r hr => List.not_mem_nil (pure ▸ adverse hr))
    · by_cases used : q.1 ∈ g.vars
      · exact .inr ⟨q,used,apart,fun r hr => left r (adverse hr),fun r hr => right r (bad_subset sub q hr)⟩
      · apply Or.inl
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro r hr
        have present := left r (adverse hr)
        exact used (CNF.mem_vars.mpr ⟨r,(bad_mem.mp hr).1,q.2,by simpa only [Prod.eta] using present⟩)
  exact mem_domain.mpr ⟨l,rfl,(marked_exact g l).mpr ⟨live,accepts⟩⟩

theorem step_mono {g f : CNF Nat} (sub : g.Sublist f) : (step g).Sublist (step f) := by
  let keep := fun r => !UniformAutarky.touches (domain f) r
  have kept : ∀ r ∈ step g, keep r = true := by
    intro r hr
    by_cases touch : UniformAutarky.touches (domain f) r = true
    · exfalso
      obtain ⟨l,hl,used⟩ := (UniformAutarky.touches_iff ..).mp touch
      have live : l.1 ∈ g.vars := CNF.mem_vars.mpr ⟨r,(UniformAutarky.mem_erase.mp hr).1,l.2,
        by simpa only [Prod.eta] using hl⟩
      exact (UniformAutarky.mem_erase.mp hr).2 l hl (List.mem_toFinset.mpr
        (live_domain_restrict sub.subset live (List.mem_toFinset.mp used)))
    · simp [keep,touch]
  rw [← List.filter_eq_self.mpr kept]
  exact ((step_sublist g).filter keep).trans (sub.filter keep)

theorem closure_stable (f : CNF Nat) : step (closure f) = closure f := (step_eq_iff _).mpr (closure_fixed f)

theorem iterate_eq_closure (f : CNF Nat) {n : Nat} (enough : f.length ≤ n) : (step^[n]) f = closure f := by
  rw [← Nat.sub_add_cancel enough,Function.iterate_add_apply]
  change (step^[n-f.length]) (closure f) = closure f
  exact Function.iterate_fixed (closure_stable f) _

theorem closure_after_step (f : CNF Nat) : closure (step f) = closure f := by
  rw [← iterate_eq_closure (step f) (step_sublist f).length_le,← Function.iterate_succ_apply]
  exact iterate_eq_closure f (Nat.le_succ _)

theorem closure_mono {g f : CNF Nat} (sub : g.Sublist f) : (closure g).Sublist (closure f) := by
  have mono (n : Nat) : ((step^[n]) g).Sublist ((step^[n]) f) := by
    induction n with
    | zero => exact sub
    | succ n ih => simpa only [Function.iterate_succ_apply'] using step_mono ih
  have result := mono f.length
  rw [iterate_eq_closure g sub.length_le,iterate_eq_closure f le_rfl] at result
  exact result

theorem closure_sandwich {core enlarged : CNF Nat} (inside : core.Sublist enlarged)
    (removed : (step enlarged).Sublist core) : closure enlarged = closure core := by
  have direct := closure_mono removed
  rw [closure_after_step] at direct
  exact direct.antisymm (closure_mono inside)

end CanonicalResidual.ReciprocalAutarky
