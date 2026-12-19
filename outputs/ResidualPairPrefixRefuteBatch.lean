import ResidualPairPrefixRefute
import ResidualCoveredPivotClosure

/-! Certify overlapping proposed erasures against a common retained formula. -/
namespace CanonicalResidual.PairPrefixRefute

open Cslib.Logic.PL
open UniformAutarky (erase erase_sublist mem_erase)
open PairProjection (outsideRows)

abbrev Picks := List (Nat × Nat)

def scope (ps : Picks) : List Nat := ps.flatMap fun p => [p.1,p.2]
def retained (f : CNF Nat) (ps : Picks) : CNF Nat := erase (scope ps) f

def batchReady (d : Nat) (f : CNF Nat) (ps : Picks) : Bool :=
  ps.all fun p => safeAgainst d (retained f ps) (f,p)

def batch (d : Nat) (f : CNF Nat) (ps : Picks) : CNF Nat :=
  if batchReady d f ps then retained f ps else f

theorem retained_cons (f : CNF Nat) (p : Nat × Nat) (ps : Picks) :
    retained f (p::ps) = retained (outsideRows (f,p)) ps := by
  simp only [retained,scope,List.flatMap_cons,CoveredPivot.erase_append,PairUniversalErase.outside_eq_erase]

private theorem retained_nil (f : CNF Nat) : retained f [] = f := by
  unfold retained scope erase
  apply List.filter_eq_self.mpr
  intro r _
  have no : UniformAutarky.touches ([] : List Nat) r = false := by
    apply Bool.eq_false_of_not_eq_true
    intro touches
    obtain ⟨_,_,impossible⟩ := (UniformAutarky.touches_iff ..).mp touches
    simp at impossible
  simp [no]

theorem batch_tail_ready {d : Nat} {f : CNF Nat} {p : Nat × Nat} {ps : Picks}
    (ready : batchReady d f (p::ps) = true) : batchReady d (outsideRows (f,p)) ps = true := by
  simp only [batchReady,List.all_eq_true] at ready ⊢
  intro q used
  rw [← retained_cons]
  exact against_mono_formula d _ (fun _ hr => (List.mem_filter.mp hr).1)
    (ready q (List.mem_cons_of_mem _ used))

theorem retained_exact {d : Nat} {f : CNF Nat} {ps : Picks} (ready : batchReady d f ps = true)
    (a : Nat → Bool) : (retained f ps).eval a = true ↔
      ∃ b : Nat → Bool, f.eval b = true ∧ ∀ v, v ∉ scope ps → b v = a v := by
  induction ps generalizing f a with
  | nil =>
    rw [retained_nil]
    refine ⟨fun h => ⟨a,h,fun _ _ => rfl⟩,?_⟩
    rintro ⟨b,model,agree⟩
    exact (CNF.eval_congr (fun v _ => agree v (List.not_mem_nil))).symm.trans model
  | cons p ps ih =>
    let g := outsideRows (f,p)
    have frame : retained f (p::ps) = retained g ps := retained_cons f p ps
    have readyRest := batch_tail_ready ready
    have readyFirst : safeAgainst d (retained f (p::ps)) (f,p) = true :=
      List.all_eq_true.mp ready p (by simp)
    have first : ∀ a, g.eval a = true ↔ ∃ b : Nat → Bool,
        (∀ v, v ≠ p.1 → v ≠ p.2 → b v = a v) ∧ f.eval b = true := by
      apply against_outside_exact _ readyFirst
      intro r hr
      have kept : r ∈ retained g ps := by rw [← frame]; exact hr
      exact (erase_sublist (scope ps) g).subset kept
    constructor
    · rw [frame,ih readyRest]
      rintro ⟨middle,model,agree⟩
      obtain ⟨b,keep,valid⟩ := (first middle).mp model
      refine ⟨b,valid,fun v live => ?_⟩
      have live' : v ≠ p.1 ∧ v ≠ p.2 ∧ v ∉ scope ps := by simpa [scope] using live
      exact (keep v live'.1 live'.2.1).trans (agree v live'.2.2)
    · rintro ⟨b,model,agree⟩
      have values : ∀ v ∈ (retained f (p::ps)).vars,b v = a v := by
        intro v live
        obtain ⟨r,hr,sign,used⟩ := CNF.mem_vars.mp live
        exact agree v (fun hit => (mem_erase.mp hr).2 (v,sign) used (List.mem_toFinset.mpr hit))
      rw [← CNF.eval_congr values]
      exact (CNF.eval_eq_true_iff ..).mpr fun r hr =>
        (CNF.eval_eq_true_iff ..).mp model r ((erase_sublist (scope (p::ps)) f).subset hr)

theorem batch_sublist (d : Nat) (f : CNF Nat) (ps : Picks) : (batch d f ps).Sublist f := by
  unfold batch
  split
  · exact erase_sublist (scope ps) f
  · exact List.Sublist.refl _

theorem batch_lifts (d : Nat) (f : CNF Nat) (ps : Picks) (a : Nat → Bool) :
    (batch d f ps).eval a = true ↔ ∃ b : Nat → Bool,
      f.eval b = true ∧ ∀ v ∈ (batch d f ps).vars,b v = a v := by
  constructor
  · intro yes
    cases h : batchReady d f ps
    · exact ⟨a,by simpa [batch,h] using yes,fun _ _ => rfl⟩
    · simp only [batch,h,ite_true] at yes ⊢
      obtain ⟨b,model,agree⟩ := (retained_exact h a).mp yes
      refine ⟨b,model,fun v live => agree v ?_⟩
      obtain ⟨r,hr,sign,used⟩ := CNF.mem_vars.mp live
      exact fun inScope => (mem_erase.mp hr).2 (v,sign) used (List.mem_toFinset.mpr inScope)
  · rintro ⟨b,model,agree⟩
    rw [← CNF.eval_congr agree]
    exact (CNF.eval_eq_true_iff ..).mpr fun r hr =>
      (CNF.eval_eq_true_iff ..).mp model r ((batch_sublist d f ps).subset hr)

theorem batch_sat (d : Nat) (f : CNF Nat) (ps : Picks) : (batch d f ps).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨b,valid,_⟩ := (batch_lifts d f ps a).mp model
    exact ⟨b,valid⟩
  · rintro ⟨a,valid⟩
    exact ⟨a,(batch_lifts d f ps a).mpr ⟨a,valid,fun _ _ => rfl⟩⟩

end CanonicalResidual.PairPrefixRefute
