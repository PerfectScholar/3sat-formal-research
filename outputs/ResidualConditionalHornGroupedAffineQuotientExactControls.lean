import ResidualConditionalHornGroupedAffineQuotientExact
import ResidualConditionalHornGroupedAffineQuotientControls

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Controls

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 19500
set_option maxHeartbeats 5200000

theorem persists_under_binary_consequences {f g : Rows} {r : Row}
    (present : r ∈ f) (distinct : r.Nodup) (wide : 2 < r.length)
    (thin : ∀ q ∈ g,q.length ≤ 2) (consequence : ∀ a,f.eval a = true → g.eval a = true)
    (separates : ∀ l ∈ r, ∃ a : Nat → Bool, f.eval a = true ∧
      ∀ k ∈ r,k ≠ l → a k.1 = !k.2) :
    r ∈ remaining f g := by
  have noHit : (g.any (fun q => subsumes q r)) = false := by
    cases found : g.any (fun q => subsumes q r)
    · rfl
    · obtain ⟨q,inBoard,subs⟩ := List.any_eq_true.mp found
      have omitted : ∃ l ∈ r,l ∉ q := by
        by_contra! all
        exact (Nat.not_le_of_lt (Nat.lt_of_le_of_lt (thin q inBoard) wide)) (distinct.length_le_of_subset all)
      obtain ⟨l,inRow,apart⟩ := omitted
      obtain ⟨a,source,others⟩ := separates l inRow
      have each := (CNF.eval_eq_true_iff ..).mp (consequence a source) q inBoard
      have off : q.eval a = false := (Clause.eval_eq_false_iff ..).mpr (fun k used =>
        others k (subsumes_exact.mp subs used) (fun same => apart (same ▸ used)))
      rw [off] at each
      contradiction
  exact List.mem_filter.mpr ⟨present,by simp [noHit]⟩

def target : Row := [(0,true),(1,true),(2,true)]
def focus : Row := [(4,true),(5,true)]

def raw : Rows :=
  [ [(0,true),(1,true),(3,true)]
  , [(0,false),(1,false),(3,true)]
  , [(0,false),(1,true),(3,false)]
  , [(0,true),(1,false),(3,false)]
  , target
  , [(4,true),(5,true),(3,true)] ]

def body : Rows := full raw (layouts raw) focus ++ binary raw

private theorem width : raw.all (fun r => decide (r.length ≤ 3)) = true := by decide +kernel

private theorem separates : ∀ l ∈ target, ∃ a : Nat → Bool, raw.eval a = true ∧
    ∀ k ∈ target,k ≠ l → a k.1 = !k.2 := by
  intro l used
  simp only [target,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl
  · exact ⟨(17 : Nat).testBit,by decide +kernel,by decide +kernel⟩
  · exact ⟨(18 : Nat).testBit,by decide +kernel,by decide +kernel⟩
  · exact ⟨(12 : Nat).testBit,by decide +kernel,by decide +kernel⟩

theorem body_has_ternary : target ∈ body := by decide +kernel

theorem body_rewrites :
    (summary (AffineCertificate.extract raw) body).2 = [[(0,true),(2,true)]] ∨
    (summary (AffineCertificate.extract raw) body).2 = [[(1,true),(2,true)]] := by decide +kernel

theorem body_closes : inspect (AffineCertificate.extract raw) body = some true := by decide +kernel

private theorem finish_none_of_wide {f g : Rows} {r : Row} (small : g.Satisfiable)
    (thin : ∀ q ∈ g,q.length ≤ 2) (wide : 2 < r.length) (remains : r ∈ remaining f g) :
    finish f g = none := by
  have yes := (TwoSAT.solve_eq_true_iff _).mpr ⟨thin,small⟩
  have included : r ∈ reduced f g := List.mem_append_right _ remains
  have no : ¬ ((reduced f g).all (fun q => decide (q.length ≤ 2))) = true := by
    intro all
    exact (Nat.not_le_of_lt wide) (of_decide_eq_true (List.all_eq_true.mp all r included))
  unfold finish
  rw [ite_eq_left yes]
  exact ite_eq_right no

attribute [local irreducible] setup updated finish in
theorem earlier_attempt_none : Quotient.attempt raw = none := by
  have model : raw.eval (12 : Nat).testBit = true := by decide +kernel
  have fit := learned_width raw
  have stays : target ∈ remaining raw (updated (setup raw)) :=
    persists_under_binary_consequences (by decide +kernel) (by decide +kernel)
      (by decide +kernel) fit (fun _ => learned_sound) separates
  have done : finish raw (updated (setup raw)) = none :=
    finish_none_of_wide ⟨_,learned_sound model⟩ fit (by decide +kernel) stays
  exact (ite_eq_left width).trans done

attribute [local irreducible] scan in
theorem raw_accepted : solve raw = some true := by
  have offered : focus ∈ heads (layouts raw) :=
    head_offered (a := (4,true)) (b := (5,true)) (l := (3,true)) (by decide +kernel)
  have got := accepts_head offered body_closes
  have done : attempt raw = some true := by
    rw [attempt_eq,width,got]
    rfl
  exact congrArg (fun r : Option Bool => r.orElse (fun _ => Compact.solve raw)) done

theorem earlier_refutation_retained : solve Quotient.Controls.raw = some false :=
  solve_retains Quotient.Controls.raw_rejected

#print axioms persists_under_binary_consequences
#print axioms body_has_ternary
#print axioms body_rewrites
#print axioms body_closes
#print axioms earlier_attempt_none
#print axioms raw_accepted
#print axioms earlier_refutation_retained

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Controls
