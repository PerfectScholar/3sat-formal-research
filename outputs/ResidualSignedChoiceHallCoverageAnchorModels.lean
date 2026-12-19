import ResidualSignedChoiceHallCoverageAnchorTransfer

/-! The anchor quotient preserves every model and every Boolean relation on its live names. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors

open Cslib.Logic.PL

theorem matches_eval {f : CNF Nat} {r s : Clause Nat} (m : Matches f r s) (a : Nat → Bool) :
    r.eval (a ∘ parent f) = s.eval a := by
  rw [Bool.eq_iff_iff,Clause.eval_eq_true_iff,Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨⟨v,b⟩,used,yes⟩
    exact ⟨(parent f v,b),quotient_literal_survives m used,yes⟩
  · rintro ⟨⟨v,b⟩,used,yes⟩
    obtain ⟨w,hit,who⟩ := (matches_literal m v b).mp used
    refine ⟨(w,b),hit,?_⟩
    change a (parent f w) = b
    exact (congrArg a who).trans yes

theorem quotient_pullback_eval {f : CNF Nat} (three : ∀ c ∈ f,c.length = 3) (a : Nat → Bool) :
    (rawQuotient f).eval (a ∘ parent f) = f.eval a := by
  rw [Bool.eq_iff_iff,CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  constructor
  · intro accepted r present
    by_cases taut : SignedPropagationSubstitution.tautology r = true
    · exact SignedPropagationSubstitution.tautology_true r a taut
    · have clean : r ∈ sourceCore f := List.mem_filter.mpr ⟨present,by simp [Bool.eq_false_iff.mpr taut]⟩
      obtain ⟨s,found,m⟩ := quotient_of_source_row three clean
      exact (matches_eval m a).symm.trans (accepted s found)
  · intro accepted r present
    obtain ⟨s,found,m⟩ := source_of_quotient_row three present
    exact (matches_eval m a).trans (accepted s (List.mem_filter.mp found).1)

def extendSource (f : CNF Nat) (a : Nat → Bool) (v : Nat) : Bool :=
  a (((rawQuotient f).vars.find? (fun u => parent f u == v)).getD v)

theorem extends_live_quotient {f : CNF Nat} (three : ∀ c ∈ f,c.length = 3) (a : Nat → Bool)
    {v : Nat} (live : v ∈ (rawQuotient f).vars) : extendSource f a (parent f v) = a v := by
  let p (u : Nat) := parent f u == parent f v
  cases found : (rawQuotient f).vars.find? p with
  | none =>
    have missed := List.find?_eq_none.mp found v live
    exact (missed (by simp [p])).elim
  | some u =>
    have uLive := List.mem_of_find?_eq_some found
    have byFind : p u = true := List.find?_some found
    have equal : parent f u = parent f v := beq_iff_eq.mp byFind
    have same := quotient_parent_injective three uLive live equal
    change a (((rawQuotient f).vars.find? p).getD (parent f v)) = a v
    rw [found]
    exact congrArg a same

theorem quotient_extend_eval {f : CNF Nat} (three : ∀ c ∈ f,c.length = 3) (a : Nat → Bool) :
    f.eval (extendSource f a) = (rawQuotient f).eval a := by
  rw [← quotient_pullback_eval three]
  exact CNF.eval_congr (fun _ live => extends_live_quotient three a live)

theorem quotient_preserves_relation {f : CNF Nat} (three : ∀ c ∈ f,c.length = 3)
    (vars : List Nat) (visible : ∀ v ∈ vars,v ∈ (rawQuotient f).vars) (R : List Bool → Prop) :
    (∀ a, (rawQuotient f).eval a = true → R (vars.map a)) ↔
      ∀ b, f.eval b = true → R (vars.map (b ∘ parent f)) := by
  constructor
  · intro force b model
    exact force _ ((quotient_pullback_eval three b).trans model)
  · intro force a model
    have agreed : vars.map (extendSource f a ∘ parent f) = vars.map a :=
      List.map_congr_left (fun v seen => extends_live_quotient three a (visible _ seen))
    rw [← agreed]
    exact force _ ((quotient_extend_eval three a).trans model)

theorem quotient_preserves_parity {f : CNF Nat} (three : ∀ c ∈ f,c.length = 3)
    {v w : Nat} (vLive : v ∈ (rawQuotient f).vars) (wLive : w ∈ (rawQuotient f).vars) (b : Bool) :
    (∀ a, (rawQuotient f).eval a = true → (a v ^^ a w) = b) ↔
      ∀ a, f.eval a = true → (a (parent f v) ^^ a (parent f w)) = b := by
  have visible : ∀ u ∈ [v,w],u ∈ (rawQuotient f).vars := by
    intro u found
    simp only [List.mem_cons,List.not_mem_nil,or_false] at found
    rcases found with rfl | rfl
    · exact vLive
    · exact wLive
  simpa using quotient_preserves_relation three [v,w] visible
    (fun bits => (bits.headD false ^^ bits.getD 1 false) = b)

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors
