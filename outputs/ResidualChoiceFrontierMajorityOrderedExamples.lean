import ResidualChoiceFrontierMajorityOrderedNative
import ResidualChoiceFrontierMajorityTiesExamples

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.Ordered

open Cslib.Logic.PL
open Ties (cyclicLink)

def equalLink : Table := ([0,1],[[none,none],[some false,some false],[some true,some true]])
def conflictingLinks : Network := [equalLink,cyclicLink]

private theorem equalLink_eval (a : Assignment) : eval equalLink a = true ↔ a 0 = a 1 := by
  cases h₀ : a 0 with
  | none => cases h₁ : a 1 with
    | none => simp [equalLink,eval,h₀,h₁]
    | some b => cases b <;> simp [equalLink,eval,h₀,h₁]
  | some a₀ => cases a₀ <;> cases h₁ : a 1 with
    | none => simp [equalLink,eval,h₀,h₁]
    | some b => cases b <;> simp [equalLink,eval,h₀,h₁]

private theorem symmetric_equal {k : Assignment} (h : TableClosedBy (Ties.rule k) equalLink) :
    k 0 = k 1 := by
  have valid := (table_preserved_iff (t := equalLink) (u := 0) (v := 1) rfl (by decide) _).mp h
  let p : Triple Ties.Point := ((none,none),(some false,some false),(some true,some true))
  have used : AllIn (Ties.active equalLink) p := by
    unfold AllIn
    decide +kernel
  have hit := valid p used
  have pair : (k 0,k 1) ∈ Ties.active equalLink := hit
  exact (equalLink_eval (fun v => if v = 0 then k 0 else k 1)).mp
    ((Ties.original_eval (t := equalLink) (u := 0) (v := 1) rfl _).mpr pair)

theorem conflicting_no_symmetric : Ties.recognizes conflictingLinks = false := by
  have rank : ∀ t ∈ conflictingLinks,t.1.length ≤ 2 := by
    simp [conflictingLinks,equalLink,cyclicLink]
  apply Bool.eq_false_iff.mpr
  intro answer
  obtain ⟨k,all⟩ := (Ties.recognizes_exact rank).mp answer
  have agree := symmetric_equal (all equalLink (by simp [conflictingLinks]))
  have cyclic := all cyclicLink (by simp [conflictingLinks])
  rw [Ties.table_closed_iff (t := cyclicLink) (u := 0) (v := 1) rfl (by decide),← agree] at cyclic
  apply Ties.cyclicLink_no_uniform_tie (k 0)
  exact (Ties.table_closed_iff (t := cyclicLink) (u := 0) (v := 1) rfl (by decide) _).mpr cyclic

private theorem first_closes_links (t : Table) (ht : t ∈ conflictingLinks) : TableClosedBy Ties.firstRule t := by
  have closed_of {s : Table} (form : s.1 = [0,1])
      (proof : Ties.checked Ties.firstPair (Ties.active s) = true) : TableClosedBy Ties.firstRule s := by
    apply (table_preserved_iff form (by decide) _).mpr
    intro p h
    exact (Ties.checked_iff ..).mp proof p.1 h.1 p.2.1 h.2.1 p.2.2 h.2.2
  simp only [conflictingLinks,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl
  · exact closed_of rfl (by decide +kernel)
  · exact closed_of rfl (by decide +kernel)

theorem conflicting_decided : decideOrdered conflictingLinks = some false := by
  have rank : ∀ t ∈ conflictingLinks,t.1.length ≤ 2 := by
    simp [conflictingLinks,equalLink,cyclicLink]
  obtain ⟨b,answer⟩ := (decideOrdered_total (ts := conflictingLinks)).mpr
    ⟨rank,Ties.firstRule,first_closes_links⟩
  have unsat : ¬ Sat conflictingLinks := by
    rintro ⟨a,ha⟩
    have same := (equalLink_eval a).mp (ha _ (by simp [conflictingLinks]))
    have bad := ha cyclicLink (by simp [conflictingLinks])
    change [[none,some false],[some false,some true],[some true,none]].contains [a 0,a 1] = true at bad
    rw [same] at bad
    rcases h : a 1 with _ | (_ | _) <;> simp [h] at bad
  have bit : b = false := Bool.eq_false_iff.mpr (mt (decideOrdered_exact answer).mp unsat)
  rwa [bit] at answer

theorem compiled_recognition_iff_two (f : CNF Nat) :
    recognizes (ClauseSelector.compile f) = true ↔ ∀ c ∈ f,c.length ≤ 2 := by
  rw [recognizes_exact (ClauseSelector.compile_rank f)]
  constructor
  · intro h c used
    by_contra long
    exact Ties.compiled_large_no_majority used (by omega) h
  · intro h
    obtain ⟨k,witness⟩ := Ties.compiled_short_symmetric_ties h
    exact ⟨Ties.rule k,witness⟩

theorem compiled_large_declines {f : CNF Nat} {c : Clause Nat} (source : c ∈ f)
    (width : 3 ≤ c.length) : decideOrdered (ClauseSelector.compile f) = none := by
  cases answer : decideOrdered (ClauseSelector.compile f) with
  | none => rfl
  | some b => exact (Ties.compiled_large_no_majority source width
      (decideOrdered_total.mp ⟨b,answer⟩).2).elim

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.Ordered
