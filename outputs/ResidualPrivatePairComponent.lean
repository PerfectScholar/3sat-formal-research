import Mathlib.Combinatorics.Hall.Finite
import CslibFrontier.Logics.Propositional.CNF.Restrict

/-! Existential projection through a component of opposite-occurrence variables. -/
namespace CanonicalResidual.PrivatePairComponent

open Finset

variable {V E : Type} [Fintype V] [Fintype E]

def Connected (pos neg : E → V) : Prop :=
  ∀ s : Finset V, s.Nonempty → s ≠ univ →
    ∃ e : E, (pos e ∈ s ∧ neg e ∉ s) ∨ (neg e ∈ s ∧ pos e ∉ s)

def Covered (pos neg : E → V) (boundary : V → Bool) : Prop :=
  ∃ a : E → Bool, ∀ v : V, boundary v = true ∨
    ∃ e : E, (if a e then pos e else neg e) = v

private def incident [DecidableEq V] (pos neg : E → V) (s : Finset V) : Finset E :=
  univ.filter fun e => pos e ∈ s ∨ neg e ∈ s

private theorem proper_card [DecidableEq V] [DecidableEq E] {pos neg : E → V}
    (connected : Connected pos neg) (s : Finset V) (proper : s ≠ univ) :
    s.card ≤ (incident pos neg s).card := by
  induction s using Finset.strongInductionOn
  case _ s ih =>
    by_cases empty : s = ∅
    · simp [empty]
    have crossing : ∃ e : E, ∃ v ∈ s, e ∈ incident pos neg s ∧ e ∉ incident pos neg (s.erase v) := by
      obtain ⟨e,he⟩ := connected s (Finset.nonempty_iff_ne_empty.mpr empty) proper
      rcases he with ⟨inside,outside⟩ | ⟨inside,outside⟩
      · refine ⟨e,pos e,inside,by simp [incident,inside],?_⟩
        exact fun h => ((Finset.mem_filter.mp h).2).elim (by simp) (fun h => outside (Finset.mem_of_mem_erase h))
      · refine ⟨e,neg e,inside,by simp [incident,inside],?_⟩
        exact fun h => ((Finset.mem_filter.mp h).2).elim (fun h => outside (Finset.mem_of_mem_erase h)) (by simp)
    obtain ⟨e,v,used,old,new⟩ := crossing
    have smaller := Finset.erase_ssubset used
    have eraseProper : s.erase v ≠ univ := fun eq => proper (le_antisymm (Finset.subset_univ _) (by
      rw [← eq]
      exact smaller.le))
    have less := ih (s.erase v) smaller eraseProper
    have sub : insert e (incident pos neg (s.erase v)) ⊆ incident pos neg s := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact old
      · obtain hit := (Finset.mem_filter.mp hw).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit.imp Finset.mem_of_mem_erase Finset.mem_of_mem_erase⟩
    have count := Finset.card_le_card sub
    rw [Finset.card_insert_of_notMem new] at count
    rw [Finset.card_erase_of_mem used] at less
    have positive := Finset.card_pos.mpr ⟨v,used⟩
    omega

theorem rooted_edge_budget {pos neg : E → V} (connected : Connected pos neg) (root : V) :
    Fintype.card V ≤ Fintype.card E + 1 := by
  classical
  let s := (univ : Finset V).erase root
  have proper : s ≠ univ := fun eq => by
    have yes : root ∈ s := eq ▸ Finset.mem_univ root
    simp [s] at yes
  have budget := (proper_card connected s proper).trans (Finset.card_le_univ _)
  have count : s.card = Fintype.card V-1 := by simp [s]
  omega

theorem covered_iff {pos neg : E → V} (connected : Connected pos neg) (boundary : V → Bool) :
    Covered pos neg boundary ↔ (∃ v, boundary v = true) ∨ Fintype.card V ≤ Fintype.card E := by
  classical
  constructor
  · rintro ⟨a,cover⟩
    by_cases someBoundary : ∃ v, boundary v = true
    · exact Or.inl someBoundary
    · have assigned : ∀ v : V, ∃ e, (if a e then pos e else neg e) = v :=
        fun v => (cover v).resolve_left (fun yes => someBoundary ⟨v,yes⟩)
      choose pick directed using assigned
      exact Or.inr (Fintype.card_le_of_injective pick (fun v w eq => by
        have here := directed v
        rw [eq] at here
        exact here.symm.trans (directed w)))
  · intro ready
    let U := {v : V // boundary v = false}
    let val : U ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
    let options (v : U) : Finset E := univ.filter fun e => pos e = v.val ∨ neg e = v.val
    have hall (s : Finset U) : s.card ≤ (s.biUnion options).card := by
      have same : s.biUnion options = incident pos neg (s.map val) := by
        ext e
        constructor
        · intro used
          obtain ⟨v,hv,option⟩ := Finset.mem_biUnion.mp used
          have matchEnd : pos e = v.val ∨ neg e = v.val := (Finset.mem_filter.mp option).2
          have inside : v.val ∈ s.map val := Finset.mem_map.mpr ⟨v,hv,rfl⟩
          apply Finset.mem_filter.mpr
          rcases matchEnd with eq | eq
          · exact ⟨Finset.mem_univ _,Or.inl (eq.symm ▸ inside)⟩
          · exact ⟨Finset.mem_univ _,Or.inr (eq.symm ▸ inside)⟩
        · intro used
          rcases (Finset.mem_filter.mp used).2 with left | right
          · obtain ⟨v,hv,eq⟩ := Finset.mem_map.mp left
            exact Finset.mem_biUnion.mpr ⟨v,hv,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl eq.symm⟩⟩
          · obtain ⟨v,hv,eq⟩ := Finset.mem_map.mp right
            exact Finset.mem_biUnion.mpr ⟨v,hv,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr eq.symm⟩⟩
      rw [same,← Finset.card_map val]
      by_cases full : s.map val = univ
      · have none : ¬ ∃ v, boundary v = true := by
          rintro ⟨v,hv⟩
          have present : v ∈ s.map val := by rw [full]; exact Finset.mem_univ _
          obtain ⟨w,_,eq⟩ := Finset.mem_map.mp present
          have off : boundary v = false := eq ▸ w.property
          exact Bool.false_ne_true (off.symm.trans hv)
        simpa [full,incident] using ready.resolve_left none
      · exact proper_card connected (s.map val) full
    obtain ⟨pick,distinct,lands⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' options).mp hall
    let a (e : E) := decide (∃ v : U, pick v = e ∧ pos e = v.val)
    refine ⟨a,fun v => ?_⟩
    cases state : boundary v
    · let w : U := ⟨v,state⟩
      refine Or.inr ⟨pick w,?_⟩
      have choice := (Finset.mem_filter.mp (lands w)).2
      by_cases positive : pos (pick w) = v
      · have yes : a (pick w) = true := decide_eq_true ⟨w,rfl,positive⟩
        simpa only [yes,ite_true] using positive
      · have no : a (pick w) = false := by
          apply Bool.eq_false_iff.mpr
          intro yes
          obtain ⟨w',same,endAt⟩ := of_decide_eq_true yes
          have eq := distinct same
          subst w'
          exact positive endAt
        simpa only [no,Bool.false_eq_true,ite_false] using choice.resolve_left positive
    · exact Or.inl rfl

theorem tree_projection {pos neg : E → V} (connected : Connected pos neg)
    (size : Fintype.card E + 1 = Fintype.card V) (boundary : V → Bool) :
    Covered pos neg boundary ↔ ∃ v, boundary v = true := by
  rw [covered_iff connected]
  have strict : ¬ Fintype.card V ≤ Fintype.card E := by omega
  simp [strict]

theorem surplus_projection {pos neg : E → V} (connected : Connected pos neg)
    (surplus : Fintype.card V ≤ Fintype.card E) (boundary : V → Bool) : Covered pos neg boundary :=
  (covered_iff connected boundary).mpr (Or.inr surplus)

open Cslib.Logic.PL

def ClauseFormat {O : Type} (pos neg : E → V) (rows : V → Clause (O ⊕ E))
    (boundary : V → Clause O) : Prop :=
  (∀ v o b, (Sum.inl o,b) ∈ rows v ↔ (o,b) ∈ boundary v) ∧
  (∀ v e b, (Sum.inr e,b) ∈ rows v ↔ (if b then pos e else neg e) = v)

theorem clauses_projection {O : Type} {pos neg : E → V} (connected : Connected pos neg)
    {rows : V → Clause (O ⊕ E)} {boundary : V → Clause O} (format : ClauseFormat pos neg rows boundary)
    (a : O → Bool) :
    (∃ bits : E → Bool, ∀ v, (rows v).eval (Sum.elim a bits) = true) ↔
      (∃ v, (boundary v).eval a = true) ∨ Fintype.card V ≤ Fintype.card E := by
  rw [← covered_iff connected (fun v => (boundary v).eval a)]
  constructor
  · rintro ⟨bits,passes⟩
    refine ⟨bits,fun v => ?_⟩
    obtain ⟨⟨name,b⟩,used,value⟩ := (Clause.eval_eq_true_iff ..).mp (passes v)
    cases name with
    | inl o => exact Or.inl ((Clause.eval_eq_true_iff ..).mpr ⟨(o,b),(format.1 v o b).mp used,value⟩)
    | inr e =>
      change bits e = b at value
      exact Or.inr ⟨e,by rw [value]; exact (format.2 v e b).mp used⟩
  · rintro ⟨bits,passes⟩
    refine ⟨bits,fun v => (Clause.eval_eq_true_iff ..).mpr ?_⟩
    rcases passes v with outside | ⟨e,direction⟩
    · obtain ⟨⟨o,b⟩,used,value⟩ := (Clause.eval_eq_true_iff ..).mp outside
      exact ⟨(Sum.inl o,b),(format.1 v o b).mpr used,value⟩
    · exact ⟨(Sum.inr e,bits e),(format.2 v e (bits e)).mpr direction,rfl⟩

end CanonicalResidual.PrivatePairComponent
