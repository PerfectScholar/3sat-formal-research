import ResidualCyclicWindowImplicationBarrier
import ResidualGuardedParityDelayedSyndromeCNFFrontierWidth

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow

open Cslib.Logic.PL
open CanonicalResidual.NAE.LowOccurrence (Formula)
open GuardedCoreProjection (interface mem_interface)

def wireRepresentative (groups : List (List Nat)) (v : Nat) : Nat :=
  ((groups.find? (fun group => group.contains v)).getD []).headD v

private theorem group_unique {groups : List (List Nat)} (distinct : groups.flatten.Nodup)
    {s t : List Nat} (hs : s ∈ groups) (ht : t ∈ groups) {v : Nat}
    (vs : v ∈ s) (vt : v ∈ t) : s = t := by
  induction groups with
  | nil => simp at hs
  | cons group rest ih =>
    have separated := List.nodup_append.mp (show (group ++ rest.flatten).Nodup from distinct)
    have away : ∀ x ∈ group, x ∉ rest.flatten :=
      fun x hx hy => separated.2.2 x hx x hy rfl
    rcases List.mem_cons.mp hs with eq | hs
    · subst s
      rcases List.mem_cons.mp ht with eq | ht
      · exact eq.symm
      · exact (away v vs (List.mem_flatten.mpr ⟨t,ht,vt⟩)).elim
    · rcases List.mem_cons.mp ht with eq | ht
      · subst t
        exact (away v vt (List.mem_flatten.mpr ⟨s,hs,vs⟩)).elim
      · exact ih separated.2.1 hs ht

theorem wireRepresentative_of_mem {groups : List (List Nat)} (distinct : groups.flatten.Nodup)
    {group : List Nat} (hg : group ∈ groups) {v : Nat} (hv : v ∈ group) :
    wireRepresentative groups v = group.headD v := by
  unfold wireRepresentative
  cases found : groups.find? (fun group => group.contains v) with
  | none =>
    exact (List.find?_eq_none.mp found group hg (List.contains_iff_mem.mpr hv)).elim
  | some hit =>
    have hitMem := List.mem_of_find?_eq_some found
    have hitTest : (fun group : List Nat => group.contains v) hit := List.find?_some (p := fun group : List Nat => group.contains v) found
    have inHit := List.contains_iff_mem.mp hitTest
    rw [group_unique distinct hitMem hg inHit hv]
    rfl

private theorem outside_wires {groups : List (List Nat)} {v : Nat} (h : v ∉ groups.flatten) :
    wireRepresentative groups v = v := by
  have absent : groups.find? (fun group => group.contains v) = none :=
    List.find?_eq_none.mpr (fun group hg hit =>
      h (List.mem_flatten.mpr ⟨group,hg,List.contains_iff_mem.mp hit⟩))
  rw [wireRepresentative,absent]
  rfl

theorem wireRepresentative_same {groups : List (List Nat)} (distinct : groups.flatten.Nodup)
    {group : List Nat} (hg : group ∈ groups) {u v : Nat} (hu : u ∈ group) (hv : v ∈ group) :
    wireRepresentative groups u = wireRepresentative groups v := by
  rw [wireRepresentative_of_mem distinct hg hu,wireRepresentative_of_mem distinct hg hv]
  cases group <;> simp_all

def wireQuotient (q : CopyQuery) : Formula := q.1.relabel (wireRepresentative q.2.2)

theorem wireQuotient_exact {q : CopyQuery} (distinct : q.2.2.flatten.Nodup) :
    (wireQuotient q).Satisfiable ↔ (wiredFormula q).Satisfiable := by
  constructor
  · rintro ⟨a,ha⟩
    rw [wireQuotient,CNF.eval_relabel] at ha
    refine ⟨a ∘ wireRepresentative q.2.2,?_⟩
    rw [wiredFormula,CNF.eval_append,Bool.and_eq_true]
    refine ⟨ha,?_⟩
    apply (CNF.eval_flatMap_eq_true_iff _ _ _).2
    intro group hg
    exact (CNF.eval_implicationCycle _ _).2 (fun u hu v hv =>
      congrArg a (wireRepresentative_same distinct hg hu hv))
  · rintro ⟨a,ha⟩
    rw [wiredFormula,CNF.eval_append,Bool.and_eq_true] at ha
    have consistent := (CNF.eval_flatMap_eq_true_iff a q.2.2 CNF.implicationCycle).1 ha.2
    have same : a ∘ wireRepresentative q.2.2 = a := by
      funext v
      change a (wireRepresentative q.2.2 v) = a v
      by_cases hv : v ∈ q.2.2.flatten
      · obtain ⟨group,hg,inGroup⟩ := List.mem_flatten.mp hv
        rw [wireRepresentative_of_mem distinct hg inGroup]
        have headMem : group.headD v ∈ group := by
          cases group with
          | nil => simp at inGroup
          | cons _ _ => exact List.mem_cons_self
        exact (CNF.eval_implicationCycle a group).1 (consistent group hg) _ headMem v inGroup
      · rw [outside_wires hv]
    refine ⟨a,?_⟩
    rw [wireQuotient,CNF.eval_relabel,same]
    exact ha.1

theorem wireQuotient_ternary {q : CopyQuery} (wide : ∀ r ∈ q.1, r.length ≤ 3) :
    ∀ r ∈ wireQuotient q, r.length ≤ 3 := by
  intro r hr
  obtain ⟨row,inCore,rfl⟩ := List.mem_map.mp hr
  simpa [Clause.relabel] using wide row inCore

/-- A retained name is the representative of a live class on both sides of the cut. -/
theorem wireQuotient_interface {groups : List (List Nat)} (left right : Formula) (u : Nat) :
    u ∈ interface (left.relabel (wireRepresentative groups))
      (right.relabel (wireRepresentative groups)) ↔
    (∃ x ∈ left.vars, wireRepresentative groups x = u) ∧
      (∃ y ∈ right.vars, wireRepresentative groups y = u) := by
  rw [mem_interface,CNF.vars_relabel,CNF.vars_relabel]
  simp only [List.mem_map]

end CanonicalResidual.SettledCutBarriers.CyclicWindow

#print axioms CanonicalResidual.SettledCutBarriers.CyclicWindow.wireRepresentative_same
#print axioms CanonicalResidual.SettledCutBarriers.CyclicWindow.wireQuotient_exact
#print axioms CanonicalResidual.SettledCutBarriers.CyclicWindow.wireQuotient_ternary
#print axioms CanonicalResidual.SettledCutBarriers.CyclicWindow.wireQuotient_interface
