import ResidualProjectionWidthNative

namespace CanonicalResidual.ProjectionWidth

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BoundedPivot (Input)

private def gate : CNF Nat :=
  [[(0, true), (1, true), (2, true)], [(0, false), (3, true), (4, true)]]

private def names : List Nat := [1, 2, 3, 4]

private def shift (v : Nat) : Nat := v + 5

private def core (f : CNF Nat) : CNF Nat := (toThreeSAT f).relabel shift

def widthQuery (f : CNF Nat) : Input := (gate ++ core f, 0)

private theorem gate_exact (a : Nat → Bool) :
    (∃ b : Bool, gate.eval (Function.update a 0 b) = true) ↔ ∃ i ∈ names, a i = true := by
  simp [gate, names, CNF.eval_cons, Clause.eval_cons, Literal.eval]
  tauto

private theorem query_exact (f : CNF Nat) (a : Nat → Bool) :
    projects (widthQuery f) a = true ↔ (toThreeSAT f).eval (a ∘ shift) = true ∧ ∃ i ∈ names, a i = true := by
  have same (b : Bool) : Function.update a 0 b ∘ shift = a ∘ shift := by
    funext v
    have away : shift v ≠ 0 := by simp [shift]
    exact Function.update_of_ne away b a
  simp only [projects_iff, widthQuery, CNF.eval_append, Bool.and_eq_true, core, CNF.eval_relabel, same]
  constructor
  · rintro ⟨b, localModel, sourceModel⟩
    exact ⟨sourceModel, (gate_exact a).mp ⟨b, localModel⟩⟩
  · rintro ⟨sourceModel, wanted⟩
    obtain ⟨b, localModel⟩ := (gate_exact a).mpr wanted
    exact ⟨b, localModel, sourceModel⟩

theorem widthQuery_width (f : CNF Nat) : ∀ r ∈ (widthQuery f).1, r.length ≤ 3 := by
  intro r used
  rcases List.mem_append.mp used with inGate | inCore
  · simp only [gate, List.mem_cons, List.not_mem_nil, or_false] at inGate
    rcases inGate with rfl | rfl <;> decide
  · obtain ⟨q, member, rfl⟩ := List.mem_map.mp inCore
    obtain ⟨c, fromSplit, rfl⟩ := List.mem_map.mp member
    simpa [Clause.relabel] using CNF.length_le_three_of_mem_to3CNF fromSplit

theorem widthQuery_local (f : CNF Nat) : BoundedPivot.localRows (widthQuery f) = gate := by
  change (gate ++ core f).filter (PairProjection.touches (0, 0)) = gate
  have no : (core f).filter (PairProjection.touches (0, 0)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r used
    obtain ⟨inCore, touched⟩ := List.mem_filter.mp used
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp inCore
    obtain ⟨l, inside, bad⟩ := List.any_eq_true.mp touched
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp inside
    simp [shift] at bad
  rw [List.filter_append, no, List.append_nil]
  decide +kernel

theorem widthQuery_iff_unsat (f : CNF Nat) : WidthThree (widthQuery f) ↔ ¬ f.Satisfiable := by
  have sourceSAT : (toThreeSAT f).Satisfiable ↔ f.Satisfiable := by
    have well : ∀ r ∈ toThreeSAT f, r.length ≤ 3 := by
      intro r hr
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
      simpa [Clause.relabel] using CNF.length_le_three_of_mem_to3CNF hq
    exact (and_iff_right well).symm.trans (mem_ThreeSAT_toThreeSAT_iff f)
  constructor
  · rintro represented sat
    obtain ⟨s, good⟩ := sourceSAT.mpr sat
    let hole (i : Nat) := if i < 5 then false else s (i - 5)
    have bad : projects (widthQuery f) hole ≠ true := by
      intro yes
      obtain ⟨i, hi, test⟩ := ((query_exact f hole).mp yes).2
      have small : i < 5 := by simp [names] at hi; omega
      simp [hole, small] at test
    apply bad
    apply (representable_iff ..).mp represented
    intro xs small _
    have notAll : ¬ names ⊆ xs := by
      intro union
      have cap := (show names.Nodup by decide).length_le_of_subset union
      change 4 ≤ xs.length at cap
      omega
    obtain ⟨i, hi, hxs⟩ : ∃ i ∈ names, i ∉ xs := by
      by_contra! absent
      exact notAll absent
    have smallName : i < 5 := by simp [names] at hi; omega
    let filled := Function.update hole i true
    have retain : filled ∘ shift = s := by
      funext v
      have away : shift v ≠ i := by unfold shift; omega
      change Function.update hole i true (shift v) = s v
      rw [Function.update_of_ne away]
      simp [hole, shift]
    refine ⟨filled, (query_exact f filled).mpr ⟨by rwa [retain], i, hi, by simp [filled]⟩, ?_⟩
    intro j hj
    exact Function.update_of_ne (by rintro rfl; exact hxs hj) _ _
  · intro unsat
    refine ⟨[[]], by simp, by simp [CNF.vars], fun a => ?_⟩
    simp only [CNF.eval_cons, Clause.eval_nil, Bool.false_and, Bool.false_eq_true, false_iff]
    intro model
    exact unsat (sourceSAT.mp ⟨_, ((query_exact f a).mp model).1⟩)

theorem widthQuery_poly : ComputableInPolyTime widthQuery encCNF encInput := by
  have shiftPoly : ComputableInPolyTime shift encNat encNat := by
    unfold shift
    fun_prop
  have base := (CNF.computableInPolyTime_relabel shiftPoly).comp computableInPolyTime_toThreeSAT
  exact ((listAppend' (const gate) base).prod (const 0)).of_enc_eq (fun _ => rfl)

def WidthThreeLanguage : Set Input := {p | WidthThree p}

theorem widthThree_coNP_hard : coNPHard encInput WidthThreeLanguage := by
  have reduction : PolyTimeReducible encCNF encInput UNSAT WidthThreeLanguage :=
    ⟨widthQuery, widthQuery_poly, fun f => mem_UNSAT.trans (widthQuery_iff_unsat f).symm⟩
  exact CookLevin.UNSAT_coNPComplete.2.trans reduction

end CanonicalResidual.ProjectionWidth

#print axioms CanonicalResidual.ProjectionWidth.widthQuery_local
#print axioms CanonicalResidual.ProjectionWidth.widthQuery_iff_unsat
#print axioms CanonicalResidual.ProjectionWidth.widthThree_coNP_hard
