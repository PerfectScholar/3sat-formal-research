import ResidualAnchoredChainGeometry

namespace CanonicalResidual.LinearTwoPinMinimum.AnchoredChain

open Cslib.Logic.PL DistinctSupports
open TrailRestriction (restrict_append list_distribute)
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain.ImplicationCover (base)
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain.TwoClauseConsequences (wideRows)

set_option maxHeartbeats 1000000

private theorem cycle_restrict {x : Nat} (hx : 3 ≤ x) : (cycle x).restrictList fullPins = track x := by
  have away (i : Nat) : x+i ≠ 0 ∧ x+i ≠ 1 ∧ x+i ≠ 2 := by omega
  obtain ⟨a0,a1,a2⟩ := away 0
  obtain ⟨_,_,b2⟩ := away 1
  simp only [Nat.add_zero] at a0 a1 a2
  simp [fullPins,CNF.restrictList_cons,CNF.restrictList_nil,CNF.restrict,cycle,
    SevenBinary.Anchors.PairProbe.Controls.track,Prod.mk.injEq,eq_comm,
    a0,a1,a2,b2]

private theorem restrict_groups (xs : List Nat) :
    CNF.restrictList (xs.flatMap (fun i => cycle (root i))) fullPins =
      xs.flatMap (fun i => track (root i)) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.flatMap_cons,list_distribute,ih]
    rw [cycle_restrict (by unfold root; omega)]

private theorem wide_unused {n v : Nat} (small : v < 3) : v ∉ (wide n).vars := by
  intro occurs
  obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp occurs
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
  have impossible := payload_large (List.mem_range.mp hi) (support_mem.mpr ⟨(v,b),hb,rfl⟩)
  omega

theorem pinned_unit (n : Nat) : [(2,true)] ∈ (input n).restrictList pairPins := by
  have stays : [(2,true)] ∈ CNF.restrictList ([anchor] : CNF Nat) pairPins := by decide +kernel
  unfold input
  simp only [list_distribute]
  exact List.mem_append_left _ (List.mem_append_left _ stays)

theorem full_restrict (n : Nat) : (input n).restrictList fullPins = residual n := by
  have gone : CNF.restrictList ([anchor] : CNF Nat) fullPins = [] := by decide +kernel
  have middle : (infra n).restrictList fullPins = binary n := restrict_groups _
  have stable : (wide n).restrictList fullPins = wide n := by
    simp only [fullPins,CNF.restrictList_cons,CNF.restrictList_nil]
    rw [CNF.restrict_eq_self_of_notMem_vars (wide_unused (by decide : 0 < 3)),
      CNF.restrict_eq_self_of_notMem_vars (wide_unused (by decide : 1 < 3)),
      CNF.restrict_eq_self_of_notMem_vars (wide_unused (by decide : 2 < 3))]
  unfold input residual
  rw [list_distribute,list_distribute,gone,List.nil_append,middle,stable]

theorem pinned_unsat (n : Nat) : ¬ (input n |>.restrictList pairPins).Satisfiable := by
  rintro ⟨a,model⟩
  have fixed : a 2 = true := by
    simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval] using
      (CNF.eval_eq_true_iff ..).mp model [(2,true)] (pinned_unit n)
  have unchanged : Function.update a 2 true = a := by rw [← fixed,Function.update_eq_self]
  apply residual_unsat n
  refine ⟨a,?_⟩
  rw [← full_restrict n]
  change ((input n).restrictList pairPins |>.restrict 2 true).eval a = true
  rwa [CNF.eval_restrict,unchanged]

theorem input_sat (n : Nat) : (input n).Satisfiable := by
  let a (v : Nat) := decide (v < 2)
  refine ⟨a,?_⟩
  unfold input
  simp only [CNF.eval_append,CNF.eval_cons,CNF.eval_nil,Bool.and_true,Bool.and_eq_true]
  refine ⟨⟨by decide +kernel,?_⟩,?_⟩
  · apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨i,_,used⟩ := List.mem_flatMap.mp hr
    have cyclePays : (cycle (root i)).eval a = true := by
      simp [cycle,a,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval]
    exact (CNF.eval_eq_true_iff ..).mp cyclePays r used
  · apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    have padOff (j : Nat) : a (root j) = false := by
      exact decide_eq_false (show ¬ root j < 2 by unfold root; omega)
    have covers : (padding n i).eval a = true := by
      unfold padding
      split
      · simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,padOff]
      · split <;> simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,padOff]
    have more : (payload n i).eval a = ((projected n i).eval a || (padding n i).eval a) := by
      simp only [payload,Clause.eval,List.any_append]
    simp [more,covers]

theorem input_length (n : Nat) : (input n).length = 5*n+19 := by
  simp [input,infra,wide_length,List.length_flatMap,List.map_const',List.sum_replicate,cycle]
  omega

theorem binary_width {n : Nat} {r : Row} (used : r ∈ binary n) : r.length = 2 := by
  obtain ⟨_,_,h⟩ := List.mem_flatMap.mp used
  simp only [SevenBinary.Anchors.PairProbe.Controls.track,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> rfl

theorem residual_parts (n : Nat) : base (residual n) = binary n ∧ wideRows (residual n) = wide n := by
  have large (r : Row) (used : r ∈ wide n) : r.length = 3 := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp used
    exact payload_length n i
  have narrow (r : Row) (used : r ∈ binary n) := binary_width used
  have keeps : (binary n).filter (fun r => decide (r.length ≤ 2)) = binary n :=
    List.filter_eq_self.mpr (fun r hr => by simp [narrow r hr])
  have drops : (wide n).filter (fun r => decide (r.length ≤ 2)) = [] :=
    List.filter_eq_nil_iff.mpr (fun r hr => by simp [large r hr])
  have only : (wide n).filter (fun r => decide (2 < r.length)) = wide n :=
    List.filter_eq_self.mpr (fun r hr => by simp [large r hr])
  have none : (binary n).filter (fun r => decide (2 < r.length)) = [] :=
    List.filter_eq_nil_iff.mpr (fun r hr => by simp [narrow r hr])
  constructor
  · change ((binary n ++ wide n).filter (fun r => decide (r.length ≤ 2))) = _
    rw [List.filter_append,keeps,drops,List.append_nil]
  · change ((binary n ++ wide n).filter (fun r => decide (2 < r.length))) = _
    rw [List.filter_append,none,only,List.nil_append]

theorem no_fixed_wide_cap (cap : Nat) :
    ∃ f : CNF Nat, HornPair.LinearThree f ∧ f.Satisfiable ∧ [(2,true)] ∈ f.restrictList pairPins ∧
      ¬ (f.restrictList pairPins).Satisfiable ∧
      ∀ s : CNF Nat, s ⊆ wideRows (f.restrictList fullPins) → s.length ≤ cap →
        (base (f.restrictList fullPins) ++ s).Satisfiable := by
  have parts := residual_parts cap
  refine ⟨input cap,input_linear cap,input_sat cap,pinned_unit cap,pinned_unsat cap,fun s sub size => ?_⟩
  rw [full_restrict,parts.2] at sub
  rw [full_restrict,parts.1]
  exact short_subsets_open sub (by omega)

end CanonicalResidual.LinearTwoPinMinimum.AnchoredChain
