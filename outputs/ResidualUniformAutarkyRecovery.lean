import ResidualUniformAutarky
import ResidualPureSweepBarrier
import AutarkyPadding

/-! Recover the original normalized source after removing the earlier padding. -/
namespace CanonicalResidual.UniformAutarky

open Cslib.Logic.PL ScopePadding

theorem step_padded_sublist (k : Nat) (f : CNF Nat) :
    (step (autarkyPad k f) true).Sublist (f.relabel (renamed (autarkyCap k))) := by
  let g := autarkyPad k f
  let keep (r : Clause Nat) := r.all fun l => decide (fenceSize (autarkyCap k) ≤ l.1)
  have every : (step g true).filter keep = step g true := by
    apply List.filter_eq_self.mpr
    intro r stays
    apply List.all_eq_true.mpr
    intro l used
    refine decide_eq_true (Nat.le_of_not_gt fun low => ?_)
    have member : l.1 ∈ (greatest g true).toFinset := by
      rw [greatest_eq_existing]
      exact autarkyPad_fence_found k f (Finset.mem_range.mpr low)
    exact (mem_erase.mp stays).2 l used member
  have sub := (step_sublist g true).filter keep
  rw [every,autarkyPad_filter_source k f] at sub
  exact sub

private theorem prepare_first_sublist (f : CNF Nat) : (prepare f).Sublist (step f true) := by
  have all (n : Nat) (g : CNF Nat) : (round^[n] g).Sublist g := by
    induction n with
    | zero => exact List.Sublist.refl _
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (round_sublist _).trans ih
  unfold prepare
  rw [Function.iterate_succ_apply]
  exact (all _ _).trans (step_sublist (step f true) false)

theorem prepare_protected_sublist (k : Nat) (f : CNF Nat) :
    (prepare (autarkyPad k (BinaryLookahead.protect f))).Sublist
      ((f.relabel (· + 6)).relabel (renamed (autarkyCap k))) := by
  let cap := autarkyCap k
  let norm := (f.relabel (·+6)).relabel (renamed cap)
  let left : Clause Nat := [(renamed cap 0,true),(renamed cap 1,true),(renamed cap 2,true)]
  let right : Clause Nat := [(renamed cap 3,true),(renamed cap 4,true),(renamed cap 5,true)]
  let g := autarkyPad k (BinaryLookahead.protect f)
  let result := prepare g
  have first : result.Sublist (left :: right :: norm) :=
    (prepare_first_sublist g).trans (step_padded_sublist k (BinaryLookahead.protect f))
  have absence (i : Nat) (low : i < 6) (r : Clause Nat) (used : r ∈ left :: right :: norm) :
      (renamed cap i,false) ∉ r := by
    rcases List.mem_cons.mp used with rfl | tail
    · simp [left]
    rcases List.mem_cons.mp tail with rfl | body
    · simp [right]
    · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp body
      obtain ⟨c,_,rfl⟩ := List.mem_map.mp hd
      intro lit
      obtain ⟨p,hp,eq⟩ := List.mem_map.mp lit
      obtain ⟨q,_,same⟩ := List.mem_map.mp hp
      have a : renamed cap p.1 = renamed cap i := congrArg Prod.fst eq
      have b : q.1+6 = p.1 := congrArg Prod.fst same
      have qBound := renamed_injective cap a
      omega
  have no (i : Nat) (low : i < 6) {r : Clause Nat} (l : (renamed cap i,true) ∈ r) :
      r ∉ result := by
    intro used
    have live : renamed cap i ∈ result.vars := CNF.mem_vars.mpr ⟨r,used,true,l⟩
    obtain ⟨q,hq,negative⟩ := prepared_both_signs g (renamed cap i) live false
    exact absence i low q (first.subset hq) negative
  have excludeLeft : left ∉ result := no 0 (by decide) (by simp [left])
  have excludeRight : right ∉ result := no 3 (by decide) (by simp [right])
  let keep (r : Clause Nat) : Bool := decide (r ≠ left ∧ r ≠ right)
  have same : result.filter keep = result := List.filter_eq_self.mpr (by
    intro r hr
    exact decide_eq_true ⟨fun eq => excludeLeft (eq ▸ hr),fun eq => excludeRight (eq ▸ hr)⟩)
  have narrowed := first.filter keep
  rw [same] at narrowed
  have filtered : (left :: right :: norm).filter keep = norm.filter keep := by simp [keep]
  rw [filtered] at narrowed
  exact narrowed.trans List.filter_sublist

theorem old_boundary_residual (f : CNF Nat) :
    (prepare (PureSweep.connectedImage f)).Sublist
      (((SupportBlindReduction.reduceThreeSAT f).relabel (· + 6)).relabel
        (renamed (autarkyCap ((BinaryLookahead.reduce f).length+32)))) :=
  prepare_protected_sublist _ (SupportBlindReduction.reduceThreeSAT f)

end CanonicalResidual.UniformAutarky

#print axioms CanonicalResidual.UniformAutarky.old_boundary_residual
