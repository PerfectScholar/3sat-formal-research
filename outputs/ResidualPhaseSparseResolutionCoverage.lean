import ResidualPhaseSparseResolution
import ResidualPhaseNeighbourhoodNormalize

namespace CanonicalResidual.PhaseJoin.Neighbourhood.Sparse

open Cslib.Logic.PL
open SinglePairPivot (rowCount)

def SparseFor (s : Split) (v : Nat) : Prop :=
  RightFree s v ∧ ∀ g ∈ s.2, ∀ f ∈ g.1, ∀ b : Bool, rowCount (s.1.1 ++ f) (v,b) ≤ 1

private theorem split_counts (p : Query) (f : CNF Nat) (l : Literal Nat) :
    rowCount (p.1.1.1 ++ f) l = rowCount (header p).2 l + rowCount (branch p f).1 l := by
  have partition : ((header p).2 ++ (header p).1).Perm p.1.1.1 :=
    List.perm_append_comm.trans (List.filter_append_perm (TwoTerminal.touches [p.2]) p.1.1.1)
  have counts := (partition.append_right f).countP_eq (·.contains l)
  rw [List.append_assoc,List.countP_append] at counts
  exact counts.symm

theorem admissible_sparse {s : Split} {v : Nat} (ok : SparseFor s v) : admissible (s,v) = true := by
  apply admissible_iff.mpr
  refine ⟨ok.1,fun g hg f hf => (SinglePairPivot.eligible_iff _).mpr fun b => ?_⟩
  have full := ok.2 g hg f hf (!b)
  have counts : rowCount (s.1.1 ++ f) (v,!b) =
      rowCount (header (s,v)).2 (v,!b) + rowCount (branch (s,v) f).1 (v,!b) := split_counts (s,v) f (v,!b)
  rw [counts] at full
  have localBound := SinglePairPivot.phase_le_rowCount (branch (s,v) f) b
  exact localBound.trans ((Nat.le_add_left ..).trans full)

theorem resolve_preserves_sparse {p : Query} {v : Nat} (ok : admissible p = true)
    (small : SparseFor p.1 v) : SparseFor (resolve p) v := by
  constructor
  · apply rightFree_iff.mpr
    have same : rightRows (resolve p) = rightRows p.1 := by
      unfold rightRows
      rw [(resolve_right p).1,(resolve_right p).2]
    rw [same]
    exact rightFree_iff.mp small.1
  · intro g hg f hf b
    obtain ⟨old,listed,rfl⟩ := List.mem_map.mp hg
    obtain ⟨oldPhase,inOld,rfl⟩ := List.mem_map.mp hf
    have full := small.2 old listed oldPhase inOld b
    have divided := split_counts p oldPhase (v,b)
    have output := SinglePairPivot.output_rowCount (branch p oldPhase)
      ((admissible_iff.mp ok).2 old listed oldPhase inOld) (v,b)
    change rowCount ((header p).2 ++ BoundedPivot.output (branch p oldPhase)) (v,b) ≤ 1
    rw [rowCount,List.countP_append]
    change rowCount (header p).2 (v,b) + rowCount (BoundedPivot.output (branch p oldPhase)) (v,b) ≤ 1
    omega

theorem reduce_preserves_sparse {s : Split} {v : Nat} (small : SparseFor s v) : SparseFor (reduce s) v := by
  cases found : pick s with
  | none => simpa [reduce,found] using small
  | some u => simpa [reduce,found] using resolve_preserves_sparse (pick_spec found).2 small

theorem prepare_removes {s : Split} {v : Nat} (small : SparseFor s v) : v ∉ leftNames (prepare s) := by
  have keep (n : Nat) : SparseFor (reduce^[n] s) v := by
    induction n with
    | zero => exact small
    | succ n ih => rw [Function.iterate_succ_apply']; exact reduce_preserves_sparse ih
  intro remains
  have good : admissible (prepare s,v) = true := admissible_sparse (keep _)
  have bad := pick_none.mp (prepare_fixed s) v remains
  rw [good] at bad
  contradiction

theorem prepare_leftCount (s : Split) : leftCount (prepare s) = leftCount s := by
  have step (q : Split) : leftCount (reduce q) = leftCount q := by
    cases found : pick q with
    | none => simp [reduce,found]
    | some v => simpa [reduce,found] using resolve_leftCount (q,v)
  have loop (n : Nat) : leftCount (reduce^[n] s) = leftCount s := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',step,ih]
  exact loop _

def step (s : Split) (v : Nat) : Split := if admissible (s,v) then resolve (s,v) else s

def run (s : Split) (order : List Nat) : Split := order.foldl step s

theorem step_sparse {s : Split} {v : Nat} (small : SparseFor s v) : step s v = resolve (s,v) := by
  simp [step,admissible_sparse small]

theorem step_leftCount (s : Split) (v : Nat) : leftCount (step s v) = leftCount s := by
  unfold step
  split
  · exact resolve_leftCount _
  · rfl

theorem run_leftCount (s : Split) (order : List Nat) : leftCount (run s order) = leftCount s := by
  induction order generalizing s with
  | nil => rfl
  | cons v order ih => rw [run,List.foldl_cons,← run,ih,step_leftCount]

theorem run_exact (s : Split) (order : List Nat) (ready : ∀ v ∈ order, SparseFor s v)
    (a : Nat → Bool) : eval (run s order) a = true ↔ (order.foldl quantify (fun x => eval s x = true)) a := by
  induction order generalizing s with
  | nil => rfl
  | cons v order ih =>
    have head := ready v List.mem_cons_self
    have next : ∀ u ∈ order, SparseFor (resolve (s,v)) u := fun u hu =>
      resolve_preserves_sparse (admissible_sparse head) (ready u (List.mem_cons_of_mem _ hu))
    have same : (fun x => eval (resolve (s,v)) x = true) = quantify (fun x => eval s x = true) v :=
      funext fun x => propext (resolve_exact head.1 x)
    rw [run,List.foldl_cons,List.foldl_cons,step_sparse head,← run,ih _ next,same]

end CanonicalResidual.PhaseJoin.Neighbourhood.Sparse

#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.Sparse.prepare_removes
#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.Sparse.prepare_leftCount
#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.Sparse.run_exact
