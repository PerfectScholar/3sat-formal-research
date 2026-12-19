import ResidualJointPivotNative
import ResidualJointPivotLowerBound
import ResidualTrailRestriction

/-! The generic budgeted projection attains the short joint formula on the separation family. -/
namespace CanonicalResidual.JointPivot

open Cslib.Logic.PL

private def units (ns : List Nat) : CNF Nat := ns.map fun v => [(v,true)]

private theorem restrict_block (x y bx by' : Bool) (ns : List Nat) (apart : ∀ v ∈ ns, 2 ≤ v) :
    ((guardedPhase x y ns).restrict 0 bx).restrict 1 by' =
      if x = bx ∧ y = by' then units ns else [] := by
  have row (v : Nat) (hv : 2 ≤ v) :
      ((CNF.restrict [[(0,!x),(1,!y),(v,true)]] 0 bx).restrict 1 by') =
        if x = bx ∧ y = by' then [[(v,true)]] else [] := by
    have n0 : v ≠ 0 := by omega
    have n1 : v ≠ 1 := by omega
    cases x <;> cases y <;> cases bx <;> cases by' <;>
      simp [CNF.restrict,n0,n1,Ne.symm n0,Ne.symm n1]
  induction ns with
  | nil => split <;> rfl
  | cons v vs ih =>
    change ((CNF.restrict ([[(0,!x),(1,!y),(v,true)]] ++ guardedPhase x y vs) 0 bx).restrict 1 by') = _
    rw [TrailRestriction.restrict_append,TrailRestriction.restrict_append,row v (apart v List.mem_cons_self),
      ih (fun u hu => apart u (List.mem_cons_of_mem _ hu))]
    by_cases same : x = bx ∧ y = by' <;> simp [same,units]

private theorem all_touch (k : Nat) (r : Clause Nat) (h : r ∈ family k) :
    PairProjection.touches (0,1) r = true := by
  have block (x y : Bool) (ns : List Nat) : ∀ c ∈ guardedPhase x y ns, PairProjection.touches (0,1) c = true := by
    intro c hc
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hc
    rfl
  simp only [family,List.mem_append] at h
  rcases h with ((h | h) | h) | h <;> exact block _ _ _ _ h

private theorem local_family (k : Nat) : PairProjection.localRows (family k,(0,1)) = family k :=
  List.filter_eq_self.mpr (all_touch k)

private theorem outside_family (k : Nat) : PairProjection.outsideRows (family k,(0,1)) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro r hr
  change ¬ (!PairProjection.touches (0,1) r) = true
  simp [all_touch k r hr]

private theorem pool_family (k : Nat) : pool (family k,(0,1)) =
    [units (leftNames k), [[(2,true)]], units (rightNames k), units (leftNames k)] := by
  have left : ∀ v ∈ leftNames k, 2 ≤ v := fun v h => (by decide : 2 ≤ 3).trans (left_away k v h)
  have middle : ∀ v ∈ [2], 2 ≤ v := by simp
  have reduce (x y : Bool) : PairProjection.phase (family k,(0,1)) x y =
      (if x = false ∧ y = false then units (leftNames k) else []) ++
      (if x = false ∧ y = true then units [2] else []) ++
      (if x = true ∧ y = false then units (rightNames k) else []) ++
      (if x = true ∧ y = true then units (leftNames k) else []) := by
    rw [PairProjection.phase,local_family]
    simp only [family,TrailRestriction.restrict_append,
      restrict_block false false _ _ _ left,restrict_block false true _ _ _ middle,
      restrict_block true false _ _ _ (right_away k),restrict_block true true _ _ _ left]
    cases x <;> cases y <;> rfl
  simp [pool,reduce,units]

private theorem prune_family (k : Nat) (large : 3 ≤ k) : prune (pool (family k,(0,1))) =
    [[[(2,true)]], units (leftNames k)] := by
  let a := units (leftNames k)
  let b : CNF Nat := [[(2,true)]]
  let c := units (rightNames k)
  have al : a.length = k := by simp [a,units,leftNames]
  have bl : b.length = 1 := rfl
  have cl : c.length = k+1 := by simp [c,units,rightNames]
  have ba : b ≠ a := fun e => by have sizes := congrArg List.length e; omega
  have bc : b ≠ c := fun e => by have sizes := congrArg List.length e; omega
  have ca : c ≠ a := fun e => by have sizes := congrArg List.length e; omega
  have dedup : ([a,b,c,a] : List (CNF Nat)).dedup = [b,c,a] := by
    rw [List.dedup_cons_of_mem (by simp)]
    exact List.dedup_eq_self.mpr (by simp [ba,bc,ca])
  have kills : dominates b c = true := by
    apply (dominates_iff b c).mpr
    refine ⟨by omega,?_⟩
    intro r hr
    have same : r = [(2,true)] := List.mem_singleton.mp hr
    rw [same]
    exact List.mem_map.mpr ⟨2,List.mem_cons_self,rfl⟩
  have misses : dominates b a = false := by
    apply Bool.eq_false_iff.mpr
    intro hit
    have found : [(2,true)] ∈ a := ((dominates_iff b a).mp hit).2 List.mem_cons_self
    obtain ⟨v,hv,eq⟩ := List.mem_map.mp found
    have lo := left_away k v hv
    simp at eq
    omega
  have notSmaller {f g : CNF Nat} (h : g.length ≤ f.length) : dominates f g = false := by
    simp [dominates,not_lt.mpr h]
  have cb : dominates c b = false := notSmaller (by omega)
  have ab : dominates a b = false := notSmaller (by omega)
  have aca : dominates c a = false := notSmaller (by omega)
  change prune (pool (family k,(0,1))) = [b,a]
  rw [pool_family,prune,dedup]
  simp [undominated,kills,misses,cb,ab,aca,notSmaller le_rfl]

theorem family_summary_count (k : Nat) (large : 3 ≤ k) : summaryCount (family k,(0,1)) = k := by
  simp [summaryCount,prune_family k large,slot,units,leftNames]

theorem family_raw_count (k : Nat) : (PairProjection.localProjection (family k,(0,1))).length = k*k*(k+1) := by
  have lengths : (pool (family k,(0,1))).map List.length = [k,1,k+1,k] := by
    rw [pool_family]
    simp [units,leftNames,rightNames]
  simp only [pool,List.map_cons,List.map_nil,List.cons.injEq,and_true] at lengths
  rcases lengths with ⟨a,b,c,d⟩
  rw [PairProjection.localProjection,PairProjection.disjoin_length,PairProjection.disjoin_length,
    PairProjection.disjoin_length,a,b,c,d]
  ring

theorem family_joint_pass (k : Nat) (large : 3 ≤ k) :
    ∃ g : CNF Nat, tryPair (family k,(0,1)) = some g ∧ g.length = k ∧
      ∀ a : Nat → Bool, g.eval a = (collapsed k).eval a := by
  have admissible : eligible (family k,(0,1)) = true := by
    apply decide_eq_true
    rw [family_summary_count k large,local_family,family_length]
    omega
  refine ⟨output (family k,(0,1)),by simp [tryPair,admissible],?_,?_⟩
  · rw [output,outside_family,List.nil_append,summary_count,family_summary_count k large]
  · intro a
    exact Bool.eq_iff_iff.mpr ((output_exact (family k,(0,1)) a).trans (collapsed_exact k a).symm)

theorem both_single_fail (k : Nat) (large : 3 ≤ k) (b : Bool) :
    WidthFreePivot.eligible (family k,if b then 0 else 1) = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  have less := WidthFreePivot.output_rows hit
  have greater := projection_separation k large b _ (BoundedPivot.output_exact (family k,if b then 0 else 1))
  exact (Nat.not_lt_of_ge less) greater

end CanonicalResidual.JointPivot

#print axioms CanonicalResidual.JointPivot.family_joint_pass
#print axioms CanonicalResidual.JointPivot.both_single_fail
#print axioms CanonicalResidual.JointPivot.family_raw_count
