import ResidualBorrowedCoverConditionalRekeyNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.OrientedLinkBatch
open CanonicalResidual.ChainMatching (clash)
open scoped List

set_option maxRecDepth 19500
set_option maxHeartbeats 1350000

abbrev NamePair := Nat × Nat

def byName (live : List Job) (v : Nat) : List Job :=
  live.filter fun a => a.1 == v

def refutesRealization (q : Request) (a b : Job) : Bool :=
  if (leftKey a != leftKey b) && (rightKey a != rightKey b) then
    refutes q.1.1 q.1.2 q.2 a b
  else true

def learnable (q : Request) (p : NamePair) : Bool :=
  let first := byName q.2 p.1
  let second := byName q.2 p.2
  first.all fun a => second.all (refutesRealization q a)

def seed (q : Request) : List NamePair :=
  let names := (q.2.map Prod.fst).dedup
  names.flatMap fun a =>
    (names.filter fun b => decide (a < b) && !clash q.1.1 a b).map (fun b => (a,b))

def deny (p : NamePair) : Clause' := [(p.1,false),(p.2,false)]

def learned (all pending : List NamePair) : List NamePair :=
  all.filter fun p => !pending.contains p

def working (base : Rows) (all pending : List NamePair) : Rows :=
  base ++ (learned all pending).map deny

def advance (q : Request) (all pending : List NamePair) : List NamePair :=
  let table := working q.1.1 all pending
  pending.filter fun p => !learnable ((table,q.1.2),q.2) p

def settle (q : Request) (all : List NamePair) : List NamePair :=
  (advance q all)^[all.length] all

def strengthened (q : Request) : Rows :=
  let all := seed q
  working q.1.1 all (settle q all)

private theorem byName_exact {live : List Job} {a : Job} {v : Nat} :
    a ∈ byName live v ↔ a ∈ live ∧ a.1 = v := by
  simp [byName]

theorem learning_excludes_pair {left : List Clause'} {table : Rows} {live xs : List Job}
    (unique : left.Nodup) (scope : InScope left live) (full : Full left live xs)
    (safe : Safe table xs) {a b : Job} (ha : a ∈ xs) (hb : b ∈ xs)
    (cross : leftKey a ≠ leftKey b) :
    learnable ((table,left.length),live) (a.1,b.1) = false := by
  have different : rightKey a ≠ rightKey b :=
    fun eq => cross (congrArg leftKey (List.inj_on_of_nodup_map full.rightUnique ha hb eq))
  apply Bool.eq_false_of_not_eq_true
  intro ban
  have chooseA := List.all_eq_true.mp ban a (byName_exact.mpr ⟨full.available ha,rfl⟩)
  have chooseB := List.all_eq_true.mp chooseA b (byName_exact.mpr ⟨full.available hb,rfl⟩)
  have survived := safe_pair_not_refuted unique scope full safe ha hb
  simp [refutesRealization,cross,different,survived] at chooseB

theorem advance_sublist (q : Request) (all pending : List NamePair) :
    (advance q all pending).Sublist pending := List.filter_sublist

theorem iterate_sublist (q : Request) (all : List NamePair) (k : Nat) :
    ((advance q all)^[k] all).Sublist all := by
  induction k with
  | zero => exact List.Sublist.refl _
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (advance_sublist ..).trans ih

theorem learned_iff {all pending : List NamePair} {p : NamePair} :
    p ∈ learned all pending ↔ p ∈ all ∧ p ∉ pending := by
  simp [learned]

theorem advance_preserves {left : List Clause'} {table : Rows} {live xs : List Job}
    (unique : left.Nodup) (scope : InScope left live) (full : Full left live xs)
    (all pending : List NamePair) (safe : Safe (working table all pending) xs) :
    Safe (working table all (advance ((table,left.length),live) all pending)) xs := by
  have noEntry (a b : Job) (ha : a ∈ xs) (hb : b ∈ xs) (cross : leftKey a ≠ leftKey b) :
      [(a.1,false),(b.1,false)] ∉
        working table all (advance ((table,left.length),live) all pending) := by
    intro denied
    have conflict := safe a ha b hb cross
    have wanted (inOld : [(a.1,false),(b.1,false)] ∈ working table all pending) : False :=
      Bool.false_ne_true (conflict.symm.trans
        (Bool.or_eq_true_iff.mpr (Or.inl (List.contains_iff_mem.mpr inOld))))
    rcases List.mem_append.mp denied with base | staged
    · exact wanted (List.mem_append_left _ base)
    · obtain ⟨p,hp,eq⟩ := List.mem_map.mp staged
      have pairEq : p = (a.1,b.1) := by
        have sides : p.1 = a.1 ∧ p.2 = b.1 := by simpa [deny] using eq
        exact Prod.ext sides.1 sides.2
      subst p
      have carried := learned_iff.mp hp
      by_cases present : (a.1,b.1) ∈ pending
      · have no := learning_excludes_pair unique scope full safe ha hb cross
        have keep : (a.1,b.1) ∈ advance ((table,left.length),live) all pending :=
          List.mem_filter.mpr ⟨present,by simp [no]⟩
        exact carried.2 keep
      · exact wanted (List.mem_append_right _ (List.mem_map.mpr
          ⟨(a.1,b.1),learned_iff.mpr ⟨carried.1,present⟩,rfl⟩))
  intro a ha b hb cross
  apply Bool.eq_false_of_not_eq_true
  intro blocked
  rcases Bool.or_eq_true_iff.mp blocked with h | h
  · exact noEntry a b ha hb cross (List.contains_iff_mem.mp h)
  · exact noEntry b a hb ha cross.symm (List.contains_iff_mem.mp h)

theorem working_start (table : Rows) (all : List NamePair) :
    working table all all = table := by
  have empty : learned all all = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro p hp
    exact (learned_iff.mp hp).2 (learned_iff.mp hp).1
  simp [working,empty]

theorem closure_preserves {left : List Clause'} {table : Rows} {live xs : List Job}
    (unique : left.Nodup) (scope : InScope left live) (full : Full left live xs) (safe : Safe table xs) :
    Safe (strengthened ((table,left.length),live)) xs := by
  let all := seed ((table,left.length),live)
  have steps (k : Nat) : Safe (working table all
      ((advance ((table,left.length),live) all)^[k] all)) xs := by
    induction k with
    | zero =>
      change Safe (working table all all) xs
      rwa [working_start]
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact advance_preserves unique scope full _ _ ih
  exact steps all.length

theorem closure_implies_original {q : Request} {xs : List Job}
    (safe : Safe (strengthened q) xs) : Safe q.1.1 xs := by
  intro a ha b hb cross
  apply Bool.eq_false_of_not_eq_true
  intro bad
  have old := safe a ha b hb cross
  have recorded : clash (strengthened q) a.1 b.1 = true := by
    rcases Bool.or_eq_true_iff.mp bad with forward | back
    · exact Bool.or_eq_true_iff.mpr (Or.inl (List.contains_iff_mem.mpr
        (List.mem_append_left _ (List.contains_iff_mem.mp forward))))
    · exact Bool.or_eq_true_iff.mpr (Or.inr (List.contains_iff_mem.mpr
        (List.mem_append_left _ (List.contains_iff_mem.mp back))))
  exact Bool.false_ne_true (old.symm.trans recorded)

private theorem stable_after (q : Request) (all pending : List NamePair) (k : Nat)
    (enough : pending.length ≤ k) :
    advance q all ((advance q all)^[k] pending) = (advance q all)^[k] pending := by
  induction k generalizing pending with
  | zero =>
    have empty : pending = [] := List.length_eq_zero_iff.mp (by omega)
    simp [empty,advance]
  | succ n ih =>
    by_cases fixed : advance q all pending = pending
    · simpa [Function.iterate_fixed fixed] using fixed
    · have drops : (advance q all pending).length < pending.length :=
        Nat.lt_of_not_ge fun h => fixed ((advance_sublist ..).eq_of_length_le h)
      rw [Function.iterate_succ_apply]
      exact ih _ (by omega)

theorem closure_fixed (q : Request) (all : List NamePair) :
    advance q all (settle q all) = settle q all :=
  stable_after q all all all.length le_rfl

theorem no_remaining_refutations (q : Request) {p : NamePair}
    (still : p ∈ settle q (seed q)) :
    learnable ((strengthened q,q.1.2),q.2) p = false := by
  have kept : p ∈ advance q (seed q) (settle q (seed q)) :=
    (closure_fixed q _).symm ▸ still
  have test := (List.mem_filter.mp kept).2
  simpa only [strengthened,Bool.not_eq_true'] using test

theorem rounds_bound (q : Request) :
    (seed q).length ≤ (q.2.map Prod.fst).dedup.length * (q.2.map Prod.fst).dedup.length := by
  let names := (q.2.map Prod.fst).dedup
  have bound (xs : List Nat) :
      (xs.flatMap fun a =>
        (names.filter fun b => decide (a < b) && !clash q.1.1 a b).map (fun b => (a,b))).length ≤
        xs.length * names.length := by
    induction xs with
    | nil => simp
    | cons a tail ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,Nat.add_mul,Nat.one_mul]
      exact (Nat.add_le_add List.filter_sublist.length_le ih).trans (by rw [Nat.add_comm])
  exact bound names

theorem restricted_subset_of_table {small large : Rows} (contained : small ⊆ large)
    (live : List Job) (a b : Job) :
    conditioned large live a b ⊆ conditioned small live a b := by
  have carries (x y : Nat) : clash small x y = true → clash large x y = true := by
    intro evidence
    rcases Bool.or_eq_true_iff.mp evidence with forward | reverse
    · exact Bool.or_eq_true_iff.mpr (Or.inl (List.contains_iff_mem.mpr
        (contained (List.contains_iff_mem.mp forward))))
    · exact Bool.or_eq_true_iff.mpr (Or.inr (List.contains_iff_mem.mpr
        (contained (List.contains_iff_mem.mp reverse))))
  have disagrees_carries {x j : Job} (hit : disagrees small x j = true) :
      disagrees large x j = true := by
    obtain ⟨keys,clash⟩ := Bool.and_eq_true_iff.mp hit
    exact Bool.and_eq_true_iff.mpr ⟨keys,carries _ _ clash⟩
  intro j hj
  obtain ⟨inTrim,holds⟩ := List.mem_filter.mp hj
  obtain ⟨seen,noA,noB⟩ := trimmed_iff.mp inTrim
  have keep (x : Job) (off : disagrees large x j = false) : disagrees small x j = false :=
    Bool.eq_false_of_not_eq_true (fun yes => Bool.false_ne_true (off.symm.trans (disagrees_carries yes)))
  exact List.mem_filter.mpr ⟨trimmed_iff.mpr ⟨seen,keep a noA,keep b noB⟩,holds⟩

theorem refutes_of_smaller_matching_failure {left : List Clause'} {small large : Rows}
    {live : List Job} (contained : small ⊆ large) (scope : InScope left live) {a b : Job}
    (missing : reaches left.length (conditioned small live a b) = false) :
    refutes large left.length live a b = true := by
  have smaller := conditioned_scope (table := small) scope a b
  have larger := conditioned_scope (table := large) scope a b
  apply refutes_if_no_joint_support
  apply Bool.eq_false_of_not_eq_true
  rintro hit
  obtain ⟨xs,full⟩ := (reaches_exact larger).mp hit
  have fullSmall : Full left (conditioned small live a b) xs :=
    ⟨fun j hj => restricted_subset_of_table contained live a b (full.available hj),
      full.leftUnique,full.rightUnique,full.count⟩
  exact Bool.false_ne_true (missing.symm.trans ((reaches_exact smaller).mpr ⟨xs,fullSmall⟩))

#print axioms learning_excludes_pair
#print axioms advance_preserves
#print axioms closure_preserves
#print axioms closure_implies_original
#print axioms closure_fixed
#print axioms no_remaining_refutations
#print axioms rounds_bound
#print axioms refutes_of_smaller_matching_failure

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs
