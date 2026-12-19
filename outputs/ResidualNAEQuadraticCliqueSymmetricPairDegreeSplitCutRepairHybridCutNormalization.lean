import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitCutRepairCutNormalizationWeight
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitCutRepairZeroDemandTriangleIteration

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair

namespace Hybrid

open RowAggregation

set_option maxHeartbeats 2600000

def candidates (q : Network) : List (Nat × Nat) :=
  (names q).flatMap fun a => (names q).map (a, ·)

def firstBond (q : Network) : Option (Nat × Nat) :=
  (candidates q).find? fun p => DominantCut.gate q p.1 p.2

def next (q : Network) : Option Network :=
  match firstBond q with
  | some p => (DominantCut.attempt q p.1 p.2).map compact
  | none => match ZeroDemand.nextCenter q with
    | some v => (ZeroDemand.eliminateClean v q).map compact
    | none => none

def advance (q : Network) : Network := (next q).getD q

def Fixed (q : Network) : Prop := firstBond q = none ∧ ZeroDemand.nextCenter q = none

def normalize (q : Network) : Network := advance^[ (names q).length ] (compact q)

theorem candidates_exact (q : Network) (a b : Nat) : (a,b) ∈ candidates q ↔ a ∈ names q ∧ b ∈ names q := by
  unfold candidates
  constructor
  · intro hit
    obtain ⟨i,hi,seen⟩ := List.mem_flatMap.mp hit
    obtain ⟨j,hj,eq⟩ := List.mem_map.mp seen
    cases eq
    exact ⟨hi,hj⟩
  · rintro ⟨ha,hb⟩
    exact List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩

theorem fixed_exact (q : Network) : Fixed q ↔
    (∀ a ∈ names q, ∀ b ∈ names q, DominantCut.gate q a b = false) ∧ ZeroDemand.Fixed q := by
  rw [Fixed,ZeroDemand.next_none_iff]
  constructor
  · rintro ⟨none,done⟩
    exact ⟨fun a ha b hb => Bool.eq_false_iff.mpr (List.find?_eq_none.mp none (a,b) ((candidates_exact q a b).mpr ⟨ha,hb⟩)),done⟩
  · rintro ⟨none,done⟩
    refine ⟨List.find?_eq_none.mpr ?_,done⟩
    rintro ⟨a,b⟩ hit
    have ⟨ha,hb⟩ := (candidates_exact q a b).mp hit
    exact Bool.eq_false_iff.mp (none a ha b hb)

theorem next_none_iff (q : Network) : next q = none ↔ Fixed q := by
  cases bond : firstBond q with
  | none =>
    cases star : ZeroDemand.nextCenter q with
    | none => simp [next,Fixed,bond,star]
    | some v =>
      have can : (ZeroDemand.eliminateClean v q).isSome = true :=
        List.find?_some (p := fun v => (ZeroDemand.eliminateClean v q).isSome) star
      cases h : ZeroDemand.eliminateClean v q <;> simp [h,next,Fixed,bond,star] at can ⊢
  | some p =>
    have can : DominantCut.gate q p.1 p.2 = true :=
      List.find?_some (p := fun (p : Nat × Nat) => DominantCut.gate q p.1 p.2) bond
    simp [next,Fixed,bond,DominantCut.attempt,can]

private theorem compact_violation (q : Network) :
    (∃ s : Nat → Bool, violates q s) ↔ ∃ s : Nat → Bool, violates (compact q) s := by
  apply exists_congr
  intro s
  have a := compact_exact q s
  have b := compact_exact q (fun v => !s v)
  simp only [violates,a.1,a.2,b.1]

private theorem subset_rank {a b : Network} (h : names a ⊆ names b) :
    ZeroDemand.rank a ≤ ZeroDemand.rank b :=
  Finset.card_le_card (fun _ hx => List.mem_toFinset.mpr (h (List.mem_toFinset.mp hx)))

structure Progress (q out : Network) : Prop where
  exact : (∃ s : Nat → Bool, violates q s) ↔ ∃ s : Nat → Bool, violates out s
  subset : names out ⊆ names q
  rank_lt : ZeroDemand.rank out < ZeroDemand.rank q
  demand_le : out.1.length ≤ q.1.length
  wire_le : out.2.length ≤ q.2.length+3
  total_le : totalWeight out ≤ 2*totalWeight q

private theorem dominant_progress {q out : Network} {a b : Nat} (hit : DominantCut.attempt q a b = some out) :
    Progress q (compact out) := by
  have rank := DominantCut.attempt_rank hit
  have size := DominantCut.attempt_size hit
  have sub := (DominantCut.attempt_names hit).1
  have cost := dominant_step_total hit
  refine ⟨(DominantCut.attempt_exact hit).trans (compact_violation out),
    fun _ hv => sub (compact_names out hv),(subset_rank (compact_names out)).trans_lt rank,
    (compact_size out).1.trans_eq size.1,?_,?_⟩
  · exact ((compact_size out).2.trans size.2).trans (by omega)
  · have le := (compact_weight out).trans cost
    omega

private theorem triangle_progress {q out : Network} {v : Nat} (hit : ZeroDemand.eliminateClean v q = some out)
    (seen : v ∈ names q) : Progress q (compact out) := by
  have rank := ZeroDemand.clean_elimination_strict hit seen
  have size := ZeroDemand.clean_elimination_size hit
  have sub := (ZeroDemand.clean_elimination_names hit).1
  have cost := triangle_step_total hit
  exact ⟨(ZeroDemand.eliminate_clean_exact hit).trans (compact_violation out),
    fun _ hv => sub (compact_names out hv),(subset_rank (compact_names out)).trans_lt rank,
    (compact_size out).1.trans_eq size.1,(compact_size out).2.trans size.2,(compact_weight out).trans cost⟩

theorem next_progress {q out : Network} (hit : next q = some out) : Progress q out := by
  cases bond : firstBond q with
  | none =>
    cases star : ZeroDemand.nextCenter q with
    | none => simp [next,bond,star] at hit
    | some v =>
      rw [next,bond,star] at hit
      obtain ⟨raw,found,rfl⟩ := Option.map_eq_some_iff.mp hit
      exact triangle_progress found (List.mem_of_find?_eq_some star)
  | some p =>
    rw [next,bond] at hit
    obtain ⟨raw,found,rfl⟩ := Option.map_eq_some_iff.mp hit
    exact dominant_progress found

theorem advance_cases (q : Network) : (Fixed q ∧ advance q = q) ∨ Progress q (advance q) := by
  cases found : next q with
  | none => exact .inl ⟨(next_none_iff q).mp found,by simp [advance,found]⟩
  | some out => rw [advance,found]; exact .inr (next_progress found)

theorem fixed_advance {q : Network} (fixed : Fixed q) : advance q = q := by
  simp [advance,(next_none_iff q).mpr fixed]

theorem advance_exact (q : Network) :
    (∃ s : Nat → Bool, violates q s) ↔ ∃ s : Nat → Bool, violates (advance q) s := by
  rcases advance_cases q with ⟨_,same⟩ | more
  · rw [same]
  · exact more.exact

private theorem fixed_iterate {q : Network} (h : Fixed q) (n : Nat) : advance^[n] q = q := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,fixed_advance h]

theorem fixed_after_rank (n : Nat) (q : Network) (room : ZeroDemand.rank q ≤ n) :
    Fixed (advance^[n] q) := by
  induction n generalizing q with
  | zero =>
    have empty : (names q).toFinset = ∅ := Finset.card_eq_zero.mp (by omega : ZeroDemand.rank q = 0)
    have no : ∀ v, v ∉ names q := by
      intro v seen
      have yes := List.mem_toFinset.mpr seen
      rw [empty] at yes
      simp at yes
    change Fixed q
    exact (fixed_exact q).mpr ⟨fun a ha _ _ => (no a ha).elim,fun a ha => (no a ha).elim⟩
  | succ n ih =>
    rcases advance_cases q with ⟨fixed,_⟩ | more
    · rwa [fixed_iterate fixed]
    · rw [Function.iterate_succ_apply]
      exact ih (advance q) (by have := more.rank_lt; omega)

theorem normalize_fixed (q : Network) : Fixed (normalize q) :=
  fixed_after_rank _ (compact q) ((subset_rank (compact_names q)).trans (List.toFinset_card_le (names q)))

theorem normalize_exact (q : Network) :
    (∃ s : Nat → Bool, violates q s) ↔ ∃ s : Nat → Bool, violates (normalize q) s := by
  have all (n : Nat) :
    (∃ s : Nat → Bool, violates (compact q) s) ↔ ∃ s : Nat → Bool, violates (advance^[n] (compact q)) s := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (advance_exact _)
  exact (compact_violation q).trans (all _)

structure LoopBound (q : Network) (i : Nat) (out : Network) : Prop where
  names_subset : names out ⊆ names q
  demand_le : out.1.length ≤ q.1.length
  wire_le : out.2.length ≤ q.2.length+3*i
  total_le : totalWeight out ≤ 2^i*totalWeight q

theorem loop_base (q : Network) : LoopBound q 0 (compact q) :=
  ⟨compact_names q,(compact_size q).1,by simpa using (compact_size q).2,by simpa using compact_weight q⟩

theorem loop_advance {q out : Network} {i : Nat} (state : LoopBound q i out) : LoopBound q (i+1) (advance out) := by
  have wire := state.wire_le
  rcases advance_cases out with ⟨_,same⟩ | more
  · rw [same]
    refine ⟨state.names_subset,state.demand_le,by omega,?_⟩
    have weight := state.total_le
    rw [pow_succ',Nat.mul_assoc]
    omega
  · refine ⟨fun _ h => state.names_subset (more.subset h),more.demand_le.trans state.demand_le,?_,?_⟩
    · have w := more.wire_le
      omega
    · rw [pow_succ',Nat.mul_assoc]
      exact more.total_le.trans (Nat.mul_le_mul_left _ state.total_le)

theorem iterate_bound (q : Network) (i : Nat) : LoopBound q i (advance^[i] (compact q)) := by
  induction i with
  | zero => exact loop_base q
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact loop_advance ih

#print axioms fixed_exact
#print axioms normalize_fixed
#print axioms normalize_exact
#print axioms iterate_bound

end Hybrid
end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair
