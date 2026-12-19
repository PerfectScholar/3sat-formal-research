import ResidualBorrowedRecomputedOmission

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins
open PeerMatrix (positive negativeRow)

set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

def Public (x : Nat) : Prop := x % 8 ≠ 7 ∨ x < 23

def gate (count a i : Nat) : Nat := 8 * (a * count + i) + 23

def enter (count a i : Nat) : Key := [(a,false),positive (gate count a i)]

def exit (count : Nat) (e : Arc) (i : Nat) : Key := [(gate count e.1 i,false),(e.2,false)]

def tails (es : List Arc) : List Nat := (es.map Prod.fst).dedup

def enterRows (count a : Nat) : CNF Nat := (List.range count).map (enter count a)

def exitRows (count : Nat) (e : Arc) : CNF Nat := (List.range count).map (exit count e)

/-- All edges with the same tail use a single entrance at each replica index. -/
def expand (count : Nat) (es : List Arc) : CNF Nat :=
  (tails es).flatMap (enterRows count) ++ es.flatMap (exitRows count)

def intact (count : Nat) (removed : List Key) (e : Arc) : Bool :=
  (List.range count).any fun i => !removed.contains (enter count e.1 i) && !removed.contains (exit count e i)

def visibleEdges (count : Nat) (es : List Arc) (removed : List Key) : List Arc :=
  es.filter (intact count removed)

def projectedFrame (count : Nat) (es : List Arc) (removed : List Key) : CNF Nat :=
  (visibleEdges count es removed).map negativeRow

theorem intact_exact {count : Nat} {removed : List Key} {e : Arc} :
    intact count removed e = true ↔
      ∃ i < count, enter count e.1 i ∉ removed ∧ exit count e i ∉ removed := by
  simp [intact,List.any_eq_true]

theorem enter_used {count : Nat} {es : List Arc} {a i : Nat} (aUsed : a ∈ tails es) (index : i < count) :
    enter count a i ∈ expand count es :=
  List.mem_append_left _ (List.mem_flatMap.mpr ⟨a,aUsed,List.mem_map_of_mem (List.mem_range.mpr index)⟩)

theorem exit_used {count : Nat} {es : List Arc} {e : Arc} {i : Nat} (eUsed : e ∈ es) (index : i < count) :
    exit count e i ∈ expand count es :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨e,eUsed,List.mem_map_of_mem (List.mem_range.mpr index)⟩)

theorem expanded_clauses {count : Nat} {es : List Arc} {r : Key} (seen : r ∈ expand count es) :
    (∃ a ∈ tails es, ∃ i < count, r = enter count a i) ∨
      ∃ e ∈ es, ∃ i < count, r = exit count e i := by
  rcases List.mem_append.mp seen with head | tail
  · obtain ⟨a,ha,used⟩ := List.mem_flatMap.mp head
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp used
    exact Or.inl ⟨a,ha,i,List.mem_range.mp hi,rfl⟩
  · obtain ⟨e,he,used⟩ := List.mem_flatMap.mp tail
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp used
    exact Or.inr ⟨e,he,i,List.mem_range.mp hi,rfl⟩

theorem expanded_binary (count : Nat) (es : List Arc) : Binary (expand count es) := by
  intro r hr
  rcases expanded_clauses hr with ⟨a,_,i,_,rfl⟩ | ⟨e,_,i,_,rfl⟩ <;> exact Nat.le_refl 2

theorem projected_binary (count : Nat) (es : List Arc) (removed : List Key) :
    Binary (projectedFrame count es removed) := by
  intro r hr
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp hr
  exact Nat.le_refl 2

theorem expand_count (count : Nat) (es : List Arc) :
    (expand count es).length = ((tails es).length + es.length) * count := by
  have countCopies {A : Type} (ls : List A) (render : A → Nat → Clause Nat) :
      (ls.flatMap (fun a => (List.range count).map (render a))).length = ls.length * count := by
    induction ls with
    | nil => simp
    | cons a rest ih =>
      simp only [List.flatMap_cons,List.length_append,ih,List.length_map,List.length_range,List.length_cons,
        Nat.add_mul]
      omega
  unfold expand enterRows exitRows
  rw [List.length_append,countCopies,countCopies,Nat.add_mul]

theorem code_injective {count a b i j : Nat} (hi : i < count) (hj : j < count)
    (eq : gate count a i = gate count b j) : a = b ∧ i = j := by
  have values : a * count + i = b * count + j := by unfold gate at eq; omega
  have pos : 0 < count := by omega
  have quot := congrArg (· / count) values
  have rem := congrArg (· % count) values
  simp only [Nat.mul_comm _ count,Nat.mul_add_div pos,Nat.div_eq_of_lt hi,Nat.div_eq_of_lt hj,Nat.add_zero] at quot
  simp only [Nat.mul_comm _ count,Nat.mul_add_mod,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at rem
  exact ⟨quot,rem⟩

private theorem enter_exit_differ (count a i : Nat) (e : Arc) (j : Nat) :
    enter count a i ≠ exit count e j := by
  intro same
  have sign : true = false := congrArg (fun r => (r.getD 1 (positive 0)).2) same
  contradiction

private theorem enter_index {count a b i j : Nat} (hi : i < count) (hj : j < count)
    (same : enter count a i = enter count b j) : a = b ∧ i = j :=
  code_injective hi hj (congrArg (fun r => (r.getD 1 (positive 0)).1) same)

private theorem exit_index {count : Nat} (e : Arc) {i j : Nat} (hi : i < count) (hj : j < count)
    (same : exit count e i = exit count e j) : i = j :=
  (code_injective hi hj (congrArg (fun r => (r.headD (positive 0)).1) same)).2

theorem fewer_deletions_preserve_each_edge {count : Nat} {removed : List Key}
    (within : removed.length < count) (e : Arc) : intact count removed e = true := by
  classical
  by_contra failed
  let hit (i : Fin count) := if enter count e.1 i ∈ removed then enter count e.1 i else exit count e i
  have alwaysRemoved (i : Fin count) : hit i ∈ removed := by
    by_cases h : enter count e.1 i ∈ removed
    · simp [hit,h]
    · have cut : exit count e i ∈ removed := by
        by_contra last
        exact failed (intact_exact.mpr ⟨i,i.isLt,h,last⟩)
      simpa [hit,h] using cut
  have injective : Function.Injective hit := by
    intro i j eq
    apply Fin.ext
    by_cases hi : enter count e.1 i ∈ removed <;> by_cases hj : enter count e.1 j ∈ removed
    · exact (enter_index i.isLt j.isLt (by simpa [hit,hi,hj] using eq)).2
    · exact (enter_exit_differ count e.1 i e j (by simpa [hit,hi,hj] using eq)).elim
    · exact (enter_exit_differ count e.1 j e i (by simpa [hit,hi,hj] using eq.symm)).elim
    · exact exit_index e i.isLt j.isLt (by simpa [hit,hi,hj] using eq)
  have subset : Finset.univ.map (⟨hit,injective⟩ : Fin count ↪ Key) ⊆ removed.toFinset := by
    intro r used
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp used
    exact List.mem_toFinset.mpr (alwaysRemoved i)
  have bound := (Finset.card_le_card subset).trans (List.toFinset_card_le removed)
  rw [Finset.card_map,Finset.card_univ,Fintype.card_fin] at bound
  omega

theorem budget_preserves_frame {count : Nat} (es : List Arc) {removed : List Key}
    (within : removed.length < count) :
    projectedFrame count es removed = es.map negativeRow := by
  have unchanged : visibleEdges count es removed = es := List.filter_eq_self.mpr
    (fun e _ => fewer_deletions_preserve_each_edge within e)
  simp [projectedFrame,unchanged]

/-- Deleting every shared entrance for one tail disables exactly its outgoing arc tests. -/
theorem cut_shared_tail {count : Nat} (positiveCount : 0 < count) (es : List Arc) (a : Nat) :
    visibleEdges count es (enterRows count a) = es.filter (fun e => e.1 != a) := by
  apply List.filter_congr
  intro e _
  by_cases same : e.1 = a
  · have blocked : intact count (enterRows count a) e = false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      obtain ⟨i,hi,keep,_⟩ := intact_exact.mp yes
      apply keep
      change enter count e.1 i ∈ (List.range count).map (enter count a)
      rw [same]
      exact List.mem_map_of_mem (List.mem_range.mpr hi)
    simp [blocked,same]
  · have intactAtZero : intact count (enterRows count a) e = true := by
      apply intact_exact.mpr
      refine ⟨0,positiveCount,?_,?_⟩
      · intro cut
        obtain ⟨j,hj,eq⟩ := List.mem_map.mp cut
        exact same (enter_index positiveCount (List.mem_range.mp hj) eq.symm).1
      · intro cut
        obtain ⟨j,_,eq⟩ := List.mem_map.mp cut
        exact enter_exit_differ count a j e 0 eq
    simp [intactAtZero,same]

def extend (count : Nat) (removed : List Key) (a : Nat → Bool) (x : Nat) : Bool :=
  if x % 8 = 7 ∧ 23 ≤ x then
    let slot := (x - 23) / 8
    a (slot / count) && !removed.contains (enter count (slot / count) (slot % count))
  else a x

theorem extend_public {count : Nat} {removed : List Key} {a : Nat → Bool} {x : Nat} (hx : Public x) :
    extend count removed a x = a x := by
  unfold extend
  rw [ite_eq_right]
  rcases hx with h | h
  · exact fun yes => h yes.1
  · exact fun yes => (Nat.not_le_of_lt h) yes.2

private theorem extend_gate {count : Nat} (removed : List Key) (a : Nat → Bool) (x i : Nat) (hi : i < count) :
    extend count removed a (gate count x i) = (a x && !removed.contains (enter count x i)) := by
  have pos : 0 < count := by omega
  have flag : gate count x i % 8 = 7 ∧ 23 ≤ gate count x i := by unfold gate; omega
  have slot : (gate count x i - 23) / 8 = x * count + i := by unfold gate; omega
  unfold extend
  rw [ite_eq_left flag,slot]
  dsimp only
  rw [Nat.mul_comm x count,Nat.mul_add_div pos,Nat.div_eq_of_lt hi,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt hi]

private theorem enter_eval (count : Nat) (a : Nat → Bool) (x i : Nat) :
    (enter count x i).eval a = true ↔ a x = false ∨ a (gate count x i) = true := by
  simp [enter,Clause.eval_cons,Clause.eval_nil,positive,Bool.or_eq_true]

private theorem exit_eval (count : Nat) (a : Nat → Bool) (e : Arc) (i : Nat) :
    (exit count e i).eval a = true ↔ a (gate count e.1 i) = false ∨ a e.2 = false := by
  simp [exit,Clause.eval_cons,Clause.eval_nil,Bool.or_eq_true]

private theorem neg_eval (a : Nat → Bool) (e : Arc) :
    (negativeRow e).eval a = true ↔ a e.1 = false ∨ a e.2 = false := by
  simp [negativeRow,Clause.eval_cons,Clause.eval_nil,Bool.or_eq_true]

theorem projection_sound {count : Nat} {es : List Arc} {removed : List Key} {a : Nat → Bool}
    (satisfied : (retained removed (expand count es)).eval a = true) :
    (projectedFrame count es removed).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  obtain ⟨e,available,rfl⟩ := List.mem_map.mp used
  obtain ⟨eUsed,live⟩ := List.mem_filter.mp available
  obtain ⟨i,hi,headKept,tailKept⟩ := intact_exact.mp live
  have tailUsed : e.1 ∈ tails es := List.mem_dedup.mpr (List.mem_map_of_mem eUsed)
  have eval := (CNF.eval_eq_true_iff ..).mp satisfied
  have head := (enter_eval count a e.1 i).mp
    (eval _ (retained_mem.mpr ⟨enter_used tailUsed hi,headKept⟩))
  have tail := (exit_eval count a e i).mp
    (eval _ (retained_mem.mpr ⟨exit_used eUsed hi,tailKept⟩))
  exact (neg_eval a e).mpr (head.elim Or.inl (fun h => Or.inr (tail.resolve_left (by rw [h]; decide))))

theorem projection_complete {count : Nat} {es : List Arc} {removed : List Key} {a : Nat → Bool}
    (names : ∀ e ∈ es, Public e.1 ∧ Public e.2)
    (satisfied : (projectedFrame count es removed).eval a = true) :
    (retained removed (expand count es)).eval (extend count removed a) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨used,kept⟩ := retained_mem.mp hr
  rcases expanded_clauses used with ⟨x,hx,i,hi,rfl⟩ | ⟨e,he,i,hi,rfl⟩
  · obtain ⟨e,he,eq⟩ := List.mem_map.mp (List.mem_dedup.mp hx)
    have visible : Public x := eq ▸ (names e he).1
    apply (enter_eval ..).mpr
    rw [extend_public visible,extend_gate removed a x i hi]
    cases a x <;> simp [kept]
  · apply (exit_eval ..).mpr
    rw [extend_public (names e he).2,extend_gate removed a e.1 i hi]
    by_cases head : enter count e.1 i ∈ removed
    · simp [head]
    · have live : e ∈ visibleEdges count es removed :=
        List.mem_filter.mpr ⟨he,intact_exact.mpr ⟨i,hi,head,kept⟩⟩
      have eval := (CNF.eval_eq_true_iff ..).mp satisfied _ (List.mem_map_of_mem live)
      simpa [head] using (neg_eval a e).mp eval

#print axioms intact_exact
#print axioms expanded_binary
#print axioms expand_count
#print axioms fewer_deletions_preserve_each_edge
#print axioms budget_preserves_frame
#print axioms cut_shared_tail
#print axioms projection_sound
#print axioms projection_complete

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection
