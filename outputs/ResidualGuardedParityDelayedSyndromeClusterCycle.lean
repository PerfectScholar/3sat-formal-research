import ResidualGuardedParityDelayedSyndromeClusters
import ResidualGuardedParityDelayedSyndromeCNFBlockNative
import ResidualGuardCycle

/-! Long equality paths with one disequality defeat every fixed cluster width. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock

open Cofactor (Assignment)
open AffineRows (Equations)
open AffineClauseLearning (pin)
open Cslib.Logic.PL Cslib.Complexity

theorem cluster_subformula (f : CNF Nat) (cs : Body) (sub : cs ⊆ (encode f).2) :
    ∃ g : CNF Nat, g ⊆ f ∧ g.length ≤ cs.length ∧ ∀ a : Assignment, g.eval a = true → Holds cs (lift a) := by
  induction cs with
  | nil => exact ⟨[],by simp,by simp,by simp [Holds]⟩
  | cons c cs ih =>
    obtain ⟨g,subset,length,lifts⟩ := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
    have head := sub List.mem_cons_self
    change c ∈ baseFactor f :: f.zipIdx.map clauseFactor at head
    rcases List.mem_cons.mp head with rfl | proper
    · refine ⟨g,subset,by simpa using length.step,fun a sat => (holds_cons ..).mpr ⟨?_,lifts a sat⟩⟩
      exact ⟨[],List.mem_cons_self,by simp [AffineSystem.Holds]⟩
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp proper
      refine ⟨p.1::g,fun _ h => (List.mem_cons.mp h).elim (· ▸ List.fst_mem_of_mem_zipIdx hp)
        (fun hs => subset hs),Nat.succ_le_succ length,?_⟩
      intro a sat
      have both : p.1.eval a = true ∧ g.eval a = true := by
        simpa only [CNF.eval_cons,Bool.and_eq_true] using sat
      obtain ⟨l,hl,bit⟩ := (Clause.eval_eq_true_iff ..).mp both.1
      exact (holds_cons ..).mpr ⟨(clauseFactor_exact ..).mpr ⟨l,hl,(lift_copy ..).trans bit⟩,lifts a both.2⟩

private def twoPins (i u w : Nat) (p q : Bool) : Factor :=
  clauseFactor ([(u,p),(w,q)],i)

private theorem twoPins_choices (i u w : Nat) (p q : Bool) :
    (twoPins i u w p q).2 = [[pin (copy i u,p)],[pin (copy i w,q)]] := rfl

private theorem not_implied_by_other {v w : Nat} (apart : v ≠ w) (p q : Bool) :
    AffineWidthTwo.implies ([pin (w,q)],pin (v,p)) = false := by
  apply Bool.eq_false_iff.mpr
  intro impl
  let a (x : Nat) := if x = v then !p else q
  have withRight : AffineSystem.Holds [pin (w,q)] a := by
    intro e he
    obtain rfl := List.mem_singleton.mp he
    exact (AffineClauseVolume.pin_holds ..).mpr (by simp [a,Ne.symm apart])
  have withLeft := (AffineClauseVolume.pin_holds ..).mp ((AffineWidthTwo.implies_exact ..).mp impl a withRight)
  cases p <;> simp [a] at withLeft

private theorem twoPins_common {i u w : Nat} {p q : Bool} (apart : u ≠ w) :
    Target.common (twoPins i u w p q) = [] := by
  have copiesApart : copy i u ≠ copy i w := fun eq => apart (SignatureImage.coordinate_inj eq).2
  unfold Target.common
  rw [twoPins_choices]
  simp [not_implied_by_other copiesApart p q,not_implied_by_other (Ne.symm copiesApart) q p]

private theorem bare_factors {n : Nat} (enough : 3 ≤ n) {c : Factor}
    (used : c ∈ (encode (GuardCycle.bare n)).2) :
    c = baseFactor (GuardCycle.bare n) ∨
      ∃ i u w p q, c = twoPins i u w p q ∧ u ≠ 0 ∧ w ≠ 0 ∧ u ≠ w := by
  rcases List.mem_cons.mp used with base | clause
  · exact Or.inl base
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp clause
    obtain ⟨u,w,p,q,form,un,wn,apart⟩ := GuardCycle.bare_row enough (List.fst_mem_of_mem_zipIdx hr)
    rcases r with ⟨c,i⟩
    change c = [(u,p),(w,q)] at form
    subst c
    exact Or.inr ⟨i,u,w,p,q,rfl,un,wn,apart⟩

private theorem bare_context {n : Nat} (enough : 3 ≤ n) :
    Target.context (encode (GuardCycle.bare n)).1 (encode (GuardCycle.bare n)).2 = (encode (GuardCycle.bare n)).1 := by
  have commonNil : (encode (GuardCycle.bare n)).2.flatMap Target.common = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e he
    obtain ⟨g,hg,inCommon⟩ := List.mem_flatMap.mp he
    rcases bare_factors enough hg with rfl | ⟨i,u,w,p,q,rfl,_,_,apart⟩
    · simp [Target.common,baseFactor] at inCommon
    · simp [twoPins_common apart] at inCommon
  simp [Target.context,commonNil]

theorem cycle_prune_fixed (k n : Nat) (enough : 3 ≤ n) (bounded : k < n) :
    Clusters.prune k (encode (GuardCycle.bare n)).1 (encode (GuardCycle.bare n)).2 = (encode (GuardCycle.bare n)).2 := by
  let f := GuardCycle.bare n
  apply Clusters.prune_fixed_of_supported
  intro g hg F hF
  rw [bare_context enough]
  apply (Clusters.supported_exact ..).mpr
  intro cs len sub
  obtain ⟨todo,inCycle,small,lifts⟩ := cluster_subformula f cs sub
  have short : todo.length < n := by omega
  have extended (v : Nat) (bit : Bool) (pos : v ≠ 0) :
      ∃ a, a v = bit ∧ (encode f).1.Holds (lift a) ∧ Holds cs (lift a) := by
    obtain ⟨a,pinTrue,sat⟩ := GuardCycle.bare_small_pinned pos bit inCycle short
    exact ⟨a,pinTrue,lift_guard f a,lifts a sat⟩
  have picked (i v : Nat) (bit : Bool) (pos : v ≠ 0) :
      ∃ a, (encode f).1.Holds a ∧ AffineSystem.Holds [pin (copy i v,bit)] a ∧ Holds cs a := by
    obtain ⟨a,value,guard,model⟩ := extended v bit pos
    refine ⟨lift a,guard,?_,model⟩
    intro e he
    obtain rfl := List.mem_singleton.mp he
    exact (AffineClauseVolume.pin_holds ..).mpr ((lift_copy ..).trans value)
  rcases bare_factors enough hg with rfl | ⟨i,u,w,p,q,rfl,un,wn,_⟩
  · obtain rfl : F = [] := List.mem_singleton.mp hF
    obtain ⟨a,_,guard,model⟩ := extended 1 false (by decide)
    exact ⟨lift a,guard,by simp [AffineSystem.Holds],model⟩
  · rw [twoPins_choices] at hF
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hF
    rcases hF with rfl | rfl
    · exact picked i u p un
    · exact picked i w q wn

private theorem bare_probe_none {n : Nat} (enough : 3 ≤ n) :
    Target.probe (encode (GuardCycle.bare n)).1 (encode (GuardCycle.bare n)).2 = none := by
  let f := GuardCycle.bare n
  unfold Target.probe
  rw [bare_context enough]
  have live : XORSAT.solve (encode f).1 = true := (XORSAT.solve_eq_true_iff _).mpr ⟨_,lift_guard f (fun _ => false)⟩
  have every : ((encode f).2.any fun g => g.2.isEmpty) = false := by
    apply Bool.eq_false_iff.mpr
    intro dead
    obtain ⟨g,hg,empty⟩ := List.any_eq_true.mp dead
    rcases bare_factors enough hg with rfl | ⟨i,u,w,p,q,rfl,_,_,_⟩
    · cases empty
    · simp [twoPins_choices] at empty
  have missing : ((encode f).2.all fun g => g.2.any (Parallels.entails (encode f).1)) = false := by
    apply Bool.eq_false_iff.mpr
    intro all
    let clause : Clause Nat := [(1,false),(2,true)]
    have hc : clause ∈ f := by
      apply List.mem_flatMap.mpr
      exact ⟨0,List.mem_range.mpr (by omega),by simp [GuardCycle.edge,clause,show 1<n by omega]⟩
    obtain ⟨i,hi,seen⟩ := List.mem_iff_getElem.mp hc
    have pair : (clause,i) ∈ f.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr
      (by rw [List.getElem?_eq_getElem hi,seen])
    have inside : twoPins i 1 2 false true ∈ (encode f).2 := List.mem_cons_of_mem _ (List.mem_map_of_mem pair)
    obtain ⟨F,hF,impl⟩ := List.any_eq_true.mp (List.all_eq_true.mp all _ inside)
    have absent (v : Nat) (b : Bool) : ¬ Parallels.entails (encode f).1 [pin (copy i v,b)] = true := by
      intro h
      let a : Assignment := fun _ => !b
      have row := (Parallels.entails_exact ..).mp h (lift a) (lift_guard f a) _ List.mem_cons_self
      have eq := (AffineClauseVolume.pin_holds ..).mp row
      rw [lift_copy] at eq
      cases b <;> cases eq
    rw [twoPins_choices] at hF
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hF
    rcases hF with rfl | rfl
    · exact absent 1 false impl
    · exact absent 2 true impl
  change (if !(XORSAT.solve (encode f).1) || (encode f).2.any (fun g => g.2.isEmpty) then some false
    else if (encode f).2.all (fun g => g.2.any (Parallels.entails (encode f).1)) then some true else none) = none
  rw [live,every,missing]
  rfl

theorem cycle_probe_none (k n : Nat) (enough : 3 ≤ n) (bounded : k < n) :
    Clusters.probe k (encode (GuardCycle.bare n)).1 (encode (GuardCycle.bare n)).2 = none := by
  unfold Clusters.probe
  rw [Clusters.close_eq_self _ _ _ (cycle_prune_fixed k n enough bounded)]
  exact bare_probe_none enough

theorem cycle_cluster_bound (k n : Nat) (enough : 3 ≤ n) :
    ¬ (GuardCycle.bare n).Satisfiable ∧
    (∀ c ∈ GuardCycle.bare n, c.length = 2) ∧
    (Clusters.probe k (encode (GuardCycle.bare n)).1 (encode (GuardCycle.bare n)).2 ≠ none → n ≤ k) := by
  refine ⟨GuardCycle.bare_unsat enough,?_,?_⟩
  · intro c hc
    obtain ⟨_,_,_,_,rfl,_,_,_⟩ := GuardCycle.bare_row enough hc
    rfl
  · intro found
    exact Nat.le_of_not_gt (fun small => found (cycle_probe_none k n enough small))

theorem cycle_pack_bound (k n : Nat) (enough : 3 ≤ n)
    (found : Clusters.probe k (encode (GuardCycle.bare n)).1 (encode (GuardCycle.bare n)).2 ≠ none) :
    (2*n+1)^n ≤ (Clusters.packs k (encode (GuardCycle.bare n)).2).length := by
  have count : (encode (GuardCycle.bare n)).2.length = 2*n+1 := by
    simp [encode,GuardCycle.bare_length]
  rw [Clusters.packs_length,count]
  exact Nat.pow_le_pow_right (by omega) ((cycle_cluster_bound k n enough).2.2 found)

theorem cycle_prepared_probe_none (k n : Nat) (enough : 3 ≤ n) (bounded : k < n) :
    Clusters.probe k (prepared (GuardCycle.bare n)).1 (prepared (GuardCycle.bare n)).2 = none := by
  have admissible : AffinePropagationBarrier.admissible (GuardCycle.bare n) = true := by
    apply (AffinePropagationBarrier.admissible_iff _).mpr
    intro c hc
    rw [(cycle_cluster_bound k n enough).2.1 c hc]
    decide
  simpa only [prepared,Barrier.prepare,ite_eq_left admissible] using cycle_probe_none k n enough bounded

theorem cycle_probe_full (n : Nat) (enough : 3 ≤ n) :
    Clusters.probe (2*n+1) (encode (GuardCycle.bare n)).1 (encode (GuardCycle.bare n)).2 = some false := by
  let f := GuardCycle.bare n
  have count : (encode f).2.length = 2*n+1 := by simp [f,encode,GuardCycle.bare_length]
  rw [← count]
  apply Clusters.probe_full_refutes
  · simp [encode]
  · rintro ⟨a,guard,body⟩
    exact GuardCycle.bare_unsat enough ((encode_exact f).mp ⟨a,body,guard⟩)

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.cycle_cluster_bound
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.cycle_pack_bound
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.cycle_prepared_probe_none
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.cycle_probe_full
