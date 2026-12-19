import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmLocalProjectionBarrier

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open Cslib.Logic.PL Iteration
set_option maxHeartbeats 4000000

private theorem support_decide {n : Nat} {S : Finset Nat} (inside : S⊆Finset.range (2*n)) :
    trueSupport n (fun v=>decide (v∈S))=S := by
  ext v
  simp only [trueSupport,Finset.mem_filter,decide_eq_true_eq]
  exact ⟨fun h=>h.2,fun h=>⟨inside h,h⟩⟩

noncomputable section
theorem distinct_overflows_not_same_clause {n : Nat} {S T : Finset Nat}
    (ms : S∈minimalTrueOverflows n) (mt : T∈minimalTrueOverflows n) (apart : S≠T)
    (c : Clause Nat) (sound : ∀ a : Nat→Bool, (trueSupport n a).card=n → c.eval a=true) :
    ¬(c.eval (fun v=>decide (v∈S))=false ∧ c.eval (fun v=>decide (v∈T))=false) := by
  obtain ⟨sIn,sSize⟩ := Finset.mem_powersetCard.mp ms
  obtain ⟨_,tSize⟩ := Finset.mem_powersetCard.mp mt
  intro ⟨badS,badT⟩
  have interSmall : (S∩T).card≤n := by
    have strict : S∩T⊂S := by
      refine lt_of_le_of_ne Finset.inter_subset_left ?_
      intro eq
      have sub : S⊆T := eq ▸ Finset.inter_subset_right
      exact apart (Finset.eq_of_subset_of_card_le sub (by omega))
    have less := Finset.card_lt_card strict
    omega
  have room : n-(S∩T).card≤(S\(S∩T)).card := by
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_left,sSize]
    omega
  obtain ⟨pad,padIn,padSize⟩ := Finset.exists_subset_card_eq room
  let U := (S∩T)∪pad
  have disjoint : Disjoint (S∩T) pad := by
    apply Finset.disjoint_left.mpr
    intro v hv hp
    exact (Finset.mem_sdiff.mp (padIn hp)).2 hv
  have size : U.card=n := by
    rw [Finset.card_union_of_disjoint disjoint,padSize]
    omega
  have sub : U⊆S := by
    intro v hv
    rcases Finset.mem_union.mp hv with h|h
    · exact (Finset.mem_inter.mp h).1
    · exact (Finset.mem_sdiff.mp (padIn h)).1
  let a : Nat→Bool := fun v=>decide (v∈U)
  have yes := sound a (by rw [show trueSupport n a=U from support_decide (sub.trans sIn),size])
  obtain ⟨l,mem,lit⟩ := (Clause.eval_eq_true_iff ..).mp yes
  cases sign : l.2
  · have uOut : l.1∉U := by simpa [Literal.eval,a,sign] using lit
    have sOn : l.1∈S := by
      by_contra missing
      have pass : c.eval (fun v=>decide (v∈S))=true :=
        (Clause.eval_eq_true_iff ..).mpr ⟨l,mem,by simp [sign,missing]⟩
      rw [badS] at pass
      contradiction
    have tOn : l.1∈T := by
      by_contra missing
      have pass : c.eval (fun v=>decide (v∈T))=true :=
        (Clause.eval_eq_true_iff ..).mpr ⟨l,mem,by simp [sign,missing]⟩
      rw [badT] at pass
      contradiction
    exact uOut (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨sOn,tOn⟩))
  · have uOn : l.1∈U := by simpa [Literal.eval,a,sign] using lit
    have pass : c.eval (fun v=>decide (v∈S))=true :=
      (Clause.eval_eq_true_iff ..).mpr ⟨l,mem,by simp [sign,sub uOn]⟩
    rw [badS] at pass
    contradiction

theorem half_balance_exact_cnf_count (n : Nat) (f : CNF Nat)
    (exactness : ∀ a : Nat→Bool, f.eval a=true↔(trueSupport n a).card=n) :
    (minimalTrueOverflows n).card≤f.length := by
  classical
  have rejected (S : Finset Nat) (h : S∈minimalTrueOverflows n) :
      ∃ c∈f,c.eval (fun v=>decide (v∈S))=false := by
    obtain ⟨inside,size⟩ := Finset.mem_powersetCard.mp h
    have bad : ¬f.eval (fun v=>decide (v∈S))=true := by
      rw [exactness,support_decide inside,size]
      omega
    by_contra none
    apply bad
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c cm
    cases eq : c.eval (fun v=>decide (v∈S)) with
    | true => rfl
    | false => exact False.elim (none ⟨c,cm,eq⟩)
  let pick (S : Finset Nat) := if h : S∈minimalTrueOverflows n then Classical.choose (rejected S h) else []
  have picked (S : Finset Nat) (h : S∈minimalTrueOverflows n) :
      pick S∈f ∧ (pick S).eval (fun v=>decide (v∈S))=false := by
    simpa [pick,h] using Classical.choose_spec (rejected S h)
  have count : (minimalTrueOverflows n).card≤f.toFinset.card := by
    apply Finset.card_le_card_of_injOn pick
    · intro S h
      exact List.mem_toFinset.mpr (picked S h).1
    · intro S ms T mt eq
      by_contra apart
      have sound : ∀ a : Nat→Bool,(trueSupport n a).card=n → (pick S).eval a=true :=
        fun a h=>(CNF.eval_eq_true_iff ..).mp ((exactness a).mpr h) _ (picked S ms).1
      exact distinct_overflows_not_same_clause ms mt apart (pick S) sound
        ⟨(picked S ms).2,eq ▸ (picked T mt).2⟩
  exact count.trans (List.toFinset_card_le f)

theorem half_balance_exact_cnf_exp (k : Nat) (f : CNF Nat)
    (exactness : ∀ a : Nat→Bool, f.eval a=true↔(trueSupport (k+1) a).card=k+1) :
    2^k≤f.length :=
  (half_balance_minimal_overflow_exponential k).trans (half_balance_exact_cnf_count _ f exactness)

#print axioms distinct_overflows_not_same_clause
#print axioms half_balance_exact_cnf_count
#print axioms half_balance_exact_cnf_exp

end
end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

