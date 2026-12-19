import ResidualAffinePhaseMaskGramAlternationImplicationCycle

/-! The next-to-last prefix of every ordering of a directed cycle already
has both sides spanning the full cube, while all clauses together are affine. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Implication.Cycle

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)

set_option maxHeartbeats 1600000

private def forceFailure (p q : Nat) (a : Assignment) : Assignment :=
  fun v => if v = p then true else if v = q then false else a v

private theorem clause_false {p q : Nat} {a : Assignment}
    (left : a p = true) (right : a q = false) :
    Clause.eval a [(p,false),(q,true)] = false := by
  simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,left,right]

private theorem false_if_clause_false {cs : CNF Nat} {c : Row} {a : Assignment}
    (used : c ∈ cs) (no : c.eval a = false) : cs.eval a = false := by
  apply Bool.eq_false_iff.mpr
  intro all
  exact Bool.false_ne_true (no.symm.trans ((CNF.eval_eq_true_iff ..).mp all c used))

private theorem force_fails {p q : Nat} {cs : CNF Nat} (different : p ≠ q)
    (used : [(p,false),(q,true)] ∈ cs) (a : Assignment) :
    cs.eval (forceFailure p q a) = false :=
  false_if_clause_false used (clause_false (by simp [forceFailure])
    (by simp [forceFailure,Ne.symm different]))

private theorem pair_can_vary {cs : CNF Nat} {p q v : Nat}
    (different : p ≠ q) (used : [(p,false),(q,true)] ∈ cs) (offP : v ≠ p) (offQ : v ≠ q) :
    ∃ x y : Assignment, cs.eval x = false ∧ cs.eval y = false ∧ x v ≠ y v ∧
      ∀ w, w ≠ v → x w = y w := by
  refine ⟨forceFailure p q (fun _ => false),forceFailure p q (fun w => w == v),
    force_fails different used _,force_fails different used _,?_,?_⟩
  · simp [forceFailure,offP,offQ]
  · intro w h
    simp [forceFailure,h]

theorem adjacent_complement_full_span {n p q r : Nat} {cs : CNF Nat}
    (hp : p < n) (hq : q < n) (pq : p ≠ q) (qr : q ≠ r) (pr : p ≠ r)
    (first : [(p,false),(q,true)] ∈ cs) (second : [(q,false),(r,true)] ∈ cs) :
    Spans [] (fun a => cs.eval a = false) := by
  apply single_bit_span (n := n)
  · intro a
    refine ⟨forceFailure p q a,force_fails pq first a,fun v out => ?_⟩
    have vp : v ≠ p := by omega
    have vq : v ≠ q := by omega
    simp [forceFailure,vp,vq]
  · intro v _
    by_cases isP : v = p
    · subst v
      exact pair_can_vary qr second pq pr
    · by_cases isQ : v = q
      · subst v
        let x : Assignment := fun w => w == p
        let y : Assignment := fun w => (w == p) || (w == q)
        refine ⟨x,y,false_if_clause_false first (clause_false ?_ ?_),
          false_if_clause_false second (clause_false ?_ ?_),?_,?_⟩
        · simp [x]
        · simp [x,Ne.symm pq]
        · simp [y]
        · simp [y,Ne.symm pr,Ne.symm qr]
        · simp [x,y,Ne.symm pq]
        · intro w off
          simp [x,y,off]
      · exact pair_can_vary pq first isP isQ

theorem next_distinct {n i : Nat} (size : 2 ≤ n) (iRange : i < n) : next n i ≠ i := by
  by_cases ok : i+1 < n
  · rw [next_nowrap ok]
    omega
  · rw [next_wrap (by omega : i+1 = n)]
    omega

theorem next_twice_distinct {n i : Nat} (size : 3 ≤ n) (iRange : i < n) :
    next n (next n i) ≠ i := by
  by_cases upper : i+1 < n
  · rw [next_nowrap upper]
    by_cases twice : i+1+1 < n
    · rw [next_nowrap twice]
      omega
    · rw [next_wrap (by omega : i+1+1 = n)]
      omega
  · rw [next_wrap (by omega : i+1 = n),next_nowrap (by omega : 0+1 < n)]
    omega

theorem every_order_has_blocked_prefix {n : Nat} (size : 3 ≤ n)
    {cs : CNF Nat} (order : cs.Perm (ring n)) :
    ¬ PrefixRepresentable (([] : Equations),cs) := by
  intro ready
  have len := order.length_eq.trans (ring_size n)
  cases cs using List.reverseRecOn with
  | nil => simp at len; omega
  | append_singleton taken last =>
    have short : taken.length < n := by
      simp at len
      omega
    have hasLast : last ∈ ring n := order.mem_iff.mp (by simp)
    obtain ⟨cut,mem,rfl⟩ := List.mem_map.mp hasLast
    have cutRange := List.mem_range.mp mem
    have kept (i : Nat) (inRange : i < n) (distinct : i ≠ cut) :
        edge n i ∈ taken := by
      have inside := order.mem_iff.mpr (edge_mem inRange)
      rcases List.mem_append.mp inside with good | last
      · exact good
      · exact (distinct (edge_injective n (List.mem_singleton.mp last))).elim
    let p := next n cut
    let q := next n p
    have hp : p < n := next_in_range cutRange
    have hq : q < n := next_in_range hp
    have first := kept p hp (next_distinct (by omega) cutRange)
    have second := kept q hq (next_twice_distinct size cutRange)
    have complement : Spans [] (fun a => CNF.eval a taken = false) :=
      adjacent_complement_full_span hp hq (Ne.symm (next_distinct (by omega) hp))
        (Ne.symm (next_distinct (by omega) hq)) (Ne.symm (next_twice_distinct size hp))
        first second
    have negative : Spans [] (fun a => ¬ CNF.eval a taken = true) :=
      fun F h => complement F fun a on no => h a on (Bool.eq_false_iff.mp no)
    have positive := proper_subsystem_full_span (cs := taken) (n := n)
      (fun c hc => order.mem_iff.mp (List.mem_append_left _ hc)) short
    have nonempty : taken ≠ [] := by
      intro h
      simp [h] at len
      omega
    obtain ⟨levels,rep⟩ := ready taken ⟨[edge n cut],rfl⟩ nonempty
    exact alternating_barrier (H := []) (⟨fun _ => false,by simp [AffineSystem.Holds]⟩)
      levels _ positive negative (fun a on => (rep a).trans (and_iff_right on))

theorem every_order_rank_one_fixed {n : Nat} (size : 3 ≤ n)
    {cs : CNF Nat} (order : cs.Perm (ring n)) :
    RankOneClosure.close (([] : Equations),cs) = (([] : Equations),cs) := by
  have fixed : RankOneClosure.step (([] : Equations),cs) = (([] : Equations),cs) := by
    apply (RankOneClosure.no_change_iff _).mpr
    intro c used
    cases h : RankOneClosure.inspect (([] : Equations),c) with
    | none => rfl
    | some e =>
      have affine (a : Assignment) : e.Holds a ↔ c.eval a = true :=
        RankOneClosure.inspect_exact h (by simp [AffineSystem.Holds])
      have trivial := proper_affine_consequences_trivial (cs := [c]) (F := [e]) (n := n)
        (fun d hd => (List.mem_singleton.mp hd).symm ▸ order.mem_iff.mp used)
        (by simp; omega) (fun a ha => by
          have eval : c.eval a = true := by simpa [CNF.eval_cons,CNF.eval_nil] using ha
          exact fun x mem => (List.mem_singleton.mp mem).symm ▸ (affine a).mpr eval)
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (order.mem_iff.mp used)
      let a : Assignment := fun v => v == i
      have no : (edge n i).eval a = false := clause_false (by simp [a])
        (by simp [a,next_distinct (by omega) (List.mem_range.mp hi)])
      have bad := (affine a).mp (trivial a e List.mem_cons_self)
      exact (Bool.false_ne_true (no.symm.trans bad)).elim
  unfold RankOneClosure.close
  rw [Function.iterate_fixed fixed]

theorem every_order_closed_refuses {n : Nat} (size : 3 ≤ n)
    {cs : CNF Nat} (order : cs.Perm (ring n)) :
    Closure.decide (([] : Equations),cs) = none := by
  cases h : Closure.decide (([] : Equations),cs) with
  | none => rfl
  | some answer =>
    have ready := (Closure.decide_iff (([] : Equations),cs)).mp ⟨answer,h⟩
    rw [every_order_rank_one_fixed size order] at ready
    exact (every_order_has_blocked_prefix size order ready).elim

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Implication.Cycle
