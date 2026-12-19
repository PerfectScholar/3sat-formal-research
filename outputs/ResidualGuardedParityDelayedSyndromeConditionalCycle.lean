import ResidualGuardedParityDelayedSyndromeLearningCycle
import ResidualGuardedParityDelayedSyndromeLearningMaskedCycle

/-! Both values of the shared switch are refuted by composing only two-factor consequences. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.MaskedCycle

open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineClauseLearning (pin)
open Cslib.Logic.PL Cslib.Complexity

private def readSide (a : Assignment) (s : Bool) : Assignment := fun v => a (master (tag s v))

private def edgeCondition (s : Bool) (n i : Nat) : Eqn :=
  ⟨[master (tag s (i+1)),master (tag s (dest n i))],phase n i⟩

private theorem edgeCondition_exact (s : Bool) (n i : Nat) (a : Assignment) :
    (edgeCondition s n i).Holds a ↔ (GuardCycle.edge n i).eval (readSide a s) = true := by
  rw [GuardCycle.edge_eval]
  by_cases next : i+1<n
  · simp only [edgeCondition,dest,phase,next,ite_true,AffineEquation.Holds,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,add_zero,readSide]
    cases a (master (tag s (i+1))) <;> cases a (master (tag s (i+2))) <;> decide
  · simp only [edgeCondition,dest,phase,next,ite_false,AffineEquation.Holds,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,add_zero,readSide]
    cases a (master (tag s (i+1))) <;> cases a (master (tag s 1)) <;> decide

private theorem renamed_lit (s : Bool) {c : Clause Nat} {l : Literal Nat} (hl : l ∈ c) :
    (tag s l.1,l.2) ∈ tagged s c :=
  List.mem_cons_of_mem _ (List.mem_map_of_mem hl)

private theorem edge_in_phase {n i : Nat} (hi : i<n) (s : Bool) :
    let p := encode (formula n)
    edgeCondition s n i ∈ Learning.close 2 (pin (master 0,s)::p.1) p.2 := by
  let p := encode (formula n)
  let H := pin (master 0,s)::p.1
  let c : Clause Nat := [(i+1,phase n i),(dest n i,true)]
  let d : Clause Nat := [(i+1,!phase n i),(dest n i,false)]
  have edge : GuardCycle.edge n i = [c,d] := edge_rows n i
  have inBare (r : Clause Nat) (hr : r ∈ [c,d]) : r ∈ GuardCycle.bare n :=
    List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,by rw [edge]; exact hr⟩
  have hc := tagged_mem (inBare c List.mem_cons_self) s
  have hd := tagged_mem (inBare d (by simp)) s
  obtain ⟨g,hg,first⟩ := clause_source (formula n) hc
  obtain ⟨h,hh,second⟩ := clause_source (formula n) hd
  have hint : Learning.learns 2 H p.2 (edgeCondition s n i) = true := by
    apply (Learning.learns_exact ..).mpr
    refine ⟨[g,h],rfl,?_,?_⟩
    · intro q hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl | rfl
      · exact hg
      · exact hh
    · intro a guard models
      have bit : a (master 0) = s := (AffineClauseVolume.pin_holds ..).mp (guard _ List.mem_cons_self)
      have base : p.1.Holds a := fun r hr => guard r (List.mem_cons_of_mem _ hr)
      have a1 : c.eval (readSide a s) = true :=
        ((tagged_eval s c (a ∘ master)).mp (first a base (models g List.mem_cons_self))).resolve_left
        (fun bad => bad bit)
      have a2 : d.eval (readSide a s) = true :=
        ((tagged_eval s d (a ∘ master)).mp (second a base (models h (by simp)))).resolve_left
        (fun bad => bad bit)
      apply (edgeCondition_exact s n i a).mpr
      rw [edge,CNF.eval_cons,CNF.eval_cons,CNF.eval_nil]
      simp only [a1,a2,Bool.true_and]
  have member (v : Nat) (b : Bool) (hl : (v,b) ∈ c) : master (tag s v) ∈ XORSAT.labels H := by
    obtain ⟨r,hr,used⟩ := XORSAT.mem_labels.mp (master_in_guard hc (renamed_lit s hl))
    exact XORSAT.mem_labels.mpr ⟨r,List.mem_cons_of_mem _ hr,used⟩
  have known : edgeCondition s n i ∈ Learning.pool H p.2 :=
    Learning.pair_in_pool (phase n i) (member (i+1) (phase n i) List.mem_cons_self)
      (member (dest n i) true (by simp [c]))
  apply Learning.learned 2 H p.2 known
  exact Learning.learns_mono (fun _ guard r hr => guard r (List.mem_append_left _ hr)) hint

theorem opposite_phases_denied {n : Nat} (enough : 3≤n) (s : Bool) :
    let p := encode (formula n)
    Conditional.denies 2 p.1 p.2 (pin (master 0,s)) = true := by
  let p := encode (formula n)
  apply (Conditional.denies_exact ..).mpr
  rintro ⟨a,model⟩
  apply GuardCycle.bare_unsat enough
  refine ⟨readSide a s,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro c hc
  obtain ⟨i,hi,inEdge⟩ := List.mem_flatMap.mp hc
  have line : (edgeCondition s n i).Holds a := model _
    (List.mem_append_right _ (edge_in_phase (List.mem_range.mp hi) s))
  exact (CNF.eval_eq_true_iff ..).mp ((edgeCondition_exact s n i a).mp line) c inEdge

theorem masked_conditional_rejects {n : Nat} (enough : 3≤n) :
    let p := encode (formula n)
    Conditional.probe 2 p.1 p.2 = some false := by
  let p := encode (formula n)
  let c : Clause Nat := [(1,false),(2,true)]
  have hc : c ∈ GuardCycle.bare n :=
    List.mem_flatMap.mpr ⟨0,List.mem_range.mpr (by omega),by simp [GuardCycle.edge,c,show 1<n by omega]⟩
  have hTagged := tagged_mem hc false
  have seen := master_in_guard hTagged (l := (0,true)) List.mem_cons_self
  exact Conditional.opposite_denials 2 p.1 p.2 (master 0) seen (opposite_phases_denied enough)

theorem masked_decided_at_input {n : Nat} (enough : 3≤n) :
    let f := formula n
    Learning.probe 2 (prepared f).1 (prepared f).2 = none ∧
      inputProbe (prepared f) = some false ∧ decideThree f = false := by
  let f := formula n
  have good : AffinePropagationBarrier.admissible f = true := by
    apply (AffinePropagationBarrier.admissible_iff _).mpr
    intro c hc
    rw [formula_width enough c hc]
    decide
  have old : Learning.probe 2 (prepared f).1 (prepared f).2 = none :=
    masked_prepared_unknown 2 n enough (by omega)
  have conditional : Conditional.probe 2 (prepared f).1 (prepared f).2 = some false := by
    simpa only [prepared,Barrier.prepare,ite_eq_left good] using masked_conditional_rejects enough
  have found : inputProbe (prepared f) = some false := by
    simp only [inputProbe,unaryProbe,old,conditional]
  exact ⟨old,found,decideThree_of_inputProbe f found⟩

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.MaskedCycle

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.MaskedCycle.masked_decided_at_input
