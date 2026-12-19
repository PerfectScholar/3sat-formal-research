import ResidualGuardedParityDelayedSyndromeLearning
import ResidualGuardedParityDelayedSyndromeClusterCycle

/-! Retaining two-factor affine consequences detects the bare-cycle contradiction at every length. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)

theorem clause_source (f : CNF Nat) {c : Clause Nat} (hc : c ∈ f) :
    ∃ g ∈ (encode f).2, ∀ a : Assignment, (encode f).1.Holds a → Local g a →
      c.eval (a ∘ master) = true := by
  obtain ⟨i,hi,entry⟩ := List.mem_iff_getElem.mp hc
  have indexed : (c,i) ∈ f.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr
    (by rw [List.getElem?_eq_getElem hi,entry])
  refine ⟨clauseFactor (c,i),List.mem_cons_of_mem _ (List.mem_map_of_mem indexed),?_⟩
  intro a guard model
  obtain ⟨l,hl,pin⟩ := (clauseFactor_exact ..).mp model
  have row : link i l.1 ∈ (encode f).1 := List.mem_flatMap.mpr
    ⟨(c,i),indexed,List.mem_map_of_mem hl⟩
  exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,((link_exact ..).mp (guard _ row)).trans pin⟩

theorem master_in_guard {f : CNF Nat} {c : Clause Nat} (hc : c ∈ f) {l : Literal Nat} (hl : l ∈ c) :
    master l.1 ∈ XORSAT.labels (encode f).1 := by
  obtain ⟨i,hi,entry⟩ := List.mem_iff_getElem.mp hc
  have indexed : (c,i) ∈ f.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr
    (by rw [List.getElem?_eq_getElem hi,entry])
  exact XORSAT.mem_labels.mpr ⟨link i l.1,List.mem_flatMap.mpr ⟨(c,i),indexed,List.mem_map_of_mem hl⟩,
    List.mem_cons_self⟩

def dest (n i : Nat) := if i+1<n then i+2 else 1

def phase (n i : Nat) : Bool := if i+1<n then false else true

private def edgeRow (n i : Nat) : Eqn := ⟨[master (i+1),master (dest n i)],phase n i⟩

theorem edge_rows (n i : Nat) : GuardCycle.edge n i =
    [[(i+1,phase n i),(dest n i,true)],[(i+1,!phase n i),(dest n i,false)]] := by
  by_cases next : i+1<n <;> simp [GuardCycle.edge,dest,phase,next]

private theorem edge_row_exact (n i : Nat) (a : Assignment) :
    (edgeRow n i).Holds a ↔ (GuardCycle.edge n i).eval (a ∘ master) = true := by
  rw [GuardCycle.edge_eval]
  by_cases next : i+1<n
  · simp only [edgeRow,dest,phase,next,ite_true,AffineEquation.Holds,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,add_zero,Function.comp_apply]
    cases a (master (i+1)) <;> cases a (master (i+2)) <;> decide
  · simp only [edgeRow,dest,phase,next,ite_false,AffineEquation.Holds,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,add_zero,Function.comp_apply]
    cases a (master (i+1)) <;> cases a (master 1) <;> decide

private theorem edge_learned {n i : Nat} (hi : i<n) :
    let p := encode (GuardCycle.bare n)
    edgeRow n i ∈ Learning.close 2 p.1 p.2 := by
  let f := GuardCycle.bare n
  let p := encode f
  let c : Clause Nat := [(i+1,phase n i),(dest n i,true)]
  let d : Clause Nat := [(i+1,!phase n i),(dest n i,false)]
  have edge : GuardCycle.edge n i = [c,d] := edge_rows n i
  have hc : c ∈ f := List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,by rw [edge]; exact List.mem_cons_self⟩
  have hd : d ∈ f := List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,by rw [edge]; simp⟩
  obtain ⟨g,hg,first⟩ := clause_source f hc
  obtain ⟨h,hh,second⟩ := clause_source f hd
  have hint : Learning.learns 2 p.1 p.2 (edgeRow n i) = true := by
    apply (Learning.learns_exact ..).mpr
    refine ⟨[g,h],rfl,?_,?_⟩
    · intro q hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl | rfl
      · exact hg
      · exact hh
    · intro a guard models
      apply (edge_row_exact n i a).mpr
      rw [edge,CNF.eval_cons,CNF.eval_cons,CNF.eval_nil]
      simp [first a guard (models g List.mem_cons_self),second a guard (models h (by simp))]
  have known : edgeRow n i ∈ Learning.pool p.1 p.2 :=
    Learning.pair_in_pool (phase n i)
      (master_in_guard hc (l := (i+1,phase n i)) List.mem_cons_self)
      (master_in_guard hc (l := (dest n i,true)) (by simp [c]))
  apply Learning.learned 2 p.1 p.2 known
  exact Learning.learns_mono (fun a guard e he => guard e (List.mem_append_left _ he)) hint

theorem cycle_learning_rejects {n : Nat} (enough : 3 ≤ n) :
    let p := encode (GuardCycle.bare n)
    Learning.probe 2 p.1 p.2 = some false := by
  let p := encode (GuardCycle.bare n)
  have noGuard : ¬ ∃ a : Assignment, (Learning.guard 2 p.1 p.2).Holds a := by
    rintro ⟨a,model⟩
    apply GuardCycle.bare_unsat enough
    refine ⟨a ∘ master,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro c hc
    obtain ⟨i,hi,inEdge⟩ := List.mem_flatMap.mp hc
    have line : (edgeRow n i).Holds a := model _ (List.mem_append_right _ (edge_learned (List.mem_range.mp hi)))
    exact (CNF.eval_eq_true_iff ..).mp ((edge_row_exact n i a).mp line) c inEdge
  have dead : XORSAT.solve (Target.context (Learning.guard 2 p.1 p.2) p.2) = false := by
    apply Bool.eq_false_iff.mpr
    intro live
    obtain ⟨a,model⟩ := (XORSAT.solve_eq_true_iff ..).mp live
    exact noGuard ⟨a,fun e he => model e (List.mem_append_left _ he)⟩
  change Target.probe (Learning.guard 2 p.1 p.2) p.2 = some false
  simp only [Target.probe,dead,Bool.not_false,Bool.true_or,ite_true]

theorem cycle_learning_improves {n : Nat} (enough : 3 ≤ n) :
    let p := encode (GuardCycle.bare n)
    Clusters.probe 2 p.1 p.2 = none ∧ Learning.probe 2 p.1 p.2 = some false :=
  ⟨cycle_probe_none 2 n enough (by omega),cycle_learning_rejects enough⟩

theorem cycle_decided_at_input {n : Nat} (enough : 3 ≤ n) :
    let f := GuardCycle.bare n
    Learning.probe 2 (prepared f).1 (prepared f).2 = some false ∧ decideThree f = false := by
  let f := GuardCycle.bare n
  have admissible : AffinePropagationBarrier.admissible f = true := by
    apply (AffinePropagationBarrier.admissible_iff _).mpr
    intro c hc
    rw [(cycle_cluster_bound 2 n enough).2.1 c hc]
    decide
  have found : Learning.probe 2 (prepared f).1 (prepared f).2 = some false := by
    simpa only [prepared,Barrier.prepare,ite_eq_left admissible] using cycle_learning_rejects enough
  exact ⟨found,decideThree_of_probe f found⟩

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.cycle_learning_improves
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.cycle_decided_at_input
