import ResidualPhaseRelativeBorderNeutralPivotRun
import ResidualPhaseRelativeBorderClauseRefutationUniform

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.NeutralPivot

open Cslib.Logic.PL Cslib.Complexity

def looseRow (i : Nat) (b : Bool) : Clause Nat := [(2*i,b),(2*i+1,b),(2*i+2,b)]

def looseChain (n : Nat) : CNF Nat := (List.range n).flatMap fun i => [looseRow i true,looseRow i false]

theorem looseChain_row_count (n : Nat) : (looseChain n).length=2*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold looseChain
    rw [List.range_succ,List.flatMap_append,List.length_append]
    change (looseChain n).length+2=2*(n+1)
    omega

private theorem mem_chain {n : Nat} {r : Clause Nat} :
    r∈looseChain n ↔ ∃ i<n, ∃ b, r=looseRow i b := by
  simp only [looseChain,List.mem_flatMap,List.mem_range,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨i,hi,eq | eq⟩
    · exact ⟨i,hi,true,eq⟩
    · exact ⟨i,hi,false,eq⟩
  · rintro ⟨i,hi,b,rfl⟩
    exact ⟨i,hi,by cases b <;> simp⟩

theorem looseChain_uniform (n : Nat) : ConsequenceClosure.UniformTernary (looseChain n) := by
  intro r hr
  obtain ⟨i,_,b,rfl⟩ := mem_chain.mp hr
  refine ⟨rfl,by simp [looseRow],b,?_⟩
  intro l hl
  simp only [looseRow,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl <;> rfl

private theorem odd_occurs_only_in_pair {i j : Nat} {b c : Bool} (used : (2*j+1,b)∈looseRow i c) :
    j=i ∧ b=c := by
  simp only [looseRow,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at used
  rcases used with ⟨names,sign⟩ | ⟨names,sign⟩ | ⟨names,sign⟩
  · omega
  · exact ⟨by omega,sign⟩
  · omega

theorem odd_neutral (n j : Nat) : neutral (looseChain n) (2*j+1)=true := by
  apply neutral_iff.mpr
  intro r hr positive q hq negative
  obtain ⟨i,_,b,rfl⟩ := mem_chain.mp hr
  obtain ⟨k,_,c,rfl⟩ := mem_chain.mp hq
  obtain ⟨sameI,signB⟩ := odd_occurs_only_in_pair (only_iff.mp positive).1
  obtain ⟨sameK,signC⟩ := odd_occurs_only_in_pair (only_iff.mp negative).1
  subst i k b c
  exact clash_iff.mpr ⟨(2*j,true),List.mem_cons_self,by omega,List.mem_cons_self⟩

theorem looseChain_empty_after_sweep (n : Nat) : sweep (looseChain n)=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro r used
  obtain ⟨inChain,off⟩ := TwoTerminal.mem_outside.mp used
  obtain ⟨i,hi,b,rfl⟩ := mem_chain.mp inChain
  have name : (2*i+1,b)∈looseRow i b := by simp [looseRow]
  have active : 2*i+1∈(looseChain n).distinctVars :=
    CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨_,mem_chain.mpr ⟨i,hi,b,rfl⟩,b,name⟩)
  exact off (2*i+1,b) name (List.mem_filter.mpr ⟨active,odd_neutral n i⟩)

theorem looseChain_previous_front_fixed (n : Nat) :
    ClauseRefutation.sweep (looseChain n)=looseChain n ∧ ForcedBatch.restrict (looseChain n)=looseChain n ∧
    Learn.step (looseChain n)=looseChain n :=
  ClauseRefutation.uniform_front_fixed (looseChain_uniform n)

theorem looseChain_step (n : Nat) : step (looseChain n)=[] := by
  cases n with
  | zero => rfl
  | succ n =>
    have nonempty : looseChain (n+1)≠[] := by
      intro no
      have hit : looseRow 0 true∈looseChain (n+1) := mem_chain.mpr ⟨0,by omega,true,rfl⟩
      rw [no] at hit
      contradiction
    simp only [step,looseChain_empty_after_sweep,Ne.symm nonempty,ite_false]

theorem looseChain_solved (n : Nat) : solve (looseChain n)=some true := by
  cases n with
  | zero => rfl
  | succ n =>
    let f := looseChain (n+1)
    have moved : step f=[] := looseChain_step _
    have notEqual : step f≠f := by
      rw [moved]
      intro no
      have hit : looseRow 0 true∈f := mem_chain.mpr ⟨0,by omega,true,rfl⟩
      rw [← no] at hit
      contradiction
    have rank := step_descends notEqual
    have positive : 0<Learn.rank f := Nat.zero_lt_of_lt rank
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
    have final : run f=[] := by
      rw [run,hk,Function.iterate_succ_apply,moved,Function.iterate_fixed (show step []=[] from rfl)]
    change (HullSplit.solve (run f)).orElse (fun _ => Pool.solve (run f))=some true
    rw [final]
    rfl

end CanonicalResidual.ProjectionWidth.RelativeBorder.NeutralPivot
