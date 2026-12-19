import ResidualPhaseRelativeBorderPortChainExchangeInterface
import CslibFrontier.Computability.PolyTime.CSP.Edge.Solver.Guard

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Interface

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.BitString
open Cslib.Complexity.CSP.EdgeSolver (checkConstraint checkConstraint_sound)
open ParityLift (constantThree)

def publicPorts : Fin 3 ↪ Nat := ⟨Fin.val,Fin.val_injective⟩

def equalityLink (v w : Nat) : Constraint Table Nat :=
  ⟨⟨2,[[false,false],[true,true]]⟩,[v,w]⟩

theorem equalityLink_exchange (v w : Nat) : IsDeltaMatroid (Allowed (equalityLink v w)) := by
  have checked : checkConstraint (equalityLink 0 1)=true := by decide
  exact (checkConstraint_sound (equalityLink v w) checked).isDeltaMatroid

private theorem equalityLink_eval (v w : Nat) (a : Nat → Bool) :
    (equalityLink v w).eval Table.sem a=true ↔ a v=a w := by
  cases first : a v <;> cases second : a w <;>
    simp [equalityLink,Constraint.eval,Table.sem,first,second]

def chain : Instance := [equalityLink 0 1,equalityLink 1 2]

def star : Instance := [equalityLink 0 3,equalityLink 1 3,equalityLink 2 3]

private theorem constantThree_iff (x : Fin 3 → Bool) :
    x∈constantThree ↔ ∀ i, x i=x 0 := by
  simp only [constantThree,Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro (rfl | rfl) <;> simp
  · intro all
    cases h : x 0
    · exact Or.inl (funext fun i => (all i).trans h)
    · exact Or.inr (funext fun i => (all i).trans h)

theorem chain_boundary : Boundary chain publicPorts=constantThree := by
  ext x
  rw [constantThree_iff]
  constructor
  · rintro ⟨a,model,pins⟩ i
    have eq : a 0=a 1 ∧ a 1=a 2 := by
      simpa [chain,CSP.eval,equalityLink_eval] using model
    rw [← pins i,← pins 0]
    fin_cases i
    · rfl
    · exact eq.1.symm
    · exact eq.2.symm.trans eq.1.symm
  · intro same
    exact ⟨fun _ => x 0,by simp [chain,CSP.eval,equalityLink_eval],fun i => (same i).symm⟩

theorem chain_local_exchange : ∀ c∈chain, IsDeltaMatroid (Allowed c) := by
  intro c hc
  simp only [chain,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl <;> exact equalityLink_exchange _ _

theorem chain_uses (v : Nat) :
    chain.vars.count v = if v=1 then 2 else if v=0 ∨ v=2 then 1 else 0 := by
  change ([0,1,1,2] : List Nat).count v=_
  by_cases hv : v=0 <;> by_cases hv' : v=1 <;> by_cases hv'' : v=2 <;>
    simp_all [eq_comm]

theorem star_boundary : Boundary star publicPorts=constantThree := by
  ext x
  rw [constantThree_iff]
  constructor
  · rintro ⟨a,model,pins⟩ i
    have eq : (a 0=a 3 ∧ a 1=a 3) ∧ a 2=a 3 := by
      simpa [star,CSP.eval,equalityLink_eval,and_assoc] using model
    rw [← pins i,← pins 0]
    fin_cases i
    · rfl
    · exact eq.1.2.trans eq.1.1.symm
    · exact eq.2.trans eq.1.1.symm
  · intro same
    exact ⟨fun _ => x 0,by simp [star,CSP.eval,equalityLink_eval],fun i => (same i).symm⟩

theorem star_local_exchange : ∀ c∈star, IsDeltaMatroid (Allowed c) := by
  intro c hc
  simp only [star,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl <;> exact equalityLink_exchange _ _

theorem star_uses : star.vars.count 3=3 ∧ ∀ i : Fin 3,star.vars.count (publicPorts i)=1 := by
  refine ⟨by decide,fun i => ?_⟩
  fin_cases i <;> decide

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Interface
