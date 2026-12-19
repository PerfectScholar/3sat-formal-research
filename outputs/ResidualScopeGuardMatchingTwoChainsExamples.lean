import ResidualScopeGuardMatchingTwoChains
import ResidualScopeGuardMatchingQuotientRecovery
import ResidualScopeGuardMatchingQuotientOriginalExamples

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMatchingTwoChains

open Cslib.Logic.PL

theorem encoded_solved {f : CNF Nat} (width : f.IsExactThreeDistinct) :
    solve (GuardAnchorChoice.encode f) = some true := by
  obtain ⟨p,made,_⟩ := Option.map_eq_some_iff.mp (GuardMatchingQuotient.encoded_recovery width)
  obtain ⟨b,answer⟩ := Option.isSome_iff_exists.mp (matching_admitted (p := p) made)
  have sat : (GuardAnchorChoice.encode f).Satisfiable := by
    have allTrue (r : Clause Nat) (hr : r ∈ f) : Clause.eval (fun _ => true) (r.map GuardAnchorChoice.token) = true := by
      obtain ⟨a,b,c,rfl,_,_,_⟩ := Clause.isExactThreeDistinct_iff.mp (width r hr)
      rfl
    refine ⟨fun _ => true,?_⟩
    simp only [GuardAnchorChoice.encode,CNF.eval_append,Bool.and_eq_true,CNF.eval_map_eq_true_iff]
    exact ⟨(GuardAnchorChoice.background_exact _ _).mpr (fun _ _ _ _ _ _ _ _ => rfl),allTrue⟩
  exact ((solve_exact answer).mpr sat) ▸ answer

private theorem unconstrained_precedes {l r : GuardAnchorChain.Lit} (h : GuardAnchorOrder.Precedes [] l r) :
    l.1 = r.1 := by
  by_contra neq
  let a (v : Nat) := if v = l.1 then l.2 else !r.2
  have source : l.eval a = true := by simp [a,Literal.eval]
  have target := beq_iff_eq.mp (h a rfl source)
  have impossible : (!r.2) = r.2 := by simpa only [a,ite_eq_right (Ne.symm neq)] using target
  cases bit : r.2 <;> simp [bit] at impossible

private theorem unique_unconstrained {chain : Clause Nat}
    (valid : ∀ a : Nat → Bool, CNF.eval a [] = true → (GuardAnchorChain.links chain).eval a = true)
    {u v : Nat} (hu : u ∈ chain.map Prod.fst) (hv : v ∈ chain.map Prod.fst) : u = v := by
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hu
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hv
  exact (GuardAnchorOrder.comparable_of_mem ((GuardAnchorOrder.chain_exact [] chain).mp valid) hl hr).elim
    unconstrained_precedes (fun backwards => (unconstrained_precedes backwards).symm)

theorem independent_declines {f : CNF Nat} (h : GuardFactor.frame f = []) {u v w : Nat}
    (hu : u ∈ f.distinctVars) (hv : v ∈ f.distinctVars) (hw : w ∈ f.distinctVars)
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) : solve f = none := by
  let cs := sides (pools f)
  have no : check (f,cs) = false := Bool.eq_false_iff.mpr fun accepted => by
    have evidence := (check_exact (f,cs)).mp accepted
    change ∀ a, (GuardFactor.frame f).eval a = true → _ at evidence
    rw [h] at evidence
    have one := fun a ha => (evidence a ha).1
    have two := fun a ha => (evidence a ha).2
    rcases sides_cover (pools f) hu with ul | ur <;>
      rcases sides_cover (pools f) hv with vl | vr <;>
      rcases sides_cover (pools f) hw with wl | wr <;>
      first
      | exact uv (unique_unconstrained one ul vl)
      | exact uv (unique_unconstrained two ur vr)
      | exact uw (unique_unconstrained one ul wl)
      | exact uw (unique_unconstrained two ur wr)
      | exact vw (unique_unconstrained one vl wl)
      | exact vw (unique_unconstrained two vr wr)
  change finish (f,cs) = none
  simp [finish,no]

theorem unframed_exact_three_declines {f : CNF Nat} (width : f.IsExactThreeDistinct) (live : f ≠ []) :
    solve f = none := by
  obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil f live
  have empty : GuardFactor.frame f = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro c used
    obtain ⟨hc,short⟩ := List.mem_filter.mp used
    simp [GuardFactor.short,(width c hc).1] at short
  obtain ⟨a,b,c,rfl,ab,ac,bc⟩ := Clause.isExactThreeDistinct_iff.mp (width r hr)
  have inScope (l : GuardAnchorChain.Lit) (used : l ∈ [a,b,c]) : l.1 ∈ f.distinctVars :=
    CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨[a,b,c],hr,l.2,used⟩)
  exact independent_declines empty (inScope a (by simp)) (inScope b (by simp)) (inScope c (by simp)) ab ac bc

namespace Examples

open GuardMatchingQuotient.Examples (covered coveredUnsat noCover)

theorem decides_over_shared_cover_outcomes :
    solve covered = some true ∧ solve coveredUnsat = some false ∧ solve noCover = some true := by
  decide +kernel

def nonmatching : CNF Nat := [[(0,true),(1,true),(2,true)],[(1,false),(2,true)]]

theorem overlapping_exclusions_still_decided :
    GuardMatchingQuotient.planFormula nonmatching = none ∧ solve nonmatching = some true := by
  decide +kernel

end Examples

end CanonicalResidual.PinSummary.ExteriorScope.GuardMatchingTwoChains
