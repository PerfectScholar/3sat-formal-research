import ResidualCyclicWindowScheduleAnchorsStructure
import ResidualCyclicWindowAnchorHeadCollapse
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.ScheduleAnchors

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Filter (atTop eventually_ge_atTop)
open BalancedSplit.Schedule (wireExecute wireExecute_agrees execute_agrees)
open ScheduleSignedNAE (windowFirst projectedOrder)
open SchedulePadding (cleaned)
open CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier
  (decideWithPolyBudget decideWithPolyBudget_free_declines polyBudget polyBudget_poly)

attribute [local irreducible] ComputableInPolyTime
set_option maxHeartbeats 6500000

private abbrev U := encUnary
private abbrev N := encNat
private abbrev B := encBool
private abbrev C := encCNF
private abbrev R := encClause N

private theorem row_poly (flip b : Bool) : ComputableInPolyTime (row flip b) N R :=
  cons' (const (0,b)) (cons' (const (1,b)) (cons' (id'.prod (const (b != flip))) (const [])))

private theorem pair_poly (flip : Bool) : ComputableInPolyTime (pair flip) N C :=
  cons' (row_poly flip true) (cons' (row_poly flip false) (const []))

private theorem sweep_poly (flip : Bool) : ComputableInPolyTime (sweep flip) U C := by
  let x := unary_to_binary.comp (unary_add' (snd U U) (const 2))
  exact flatMapWithInput (f := fun (_ : Nat) i => pair flip (i+2)) range ((pair_poly flip).comp x)

private theorem family_poly : ComputableInPolyTime family U C :=
  listAppend' (sweep_poly false) (sweep_poly true)

private theorem polynomial_cap (d : Nat) :
    Cslib.PolynomiallyBounded (fun k => polyBudget d (wireQuotient (input k))) := by
  have code : ComputableInPolyTime input U encCopyQuery := presentCopies_poly.comp family_poly
  have size := ((polyBudget_poly d).comp (wireQuotient_poly.comp code)).polyBounded
  have unarySize : (fun n : Nat => (U n).length) = id := by
    funext n
    simp only [encUnary_apply,List.length_replicate,id_eq]
  rw [unarySize] at size
  exact size.polynomiallyBounded

theorem quotient_frontier_declines {d k : Nat} (enough : 2≤k)
    (cap : polyBudget d (wireQuotient (input k)) < 2^k) :
    decideWithPolyBudget d (wireQuotient (input k)) = none := by
  let ρ := copyLabel (family k)
  let l := (sweep false k).relabel ρ
  let r := (sweep true k).relabel ρ
  have whole : wireQuotient (input k) = l ++ r := by
    rw [input,copy_quotient_relabel]
    simp [family,CNF.relabel,l,r,ρ]
  have nonempty : l ≠ [] := by
    intro h
    have used : (row false true 2).relabel ρ ∈ l :=
      List.mem_map_of_mem (row_mem_sweep (k := k) (i := 0) (by omega) false true)
    simp [h] at used
  let name (i : Fin k) := ρ (i.val+2)
  have live (i : Fin k) : name i ∈ GuardedCoreProjection.interface l r := by
    have there (flip : Bool) : i.val+2 ∈ (sweep flip k).vars := by
      refine CNF.mem_vars.mpr ⟨_,row_mem_sweep i.isLt flip (!flip),true,?_⟩
      cases flip <;> simp [row]
    apply (GuardedCoreProjection.mem_interface ..).mpr
    constructor
    · rw [show l = (sweep false k).relabel ρ from rfl,CNF.vars_relabel]
      exact List.mem_map_of_mem (there false)
    · rw [show r = (sweep true k).relabel ρ from rfl,CNF.vars_relabel]
      exact List.mem_map_of_mem (there true)
  rw [whole] at cap ⊢
  refine decideWithPolyBudget_free_declines nonempty name live ?_ cap
  intro bits
  let env := assignment bits ∘ Function.invFun ρ
  have leftInv := Function.leftInverse_invFun (copyLabel_injective (family k))
  have a : env ∘ ρ = assignment bits := by
    funext v
    exact congrArg (assignment bits) (leftInv v)
  refine ⟨env,?_,?_⟩
  · change ((sweep false k).relabel ρ).eval env = true
    rw [CNF.eval_relabel,a]
    exact model_sweep (assignment_anchors _) false _
  · intro i
    change env (ρ (i.val+2)) = bits i
    change (env ∘ ρ) (i.val+2) = bits i
    rw [a,assignment_free]

theorem windowFirst_declines {d k : Nat} (large : 6<k)
    (cap : polyBudget d (wireQuotient (input k)) < 2^k) :
    windowFirst d (input k) = none := by
  let q := input k
  let f := wireQuotient q
  have enough : 2≤k := by omega
  have distinct : wireDistinct q = true := (wireDistinct_exact _).mpr (copy_cycles_disjoint _)
  have limited : decideWithPolyBudget d f = none := quotient_frontier_declines enough cap
  have noPivot : BalancedSplit.locate f = none := quotient_has_no_pivot enough
  have phase : BalancedSplit.phase f = some [f] := quotient_phase (by omega)
  have step : BalancedSplit.step d f = .inl none := by simp [BalancedSplit.step,limited,noPivot]
  have search : BalancedSplit.Schedule.execute d f = none := by
    rw [execute_agrees]
    simp [BalancedSplit.solve,phase,BalancedSplit.phaseAnswer,BalancedSplit.run,step,
      CanonicalResidual.ProjectionWidth.HullSplit.meet]
  have old : wireExecute d q = none := by
    rw [BalancedSplit.Schedule.wireExecute,ite_eq_left distinct]
    exact search
  have prior : cleaned d q = none := by
    rw [cleaned,ite_eq_left distinct]
    change (BalancedSplit.Schedule.execute d (SchedulePadding.removeTautologies f)).orElse
      (fun _ => wireExecute d q) = none
    have same : SchedulePadding.removeTautologies f = f := quotient_clean k
    rw [same,search,Option.orElse_none,old]
  have failed : valid f (projectedOrder q) = false := no_valid_order large _
  change windowFirst d q = none
  rw [windowFirst,ite_eq_left distinct]
  change (inspect f (projectedOrder q)).orElse (fun _ => cleaned d q) = none
  simp [inspect,failed,prior]

theorem every_fixed_window_budget_misses_sat (d : Nat) :
    ∀ᶠ k in atTop, input k ∈ cyclicWiredSAT ∧ windowFirst d (input k) = none := by
  filter_upwards [(polynomial_cap d).eventually_lt_two_pow,eventually_ge_atTop 7] with k tight size
  exact ⟨input_yes k,windowFirst_declines (by omega) tight⟩

theorem eventually_recovered (d : Nat) :
    ∀ᶠ k in atTop, input k ∈ cyclicWiredSAT ∧
      windowFirst d (input k) = none ∧ headFirst d (input k) = some true := by
  filter_upwards [every_fixed_window_budget_misses_sat d] with k h
  exact ⟨h.1,h.2,headFirst_accepts_family d k⟩

#eval headFirst 0 (input 8)

#print axioms quotient_frontier_declines
#print axioms windowFirst_declines
#print axioms every_fixed_window_budget_misses_sat
#print axioms eventually_recovered

end CanonicalResidual.SettledCutBarriers.CyclicWindow.ScheduleAnchors
