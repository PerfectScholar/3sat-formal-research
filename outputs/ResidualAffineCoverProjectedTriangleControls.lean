import ResidualAffineCoverProjectedTriangleBarrier
import ResidualAffineCoverProjectedLinearFixture
import ResidualScopeGuardStarTriangleFreePadding

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.Controls

open Cslib.Logic.PL
open DistinctSupports (support support_mem)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree
  (NoTriangle)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Witness
  (exists_unsat)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Padding
  (Shape)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.LinearEncoding
  (support_relabel)

set_option maxRecDepth 14200
set_option maxHeartbeats 1700000

def pair : CNF Nat := [[(0,true),(1,true),(2,true)],[(0,false),(3,true),(4,true)]]

def padded (f : CNF Nat) : CNF Nat := pair ++ f.relabel (· + 5)

private theorem pair_shape : Shape pair := by
  unfold Shape HornPair.LinearThree NoTriangle
  decide +kernel

private theorem pair_low {r : Clause Nat} (hr : r ∈ pair) {v : Nat} (named : v ∈ support r) : v < 5 := by
  simp only [pair,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl <;> simp [DistinctSupports.support_triple] at named <;> omega

private theorem shifted_high {f : CNF Nat} {r : Clause Nat} (hr : r ∈ f.relabel (· + 5))
    {v : Nat} (named : v ∈ support r) : 5 ≤ v := by
  obtain ⟨c,used,rfl⟩ := List.mem_map.mp hr
  rw [support_relabel] at named
  obtain ⟨w,inC,rfl⟩ := Finset.mem_image.mp named
  omega

theorem padded_shape {f : CNF Nat} (shape : Shape f) : Shape (padded f) := by
  have core : Shape (f.relabel (· + 5)) :=
    shape.relabel (fun _ _ eq => Nat.add_right_cancel eq)
  exact pair_shape.append core 0 (by
    intro r hr s hs x both
    have small := pair_low hr (Finset.mem_inter.mp both).1
    have large := shifted_high hs (Finset.mem_inter.mp both).2
    omega)

private theorem pad_eligible (f : CNF Nat) : eligible (padded f,0) = true := by
  have remains : (f.relabel (· + 5)).filter (PairProjection.touches (0,0)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r used
    obtain ⟨hr,seen⟩ := List.mem_filter.mp used
    have touch := (SinglePairPivot.touches_iff 0 r).mp seen
    have point : 0 ∈ support r := touch.elim
      (fun found => support_mem.mpr ⟨(0,false),found,rfl⟩)
      (fun found => support_mem.mpr ⟨(0,true),found,rfl⟩)
    exact (by decide : ¬5 ≤ (0 : Nat)) (shifted_high hr point)
  have pre : BoundedPivot.localRows (padded f,0) = BoundedPivot.localRows (pair,0) := by
    change (pair ++ f.relabel (· + 5)).filter (PairProjection.touches (0,0)) =
      pair.filter (PairProjection.touches (0,0))
    rw [List.filter_append,remains,List.append_nil]
  have related (b : Bool) : BoundedPivot.phase (padded f,0) b = BoundedPivot.phase (pair,0) b := by
    unfold BoundedPivot.phase
    rw [pre]
  have first : eligible (pair,0) = true := by decide +kernel
  simpa only [eligible,SinglePairPivot.eligible,BoundedPivot.summary,related] using first

theorem padding_forces_first_projection (f : CNF Nat) : pick (padded f) = some 0 := by
  have ok := pad_eligible f
  change (List.find? (fun v => eligible (padded f,v)) (0 :: _)) = some 0
  simp only [List.find?_cons,ok]

theorem padded_projection_strictly_reduces (f : CNF Nat) :
    (prepare (padded f)).length < (padded f).length := by
  let g := padded f
  have first : pick g = some 0 := padding_forces_first_projection f
  have positive : (reduce g).length < g.length := by
    have status := picked first
    have smaller := SinglePairPivot.output_decreases (g,0) (eligible_small status.1) status.2
    simpa only [reduce,first,Option.elim_some] using smaller
  have nonincreasing (h : CNF Nat) : (reduce h).length ≤ h.length := by
    cases found : pick h with
    | none => simp [reduce,found]
    | some v =>
      simpa only [reduce,found,Option.elim_some] using SinglePairPivot.output_rows (h,v)
        (eligible_small (picked found).1)
  have rounds (n : Nat) (h : CNF Nat) : ((reduce^[n]) h).length ≤ h.length := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (nonincreasing _).trans ih
  have steps : g.length = (g.length-1)+1 := by omega
  have endEq : prepare g = (reduce^[(g.length-1)]) (reduce g) := by
    unfold prepare
    rw [show g.length = (g.length-1)+1 from steps,Function.iterate_add_apply]
    rfl
  rw [endEq]
  exact lt_of_le_of_lt (rounds _ _) positive

theorem projected_unsat_triangle_free_exists :
    ∃ f : CNF Nat, Shape f ∧ ¬ f.Satisfiable ∧ (prepare f).length < f.length ∧
      (finish (compile f)).2 = [] ∧ ProjectedSource.runCNF f = none := by
  obtain ⟨f,linear,quiet,unsat⟩ := exists_unsat
  have shape : Shape (padded f) := padded_shape ⟨linear,quiet⟩
  have stillDead : ¬ (padded f).Satisfiable := by
    rintro ⟨a,model⟩
    have both : (pair.eval a && (f.relabel (·+5)).eval a) = true := by
      simpa only [padded,CNF.eval_append] using model
    have h := (Bool.and_eq_true_iff.mp both).2
    exact unsat ⟨a ∘ (·+5),by simpa only [CNF.eval_relabel] using h⟩
  exact ⟨padded f,shape,stillDead,padded_projection_strictly_reduces f,
    triangle_free_bank_empty shape.1 shape.2,triangle_free_unsat_abstains shape.1 shape.2 stillDead⟩

theorem prior_linear_witness_contains_triangle : ¬ NoTriangle LinearWitness.input := by
  intro quiet
  let a : Clause Nat := [(5,true),(6,true),(0,true)]
  let b : Clause Nat := [(5,false),(1,true),(3,true)]
  let c : Clause Nat := [(6,false),(2,false),(3,true)]
  have impossible := quiet a (by decide +kernel) b (by decide +kernel) c (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    5 (by decide +kernel) 3 (by decide +kernel) 6 (by decide +kernel)
  exact (by decide : ¬ ((5:Nat)=3 ∨ 3=6 ∨ 6=5)) impossible

end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.Controls

