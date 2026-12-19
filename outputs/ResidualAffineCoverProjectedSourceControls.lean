import ResidualAffineCoverProjectedSource
import ResidualAffineCoverTwoCutsDecision

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.Controls

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn Equations)
open AffineCoverGuard.Restriction (rank)
open DistinctSupports (support support_mem)
open AffineRelativeBasis (select_length)
open Product (pack pack_mem)
open CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family (shift shift_good make)

set_option maxRecDepth 17300
set_option maxHeartbeats 4000000

private def half (i : Fin 3) (y z : Bool) : CNF Nat :=
  let v := 5*i.val
  let aux := 15+4*i.val+2*y.toNat+z.toNat
  [[(v,false),(v+1,true),(aux,true)],
   [(v+3,!y),(v+4,!z),(aux,false)]]

def sourceBlock (i : Fin 3) : CNF Nat :=
  let v := 5*i.val
  [[(v,false),(v+1,false),(v+2,true)],
   [(v,false),(v+1,false),(v+2,false)]] ++
  half i false false ++ half i false true ++ half i true false ++ half i true true

def splitRoot : CNF Nat := pack sourceBlock

private def kept (i : Fin 3) : CNF Nat := (sourceBlock i).take 2

private def merged (i : Fin 3) (y z : Bool) : Clause Nat :=
  let v := 5*i.val
  [(v,false),(v+1,true),(v+3,!y),(v+4,!z)]

def projectedRoot : CNF Nat :=
  pack kept ++ pack fun i =>
    [merged i false false,merged i false true,merged i true false,merged i true true]

theorem source_projects_in_twelve : (reduce^[12] splitRoot) = projectedRoot := by
  decide +kernel

theorem preparation_recovers_projected_cnf : prepare splitRoot = projectedRoot := by
  have noMore : pick projectedRoot = none := by decide +kernel
  have same : reduce projectedRoot = projectedRoot := by simp [reduce,noMore]
  have steps : splitRoot.length = 18 + 12 := by decide +kernel
  rw [prepare,steps,Function.iterate_add_apply,source_projects_in_twelve,Function.iterate_fixed same]

theorem split_root_sizes :
    splitRoot.length = 30 ∧ splitRoot.distinctVars.length = 27 ∧
     (prepare splitRoot).length = 18 ∧ (prepare splitRoot).distinctVars.length = 15 := by
  rw [preparation_recovers_projected_cnf]
  decide +kernel

theorem split_root_syntax : EUThreeSAT.syntaxCheck splitRoot = true := by
  decide +kernel

theorem projection_recovers_root : compile splitRoot = Decision.root := by
  unfold compile
  rw [preparation_recovers_projected_cnf]
  decide +kernel

theorem single_round_from_raw_abstains : runOneSweepCNF splitRoot = none := by
  rw [runOneSweepCNF,projection_recovers_root]
  exact Decision.one_sweep_abstains

theorem second_round_from_raw_accepts :
    AffineCoverGrouped.Saturation.run (premise (tick (tick (seed (compile splitRoot))))) = some true := by
  rw [projection_recovers_root]
  exact Decision.second_bank_answers

theorem iterated_from_raw_accepts : runCNF splitRoot = some true := by
  rw [runCNF,projection_recovers_root]
  exact Decision.iteration_decides

theorem split_root_satisfiable : splitRoot.Satisfiable :=
  (runCNF_exact iterated_from_raw_accepts).mp rfl

open AffineCoverGuard.Restriction.ScopePair (pairTwo_sound)

theorem shared_frontend_rank_cap {f : CNF Nat} (shape : f.IsExactThreeDistinct)
    {d : Equations} (used : d ∈ (AffineCoverGuard.Restriction.ScopePair.Shared.compile (shift f)).2) :
    rank [] d ≤ 3 := by
  have nz {c : Clause Nat} (seen : c ∈ shift f) : 0 ∉ support c := by
    intro atZero
    obtain ⟨l,lit,assign⟩ := support_mem.mp atZero
    have accepted := List.all_eq_true.mp ((shift_good shape).2 c seen) l lit
    simp [assign] at accepted
  have formed := (shift_good shape).1
  rcases AffineCoverGuard.Restriction.ScopePair.Shared.compile_mem.mp used with source | copy
  · obtain ⟨h,present,rfl⟩ := source
    obtain ⟨left,right,built⟩ := AffineCoverGuard.Restriction.ScopePair.Shared.hits_mem.mp present
    rw [(pairTwo_sound (formed _ left) (formed _ right) (nz left) built).2.1]
    decide
  · obtain ⟨c,_,_,rfl⟩ := copy
    exact (select_length [] (make c)).trans (by simp [make])

theorem shared_frontend_does_not_recover_root :
    AffineCoverGuard.Restriction.ScopePair.Shared.compile (shift splitRoot) ≠ Decision.root := by
  intro same
  let d : Equations := [Decision.gate 0,Decision.pin 0 1 false,Decision.output 0 false,Decision.pin 0 4 false]
  have member : d ∈ Decision.root.2 := pack_mem.mpr ⟨0,by simp [d,Decision.part]⟩
  have four : rank [] d = 4 := by decide +kernel
  have shape := (EUThreeSAT.syntaxCheck_iff _).mp split_root_syntax
  have before : d ∈ (AffineCoverGuard.Restriction.ScopePair.Shared.compile (shift splitRoot)).2 := by
    rw [same]
    exact member
  have bound := shared_frontend_rank_cap shape before
  omega

end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.Controls

