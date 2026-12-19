import ResidualAffineCoverGuardScopePairBarrier
import ResidualAffineCoverPairClosureControls
import ResidualPhaseRelativeBorderClauseRefutationUniformHardness

namespace CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction.ScopePair.Controls

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineCoverLeaf (Query)
open AffineRelativeBasis (holds_append select)
open CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family (shift)
open PairEraseSemantic (emptyCube liveCube)

set_option maxRecDepth 15000
set_option maxHeartbeats 9100000

theorem cube_source_has_no_previous_move :
    AffineCoverPairClosure.run (Linear.query (shift emptyCube.reverse)) = none ∧
    AffineCoverPairClosure.run (Linear.query (shift liveCube.reverse)) = none := by
  decide +kernel

theorem same_order_completes_opposite_cubes :
    run emptyCube.reverse = some false ∧ run liveCube.reverse = some true := by
  decide +kernel

theorem fusion_order_changes_coverage :
    run liveCube = none ∧ run liveCube.reverse = some true := by
  exact ⟨by decide +kernel,same_order_completes_opposite_cubes.2⟩

theorem common_rank_two_stops {q : Query} {a : Assignment} (on : q.1.Holds a)
    (common : ∀ d ∈ q.2,d.Holds a) (two : ∀ d ∈ q.2,rank q.1 d = 2) :
    AffineCoverPairClosure.Stopped q := by
  have live (d) (used : d ∈ q.2) : XORSAT.Satisfiable (d ++ q.1) :=
    ⟨a,(holds_append ..).mpr ⟨common d used,on⟩⟩
  refine ⟨(AffineCoverClosure.no_pick q).mpr ?_,(AffineCoverPairClosure.no_pair q).mpr ?_⟩
  · exact fun d used => ⟨live d used,by change 1 < rank q.1 d; rw [two d used]; decide⟩
  · intro c hc d hd
    cases choice : findUnion (q.1,(c,d)) with
    | none => rfl
    | some e =>
      have apart := (findUnion_exact choice).1.2.2.2.2
      exact (apart ⟨a,(holds_append ..).mpr ⟨(holds_append ..).mpr ⟨common c hc,common d hd⟩,on⟩⟩).elim

private def fanoPacked : Packed := close (shift NAE.fano)

theorem fano_eliminates_all_original_denials :
    fanoPacked.1 = [] ∧ fanoPacked.2.length = 7 ∧
      fanoPacked.2.all (fun d => rank [] d == 2) = true ∧
      fanoPacked.2.all (fun d => d.all (fun e => !e.rhs)) = true := by
  decide +kernel

theorem fano_rank_two_still_stalls : run NAE.fano = none ∧ ¬ NAE.fano.Satisfiable := by
  refine ⟨?_,ProjectionWidth.RelativeBorder.ClauseRefutation.fano_unsatisfiable⟩
  let q := compile fanoPacked
  obtain ⟨empty,seven,ranks,zero⟩ := fano_eliminates_all_original_denials
  have pending : q.2 = fanoPacked.2 := by simp [q,compile,empty]
  have stopped : AffineCoverPairClosure.Stopped q := by
    apply common_rank_two_stops (a := fun _ => false)
    · simp [q,compile,AffineSystem.Holds]
    · intro d used e he
      rw [pending] at used
      have eq := List.all_eq_true.mp (List.all_eq_true.mp zero d used) e he
      have rhs : e.rhs = false := by
        cases h : e.rhs
        · rfl
        · simp [h] at eq
      change (e.vars.map (fun _ => false)).sum = e.rhs
      rw [rhs]
      have zeros (xs : List Nat) : (xs.map (fun _ => false)).sum = false := by
        induction xs with
        | nil => rfl
        | cons v xs ih =>
          simp only [List.map_cons,List.sum_cons,ih]
          rfl
      exact zeros e.vars
    · intro d used
      rw [pending] at used
      exact beq_iff_eq.mp (List.all_eq_true.mp ranks d used)
  have fixed : AffineCoverPairClosure.step q = q := by
    simp [AffineCoverPairClosure.step,stopped.1,stopped.2]
  have closed : AffineCoverPairClosure.close q = q := Function.iterate_fixed fixed _
  have nonempty : q.2 ≠ [] := by
    rw [pending]
    intro eq
    simp [eq] at seven
  change (if EUThreeSAT.syntaxCheck NAE.fano then AffineCoverPairClosure.run q else none) = none
  have well : EUThreeSAT.syntaxCheck NAE.fano = true := by decide +kernel
  simp [well,AffineCoverPairClosure.run,closed,AffineCoverPairClosure.finish,List.isEmpty_iff,nonempty]

end CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction.ScopePair.Controls

