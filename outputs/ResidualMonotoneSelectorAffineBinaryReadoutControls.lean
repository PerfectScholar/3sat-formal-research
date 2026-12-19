import ResidualMonotoneSelectorAffineBinaryReadoutSolve
import ResidualMonotoneSelectorAffineCollectivePeelControls
import ResidualAffinePhaseMaskSeedBinaryControls

namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone.Shared.Boundary.AffineInterface.ClausePeel.Collective.BinaryReadout

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors

set_option maxRecDepth 12000
set_option maxHeartbeats 5200000

def wideRow : Clause Nat := [(40,true),(41,true),(42,true)]

def square (closed : Bool) : CNF Nat :=
  if closed then noUnitExterior else noUnitExterior.take 3 ++ [[(1,true),(2,true),(3,false)]]

def withSquare (closed : Bool) : Closed := ([],square closed ++ [wideRow])

def squarePivot (closed : Bool) : BoundedPivot.Input := (pivotRows 0 ++ (withSquare closed).2,0)

theorem guarded_square_rejects_with_or_without_wide_row :
    let r := endpoint 0
    let plain := conditioned ([],noUnitExterior) r
    let padded := conditioned (withSquare true) r
    blocked padded r = false ∧ SeedBinary.compile padded = none ∧
      rowCode (build padded [r]).1 wideRow = none ∧
      (build padded [r]).2 = (build plain [r]).2 ∧
      binaryRefute (build padded [r]) r = true ∧ criterion [] (squarePivot true) = true := by
  decide +kernel

theorem replacing_one_row_leaves_a_model :
    let r := endpoint 0
    let piece := conditioned (withSquare false) r
    binaryRefute (build piece [r]) r = false ∧ criterion [] (squarePivot false) = false ∧
      solveClosed (endPlan 0) ([],(squarePivot false).1) = some false ∧
      solveClosed (endPlan 0) (withSquare false) = some true := by
  decide +kernel

theorem byte_entry_keeps_branch_name_protection :
    (prepare (endPlan 0) ([],(squarePivot true).1)).2.vars.contains 0 = false ∧
      solveClosed (endPlan 0) ([],(squarePivot true).1) = some false := by
  decide +kernel

private def signedBinary (b : Bool) : CNF Nat := (SeedBinary.Controls.core b).relabel (· + 10)

def affineExterior (b : Bool) : Closed :=
  ([⟨[11,12,13],false⟩],((signedBinary b).map ((1,true) :: ·)) ++ [wideRow])

theorem shared_readout_detects_affine_interaction :
    let r := endpoint 0
    let exterior := affineExterior true
    let other := affineExterior false
    let piece := conditioned exterior r
    let opposite := conditioned other r
    TwoSAT.solve (signedBinary true) = true ∧ TwoSAT.solve (signedBinary false) = true ∧
      blocked piece r = false ∧ binaryRefute (build piece [r]) r = true ∧
      binaryRefute (build opposite [r]) r = false ∧
      criterion exterior.1 (pivotRows 0 ++ exterior.2,0) = true ∧
      criterion other.1 (pivotRows 0 ++ other.2,0) = false := by
  decide +kernel

private def words : List (Bool × Bool × Bool) :=
  [(false,false,false),(false,false,true),(false,true,false),(false,true,true),
   (true,false,false),(true,false,true),(true,true,false),(true,true,true)]

private def aux (b : Bool × Bool × Bool) : Nat :=
  10 + (if b.1 then 4 else 0) + (if b.2.1 then 2 else 0) + (if b.2.2 then 1 else 0)

private def hardBlock (b : Bool × Bool × Bool) : CNF Nat :=
  [[(1,true),(2,b.1),(aux b,true)],[(aux b,false),(3,b.2.1),(4,b.2.2)]]

def hardExterior : CNF Nat := words.flatMap hardBlock

theorem ternary_exterior_forces_endpoint (a : Nat → Bool) (fit : hardExterior.eval a = true) :
    (endpoint 0).eval a = true := by
  let w := (!a 2,!a 3,!a 4)
  have member : w ∈ words := by
    cases h2 : a 2 <;> cases h3 : a 3 <;> cases h4 : a 4 <;> simp [w,words,h2,h3,h4]
  have each := (CNF.eval_eq_true_iff ..).mp fit
  have left := each _ (List.mem_flatMap.mpr ⟨w,member,List.mem_cons_self⟩)
  have right := each _ (List.mem_flatMap.mpr ⟨w,member,List.mem_cons_of_mem _ List.mem_cons_self⟩)
  cases root : a 1 <;> cases h : a (aux w) <;>
    simp_all [endpoint,hardBlock,Clause.eval,Literal.eval,w]

theorem genuine_ternary_conflict_still_escapes :
    let r := endpoint 0
    let piece := conditioned ([],hardExterior) r
    hardExterior.eval (fun n => n == 1) = true ∧
      blocked piece r = false ∧ binaryRefute (build piece [r]) r = false ∧
      safe [] (pivotRows 0 ++ hardExterior,0) = false := by
  decide +kernel

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone.Shared.Boundary.AffineInterface.ClausePeel.Collective.BinaryReadout

