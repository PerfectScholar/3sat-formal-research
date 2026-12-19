import ModThreePairMasksPeelSolve
import ModThreePairMasksContractNative

namespace CanonicalResidual.ModThreeDense.PairMasks.Peel

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open CoordinateMasks (activeSupport_poly coordinates coordinateTable_poly)
open Signatures

private abbrev E := encElem
private abbrev U := encUnary
private abbrev B := encBool
private abbrev C := encCNF
private abbrev S := encSystem
private abbrev Q := encPair U S
private abbrev J := encPair S U
private abbrev O := encOption B
private abbrev A := GuardImplicationTable.encOracle

set_option maxHeartbeats 1650000
set_option maxRecDepth 15500
attribute [local irreducible] ComputableInPolyTime

theorem reads_poly :
    ComputableInPolyTime (fun p : Row × Nat => reads p.1 p.2) (encPair encRow U) B := by
  let read := listGetDWithInput (rowCoeffs_poly.comp (fst encRow U)) (snd encRow U) 0
  exact bne read (const 0)

private theorem row_reads_poly :
    ComputableInPolyTime (fun p : (System × Nat) × Row => reads p.2 p.1.2)
      (encPair J encRow) B :=
  reads_poly.comp ((snd J encRow).prod (fst J encRow).snd')

theorem owners_poly :
    ComputableInPolyTime (fun p : System × Nat => owners p.1 p.2) J S :=
  filterWithInput (fst S U) row_reads_poly

theorem findPrivate_poly :
    ComputableInPolyTime (fun p : Nat × System => findPrivate p.1 p.2) Q (encOption U) := by
  let scope := unary_range' (fst U S)
  let membership := owners_poly.comp ((fst Q U).snd'.prod (snd Q U))
  let count := (length_list encRow).comp membership
  exact findWithInput (test := fun (q : Nat × System) j => (owners q.2 j).length == 1)
    scope (beq count (const 1))

theorem erase_poly :
    ComputableInPolyTime (fun p : System × Nat => erase p.1 p.2) J S :=
  filterWithInput (fst S U) (bool_not.comp row_reads_poly)

theorem step_poly : ComputableInPolyTime (fun p : Nat × System => step p.1 p.2) Q S := by
  let run := optionElimWithInput (body := fun (q : Nat × System) j => erase q.2 j)
    findPrivate_poly (snd U S) (erase_poly.comp ((fst Q U).snd'.prod (snd Q U)))
  exact run.of_enc_eq (fun p => by cases h : findPrivate p.1 p.2 <;> simp [step,h])

private theorem live_poly : ComputableInPolyTime live S S := by
  let cap := unary_le' ((length_list (encPair E U)).comp activeSupport_poly) (const 2)
  have isEmpty : ComputableInPolyTime (List.isEmpty (α := Clause Nat)) C B := by fun_prop
  let empty := isEmpty.comp rowsFor_poly
  have keep : ComputableInPolyTime matters encRow B := bool_or' (bool_not.comp cap) (bool_not.comp empty)
  let filter := filterWithInput (test := fun (_ : System) r => matters r) id'
    (keep.comp (snd S encRow))
  exact (CanonicalResidual.AutarkyProfile.dedup_poly encRow).comp filter

private def keepStep (p : Nat × System) : Nat × System := (p.1,step p.1 p.2)

private theorem kept_iterate (n fuel : Nat) (rows : System) :
    ((keepStep^[fuel]) (n,rows)).2 = (step n)^[fuel] rows := by
  induction fuel generalizing rows with
  | zero => rfl
  | succ fuel ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply]
    exact ih _

theorem trim_poly : ComputableInPolyTime (fun q : Nat × System => trim q.1 q.2) Q S := by
  have kept : ComputableInPolyTime keepStep Q Q := (fst U S).prod step_poly
  have size (p : Nat × System) : (Q (keepStep p)).length ≤ (Q p).length := by
    have sub := length_encList_sublist encRow (step_sublist p.1 p.2)
    change (Q (p.1,step p.1 p.2)).length ≤ (Q p).length
    simp only [Q,length_encPair]
    exact Nat.add_le_add_left sub (2 * (U p.1).length + 1)
  have loop : ComputableInPolyTime (fun p : Nat × System => (keepStep^[p.2.length]) p) Q Q :=
    .iterate_of_bounded_growth ((length_list encRow).comp (snd U S)) id' kept
      (growth := 0) (fun p => by simpa using size p)
  let trimLive := ((snd U S).comp loop).comp ((fst U S).prod (live_poly.comp (snd U S)))
  refine trimLive.of_enc_eq ?_
  intro p
  change S (trim p.1 p.2) = S (((keepStep^[(live p.2).length]) (p.1,live p.2)).2)
  exact congrArg S (kept_iterate p.1 (live p.2).length (live p.2)).symm

theorem finish_poly : ComputableInPolyTime (fun p : Nat × System => finish p.1 p.2) Q O := by
  let run := optionElimWithInput (body := fun (_ : Nat × System) b => some b)
    (PairMasks.verdict_poly.comp (snd U S)) (PairMasks.verdict_poly.comp trim_poly)
    ((optionSome B).comp (snd Q B))
  exact run.of_enc_eq (fun p => by cases h : PairMasks.verdict p.2 <;> simp [finish,h])

theorem fallback_poly : ComputableInPolyTime (fun p : Nat × System => fallback p.1 p.2) Q O := by
  let api := id'.prod (GuardImplicationTable.build_poly.comp (Contract.core_poly.comp (snd U S)))
  let rejected := (snd Q A).fst'
  let residual := finish_poly.comp ((fst Q A).fst'.prod Contract.reduce_poly)
  exact (rejected.ite (const (some false)) residual).comp api

theorem verdict_poly : ComputableInPolyTime (fun p : Nat × System => verdict p.1 p.2) Q O := by
  let run := optionElimWithInput (body := fun (_ : Nat × System) b => some b)
    (PairMasks.verdict_poly.comp (snd U S)) fallback_poly ((optionSome B).comp (snd Q B))
  exact run.of_enc_eq (fun p => by cases h : PairMasks.verdict p.2 <;> simp [verdict,h])

theorem solve_poly : ComputableInPolyTime solve encInput O := by
  have width : ComputableInPolyTime Input.width encInput U := by fun_prop
  have rows : ComputableInPolyTime Input.rows encInput S := by fun_prop
  let n := width.comp (fst encInput encTrace)
  let forms := coordinateTable_poly.comp (n.prod (snd encInput encTrace))
  let inner := optionElimWithInput (body := fun (q : Input) ps => verdict q.width (coordinates q.width ps))
    prepare_poly (const (some false)) (verdict_poly.comp (n.prod forms))
  have check : ComputableInPolyTime (fun p : Input × Row => p.2.coeffs.length == p.1.width)
      (encPair encInput encRow) B :=
    beq ((length_list E).comp (rowCoeffs_poly.comp (snd encInput encRow))) (width.comp (fst encInput encRow))
  have okay : ComputableInPolyTime checks encInput B :=
    allWithInput (test := fun (q : Input) (r : Row) => r.coeffs.length == q.width) rows check
  exact okay.ite inner (const none)

end CanonicalResidual.ModThreeDense.PairMasks.Peel
