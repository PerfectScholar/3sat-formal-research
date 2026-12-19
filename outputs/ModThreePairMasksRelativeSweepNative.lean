import ModThreePairMasksRelativeSweepSolve
import ModThreePairMasksRelativeBucketNative
import ModThreePairMasksBucketSweepNative

namespace CanonicalResidual.ModThreeDense.PairMasks.Bucket.Relative

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open CoordinateMasks (coordinateTable_poly coordinates)
open Signatures

private abbrev U := encUnary
private abbrev B := encBool
private abbrev E := encElem
private abbrev R := encList (encPair encNat B)
private abbrev C := encCNF
private abbrev S := encSystem
private abbrev Q := encPair U S
private abbrev J := encPair Q U
private abbrev O := encOption B
private abbrev A := GuardImplicationTable.encOracle

set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

theorem project_poly : ComputableInPolyTime (fun p : (Nat × System) × Nat =>
    project p.1.1 p.1.2 p.2) J (encOption C) := by
  let q := fst Q U
  let pivot := snd Q U
  let job := q.snd'.prod pivot
  let group := Peel.owners_poly.comp job
  let perimeter := Bucket.boundary_poly.comp ((q.fst'.prod group).prod pivot)
  let cap := unary_le' ((length_list U).comp perimeter) (const 3)
  have empty : ComputableInPolyTime (List.isEmpty (α := Row)) S B := by fun_prop
  let exterior := Contract.core_poly.comp (Peel.erase_poly.comp job)
  let compiled := plan_poly.comp ((exterior.prod (group.prod pivot)).prod perimeter)
  exact (bool_and' (bool_not.comp (empty.comp group)) cap).ite compiled (const none)

theorem choose_poly : ComputableInPolyTime (fun p : Nat × System => choose p.1 p.2) Q (encOption U) :=
  findWithInput (test := fun (p : Nat × System) j => (project p.1 p.2 j).isSome)
    (unary_range' (fst U S)) (optionIsSome project_poly)

theorem merge_poly : ComputableInPolyTime (fun p : ((Nat × System) × Nat) × CNF Nat =>
    merge p.1.1.1 p.1.1.2 p.1.2 p.2) (encPair J C) S := by
  let api := fst J C
  let survivors := Peel.erase_poly.comp (api.fst'.snd'.prod api.snd')
  let target := fst (encPair J C) R
  let r := snd (encPair J C) R
  let fresh := mapWithInput (f := fun (p : ((Nat × System) × Nat) × CNF Nat) c => Sweep.row p.1.1.1 c)
    (snd J C) (Sweep.row_poly.comp (target.fst'.fst'.fst'.prod r))
  exact listAppend' survivors ((CanonicalResidual.AutarkyProfile.dedup_poly encRow).comp fresh)

theorem step_poly : ComputableInPolyTime (fun p : Nat × System => step p.1 p.2) Q S := by
  let selected := optionElimWithInput (body := fun (p : (Nat × System) × Nat) out => merge p.1.1 p.1.2 p.2 out)
    project_poly ((fst Q U).snd') merge_poly
  let run := optionElimWithInput (body := fun (p : Nat × System) j =>
      (project p.1 p.2 j).elim p.2 (merge p.1 p.2 j)) choose_poly (snd U S) selected
  exact run.of_enc_eq (fun p => by cases h : choose p.1 p.2 <;> simp [step,h])

theorem step_size (n : Nat) (rows : System) :
    (S (step n rows)).length ≤ (S rows).length + (160*n+56) := by
  cases h : choose n rows with
  | none => simp [step,h]
  | some j =>
    obtain ⟨out,got⟩ := choose_project h
    have kept := length_encList_sublist encRow
      (show (Peel.erase rows j).Sublist rows from List.filter_sublist)
    have limit : out.length ≤ 8 := (plan_output (project_spec got).2.2).1
    have size : (S (out.map (Sweep.row n)).dedup).length ≤ 8 * (20*n+7) := by
      refine (length_encList_sublist encRow (List.dedup_sublist _)).trans ?_
      rw [Sweep.rows_enc_length]
      exact Nat.mul_le_mul_right _ limit
    rw [step,h,Option.elim_some,got,Option.elim_some,merge]
    change ((encList encRow) (Peel.erase rows j ++ (out.map (Sweep.row n)).dedup)).length ≤ _
    rw [encList_append,List.length_append]
    change (S (Peel.erase rows j)).length + (S (out.map (Sweep.row n)).dedup).length ≤ _
    exact Nat.add_le_add kept (by omega)

theorem run_poly : ComputableInPolyTime (fun p : Nat × System => run p.1 p.2) Q S :=
  Sweep.iterate_dense_poly 160 56 step_poly step_size

theorem finish_trimmed_poly : ComputableInPolyTime (fun p : Nat × System => finishTrimmed p.1 p.2) Q O := by
  let run := optionElimWithInput (body := fun (_ : Nat × System) b => some b)
    Sweep.finish_trimmed_poly (PairMasks.verdict_poly.comp run_poly) ((optionSome B).comp (snd Q B))
  exact run.of_enc_eq (fun p => by cases h : Sweep.finishTrimmed p.1 p.2 <;> simp [finishTrimmed,h])

theorem finish_poly : ComputableInPolyTime (fun p : Nat × System => finish p.1 p.2) Q O := by
  let after := finish_trimmed_poly.comp ((fst U S).prod Peel.trim_poly)
  let run := optionElimWithInput (body := fun (_ : Nat × System) b => some b)
    (PairMasks.verdict_poly.comp (snd U S)) after ((optionSome B).comp (snd Q B))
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

end CanonicalResidual.ModThreeDense.PairMasks.Bucket.Relative
