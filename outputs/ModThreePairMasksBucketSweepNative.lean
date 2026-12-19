import ModThreePairMasksBucketSweepSolve
import ModThreePairMasksBucketNative

namespace CanonicalResidual.ModThreeDense.PairMasks.Bucket.Sweep

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open CoordinateMasks (coordinateTable_poly coordinates)
open Signatures

private abbrev E := encElem
private abbrev U := encUnary
private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev S := encSystem
private abbrev Us := encList U
private abbrev Q := encPair U S
private abbrev J := encPair Q U
private abbrev O := encOption B
private abbrev A := GuardImplicationTable.encOracle

set_option maxHeartbeats 2350000
set_option maxRecDepth 17000
attribute [local irreducible] ComputableInPolyTime

private theorem deposit_poly :
    ComputableInPolyTime (fun q : Nat × Literal Nat => deposit q.1 q.2) (encPair U L) E := by
  let lit := snd U L
  let name := unary_to_binary.comp (fst U L)
  have sign : ComputableInPolyTime (fun b : Bool => if b then (1 : F) else -1) B E := .of_finite _
  exact (beq lit.fst' name).ite (sign.comp lit.snd') (const 0)

theorem row_poly : ComputableInPolyTime (fun p : Nat × Clause Nat => row p.1 p.2) (encPair U R) encRow := by
  let rowInput := encPair U R
  let args := fst rowInput U
  let dots := encPair rowInput U
  let scan := mapWithInput (f := fun (p : (Nat × Clause Nat) × Nat) l => deposit p.2 l)
    args.snd' (deposit_poly.comp ((fst dots L).snd'.prod (snd dots L)))
  let coords := mapWithInput (f := fun (p : Nat × Clause Nat) i => (p.2.map (deposit i)).sum)
    (unary_range' (fst U R)) (Contract.sum_poly.comp scan)
  have negativeBit : ComputableInPolyTime (fun b : Bool => bit (!b)) B E := .of_finite _
  let count := Contract.sum_poly.comp ((map (negativeBit.comp (snd N B))).comp (snd U R))
  have complement : ComputableInPolyTime (fun v : F => 1-v) E E := .of_finite _
  exact rowMk_poly.comp (coords.prod (complement.comp count))

private theorem eligible_poly :
    ComputableInPolyTime (fun p : (Nat × System) × Nat => eligible p.1.1 p.1.2 p.2) J B := by
  let q := fst Q U
  let pivot := snd Q U
  let group := Peel.owners_poly.comp (q.snd'.prod pivot)
  have empty : ComputableInPolyTime (List.isEmpty (α := Row)) S B := by fun_prop
  let vars := Bucket.boundary_poly.comp ((q.fst'.prod group).prod pivot)
  let cap := unary_le' ((length_list U).comp vars) (const 2)
  exact bool_and' (bool_not.comp (empty.comp group)) cap

theorem choose_poly : ComputableInPolyTime (fun p : Nat × System => choose p.1 p.2) Q (encOption U) :=
  findWithInput (test := fun (p : Nat × System) j => eligible p.1 p.2 j)
    (unary_range' (fst U S)) eligible_poly

theorem merge_poly :
    ComputableInPolyTime (fun p : (Nat × System) × Nat => merge p.1.1 p.1.2 p.2) J S := by
  let q := fst Q U
  let pivot := snd Q U
  let args := q.snd'.prod pivot
  let group := Peel.owners_poly.comp args
  let vars := Bucket.boundary_poly.comp ((q.fst'.prod group).prod pivot)
  let table := Bucket.table_poly.comp ((group.prod pivot).prod vars)
  let fresh := mapWithInput (f := fun (p : (Nat × System) × Nat) c => row p.1.1 c)
    table (row_poly.comp ((fst J R).fst'.fst'.prod (snd J R)))
  exact listAppend' (Peel.erase_poly.comp args) ((CanonicalResidual.AutarkyProfile.dedup_poly encRow).comp fresh)

theorem step_poly : ComputableInPolyTime (fun p : Nat × System => step p.1 p.2) Q S := by
  let run := optionElimWithInput (body := fun (p : Nat × System) j => merge p.1 p.2 j)
    choose_poly (snd U S) merge_poly
  exact run.of_enc_eq (fun p => by cases h : choose p.1 p.2 <;> simp [step,h])

private theorem row_enc_length (n : Nat) (c : Clause Nat) :
    (encRow (row n c)).length = 10*n + 3 := by
  have elem (a : F) : (E a).length = 2 := rfl
  simp only [encRow_apply,encRowFields,length_encPair]
  rw [show (encWord (row n c).coeffs).length = 5*n by
    simp [encWord,length_encList,elem,row_width,Nat.mul_comm]]
  simp [elem]
  omega

theorem rows_enc_length (n : Nat) (cs : CNF Nat) :
    (S (cs.map (row n))).length = cs.length * (20*n + 7) := by
  induction cs with
  | nil => simp [S,encSystem]
  | cons c cs ih =>
    change ((encList encRow) ((row n c) :: cs.map (row n))).length = (cs.length+1) * (20*n+7)
    rw [encList_cons,List.length_append,length_frame,row_enc_length]
    change 2 * (10*n+3) + 1 + (S (cs.map (row n))).length = (cs.length+1) * (20*n+7)
    rw [ih,Nat.add_mul,Nat.one_mul]
    omega

theorem step_size (n : Nat) (rows : System) :
    (S (step n rows)).length ≤ (S rows).length + (80*n+28) := by
  cases h : choose n rows with
  | none => simp [step,h]
  | some j =>
    have kept := length_encList_sublist encRow
      (show (Peel.erase rows j).Sublist rows from List.filter_sublist)
    have size : (S (image n rows j)).length ≤ 4 * (20*n+7) := by
      unfold image
      dsimp only
      refine (length_encList_sublist encRow (List.dedup_sublist _)).trans ?_
      rw [rows_enc_length]
      have count := (List.length_filter_le (p := fun d => !admits (Peel.owners rows j) j
        (label (boundary n j (Peel.owners rows j)) d)) (l := pairs)).trans (show pairs.length ≤ 4 from by decide)
      simpa [table] using Nat.mul_le_mul_right (20*n+7) count
    rw [step,h,Option.elim_some,merge]
    change ((encList encRow) (Peel.erase rows j ++ image n rows j)).length ≤ _
    rw [encList_append,List.length_append]
    change (S (Peel.erase rows j)).length + (S (image n rows j)).length ≤ (S rows).length + (80*n+28)
    exact Nat.add_le_add kept (by omega)

theorem iterate_dense_poly {advance : Nat → System → System} (rate overhead : Nat)
    (compute : ComputableInPolyTime (fun p : Nat × System => advance p.1 p.2) Q S)
    (stepBound : ∀ n rows,(S (advance n rows)).length ≤ (S rows).length + (rate*n+overhead)) :
    ComputableInPolyTime (fun p : Nat × System => (advance p.1)^[p.1] p.2) Q S := by
  let len := fun q : Nat × System => (Q q).length
  let growth := fun q : Nat × System => rate * len q + overhead
  let inv := fun (q : Nat × System) i (rows : System) => (S rows).length ≤ len q + i * growth q
  let count := fst U S
  let initial := snd U S
  let update := compute.comp ((fst Q S).fst'.prod (snd Q S))
  have bound (q : Nat × System) : q.1 ≤ len q := by
    simpa [len,encUnary_apply] using length_le_encPair_left U S q
  have base (q : Nat × System) : inv q 0 q.2 := by
    simp [inv,len]
  have move (q : Nat × System) (i : Nat) (rows : System) (old : inv q i rows) :
      inv q (i+1) (advance q.1 rows) := by
    have increase := stepBound q.1 rows
    have charge : rate*q.1+overhead ≤ growth q := Nat.add_le_add_right (Nat.mul_le_mul_left rate (bound q)) overhead
    change (S rows).length ≤ len q + i * growth q at old
    change (S (advance q.1 rows)).length ≤ len q + (i+1) * growth q
    rw [Nat.add_mul,Nat.one_mul]
    exact increase.trans (by simpa only [Nat.add_assoc] using Nat.add_le_add old charge)
  have polyGrowth : PolyBounded len growth := ((PolyBounded.const rate).mul PolyBounded.self).add (.const overhead)
  have polynomial : PolyBounded len (fun q => len q + len q * growth q) :=
    PolyBounded.self.add (PolyBounded.self.mul polyGrowth)
  have preserved (q : Nat × System) (i : Nat) : inv q i ((advance q.1)^[i] q.2) := by
    induction i with
    | zero => exact base q
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact move q i _ ih
  have size (q : Nat × System) (i : Nat) (hi : i ≤ q.1) :
      (S ((advance q.1)^[i] q.2)).length ≤ len q + len q * growth q :=
    (preserved q i).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (hi.trans (bound q))) _)
  exact iterateWith (par := id) (step := fun (q : Nat × System) => advance q.1) id' count initial
    update polynomial size

theorem run_poly : ComputableInPolyTime (fun p : Nat × System => run p.1 p.2) Q S :=
  iterate_dense_poly 80 28 step_poly step_size

theorem finish_trimmed_poly : ComputableInPolyTime (fun p : Nat × System => finishTrimmed p.1 p.2) Q O := by
  let run := optionElimWithInput (body := fun (_ : Nat × System) b => some b)
    Bucket.finish_trimmed_poly (PairMasks.verdict_poly.comp run_poly) ((optionSome B).comp (snd Q B))
  exact run.of_enc_eq (fun p => by cases h : Bucket.finishTrimmed p.1 p.2 <;> simp [finishTrimmed,h])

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

end CanonicalResidual.ModThreeDense.PairMasks.Bucket.Sweep
