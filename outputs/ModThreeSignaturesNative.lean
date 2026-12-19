import ModThreeDenseNative
import ModThreeSignatures

namespace CanonicalResidual.ModThreeDense.Signatures

open Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1650000
set_option maxRecDepth 14500
attribute [local irreducible] ComputableInPolyTime

abbrev encPivot := encOption encRow
abbrev encTrace := encList encPivot
abbrev encState := encPair encTrace encSystem

private theorem forward_poly : ComputableInPolyTime forward encState encState := by
  let sys := snd encTrace encSystem
  let p := pivotOf_poly.comp sys
  exact (cons' p (fst encTrace encSystem)).prod (eliminate_poly.comp (sys.prod p))

private theorem pivot_size (sys : System) :
    (encPivot (pivotOf sys)).length ≤ (encSystem sys).length + 1 := by
  cases h : pivotOf sys with
  | none => simp [encPivot]
  | some p =>
    have mem : p ∈ sys := List.mem_of_find?_eq_some h
    simpa [h,encPivot,Nat.add_comm] using
      Nat.add_le_add_right (length_le_encList_of_mem encRow mem) 1

theorem collect_poly : ComputableInPolyTime collect encInput encState := by
  let width : ComputableInPolyTime Input.width encInput encUnary := by fun_prop
  let rows : ComputableInPolyTime Input.rows encInput encSystem := by fun_prop
  let start := (const (encOut := encTrace) []).prod rows
  let len := fun q => (encInput q).length
  let growth := fun q => 2 * len q + 3
  let inv := fun q i (s : State) =>
    (encSystem s.2).length ≤ len q ∧ (encTrace s.1).length ≤ i * growth q
  have safeWidth (q : Input) : q.width ≤ len q := by
    simpa [len,encInput_apply,encInputFields] using
      length_le_encPair_left encUnary encSystem (q.width,q.rows)
  have base (q : Input) : inv q 0 ([],q.rows) := by
    have kept : (encSystem q.rows).length ≤ len q := by
      simpa [len,encInput_apply,encInputFields] using
        length_le_encPair_right encUnary encSystem (q.width,q.rows)
    exact ⟨kept,by simp [encTrace]⟩
  have advance (q : Input) (i : Nat) (s : State) (_ : i < q.width) (old : inv q i s) :
      inv q (i+1) (forward s) := by
    have size := (pivot_size s.2).trans (Nat.add_le_add_right old.1 1)
    have tail := old.2
    refine ⟨by rw [forward_rows]; exact (step_size s.2).trans old.1,?_⟩
    change (encTrace (pivotOf s.2 :: s.1)).length ≤ (i+1) * growth q
    simp only [encTrace,encList_cons,List.length_append,length_frame,Nat.add_mul,Nat.one_mul]
    simp only [encTrace,growth] at tail ⊢
    omega
  have globalBound : PolyBounded (fun q : Input => (encInput q).length)
      (fun q => 2 * (len q * growth q) + 1 + len q) := by
    have g : PolyBounded len growth := ((PolyBounded.const 2).mul PolyBounded.self).add (.const 3)
    exact (((PolyBounded.const 2).mul (PolyBounded.self.mul g)).add (.const 1)).add PolyBounded.self
  have size (q : Input) (i : Nat) (s : State) (hi : i ≤ q.width) (old : inv q i s) :
      (encState s).length ≤ 2 * (len q * growth q) + 1 + len q := by
    have h := old.2.trans (Nat.mul_le_mul_right (growth q) (hi.trans (safeWidth q)))
    have tail := old.1
    change (encPair encTrace encSystem s).length ≤ _
    rw [length_encPair]
    omega
  unfold collect
  exact (iterate_spec width start forward_poly inv base advance globalBound size).1

theorem prepare_poly : ComputableInPolyTime prepare encInput (encOption encTrace) := by
  let rows := snd encTrace encSystem
  let each := beq (rowRhs_poly.comp (snd encState encRow)) (const 0)
  let consistent := allWithInput (test := fun (_ : State) e => e.rhs == 0) rows each
  let pivots := (listReverse encPivot).comp (fst encTrace encSystem)
  exact (consistent.ite' ((optionSome encTrace).comp pivots) (const none)).comp collect_poly

private abbrev QueryState := encPair encWord encRow
private abbrev QueryCtx := encPair QueryState encPivot

private theorem record_poly :
    ComputableInPolyTime (fun p : (List F × Row) × Option Row => record p.1 p.2) QueryCtx QueryState := by
  let state := fst QueryState encPivot
  let noneCase := (cons' (rowLead_poly.comp state.snd') state.fst').prod
    (rowDrop_poly.comp state.snd')
  let context := fst QueryCtx encRow
  let pivot := snd QueryCtx encRow
  let updated := substitute_poly.comp (pivot.prod context.fst'.snd')
  let someCase := (cons' (const (encOut := encElem) 0) context.fst'.fst').prod updated
  refine (optionElimWithInput (body := fun (p : (List F × Row) × Option Row) row => record p.1 (some row))
    (snd QueryState encPivot) noneCase someCase).of_enc_eq ?_
  rintro ⟨s,p⟩
  cases p <;> rfl

private theorem advance_length (p : Option Row) (e : Row) :
    (advance p e).coeffs.length ≤ e.coeffs.length := by
  cases p with
  | none => simp only [advance,Option.elim_none,drop,List.length_tail]; exact Nat.sub_le _ _
  | some p =>
    simp only [advance,Option.elim_some,substitute,List.length_map,List.length_zip,List.length_tail]
    exact (Nat.min_le_left _ _).trans (Nat.sub_le _ _)

theorem record_size (s : List F × Row) (p : Option Row) :
    (QueryState (record s p)).length ≤ (QueryState s).length + 10 := by
  have rest := row_size_mono (advance_length p s.2)
  have elem : (encElem (emitted p s.2)).length = 2 := rfl
  simp only [QueryState,length_encPair,record,encWord,encList_cons,List.length_append,length_frame,elem]
  omega

theorem signature_poly :
    ComputableInPolyTime (fun p : Trace × Row => signature p.1 p.2) (encPair encTrace encRow) encRow := by
  have loop : ComputableInPolyTime (fun p : Trace × Row => p.1.foldl record ([],p.2))
      (encPair encTrace encRow) QueryState :=
    foldl_of_bounded_growth (growth := 10) (fst encTrace encRow)
      ((const (encOut := encWord) []).prod (snd encTrace encRow)) record_poly
      record_size
  let head := (listReverse encElem).comp (fst encWord encRow)
  let rhs := rowRhs_poly.comp (snd encWord encRow)
  exact (rowMk_poly.comp (head.prod rhs)).comp loop

end CanonicalResidual.ModThreeDense.Signatures
