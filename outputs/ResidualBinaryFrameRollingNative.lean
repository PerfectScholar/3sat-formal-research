import ResidualBinaryFrameRollingSolver

namespace CanonicalResidual.BinaryFrameMonomials.Rolling

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

abbrev encParameters := encPair encContext encUnary
abbrev encRun := encPair encParameters XORSAT.encoding

private abbrev P := encPolynomial
private abbrev C := encContext
private abbrev N := encNames
private abbrev Q := encParameters
private abbrev I := encRun
private abbrev E := PhaseJoin.AffineRows.encEqn
private abbrev G := XORSAT.encoding
private abbrev A := encOption P

theorem reduce_poly : ComputableInPolyTime (fun p : Context × Polynomial => reduce p.1 p.2)
    (encPair C P) P := normalize_poly.comp keys_poly

set_option maxHeartbeats 1400000 in
theorem revise_poly :
    ComputableInPolyTime (fun p : (Context × Polynomial) × Eqn => revise p.1.1 p.1.2 p.2)
      (encPair (encPair C P) E) P := by
  let data := fst (encPair C P) E
  let e := snd (encPair C P) E
  let ctx := data.fst'
  let old := data.snd'
  let base := ctx.fst'.snd'
  have factor := linear_poly.comp (base.prod e)
  have product := multiply_poly.comp (old.prod factor)
  have reduced := reduce_poly.comp (ctx.prod product)
  have empty := (listIsEmpty (encA := N) (encL := P)).comp old
  exact empty.ite (const []) reduced

private theorem advanceBody_poly :
    ComputableInPolyTime (fun p : (Parameters × Eqn) × Polynomial =>
      let next := revise p.1.1.1 p.2 p.1.2
      if next.length ≤ p.1.1.2+1 then some next else none)
      (encPair (encPair Q E) P) A := by
  let input := fst (encPair Q E) P
  let current := snd (encPair Q E) P
  let head := input.fst'
  let e := input.snd'
  let after := revise_poly.comp ((head.fst'.prod current).prod e)
  let limit := unary_succ.comp head.snd'
  let body := snd encUnary P
  let count := (length_list N).comp body
  let check := unary_le' count (fst encUnary P)
  exact ((check.ite ((optionSome P).comp body) (const (encOut := A) none)).comp
    (limit.prod after)).of_enc_eq (fun p => by
      by_cases small : (revise p.1.1.1 p.2 p.1.2).length ≤ p.1.1.2+1 <;> simp [small])

set_option maxHeartbeats 1400000 in
theorem advance_poly :
    ComputableInPolyTime (fun p : (Parameters × Option Polynomial) × Eqn => advance p.1.1 p.1.2 p.2)
      (encPair (encPair Q A) E) A := by
  let input := encPair (encPair Q A) E
  let l := fst (encPair Q A) E
  let right := snd (encPair Q A) E
  let outer := fst input P
  let p := (l.fst'.prod right).comp outer
  have body := advanceBody_poly.comp (p.prod (snd input P))
  exact (optionElimWithInput
    (body := fun (q : (Parameters × Option Polynomial) × Eqn) old =>
      let next := revise q.1.1.1 old q.2
      if next.length ≤ q.1.1.2+1 then some next else none)
    l.snd' (const (encOut := A) none) body).of_enc_eq
    (fun p => by cases p.1.2 <;> simp [advance])

private theorem key_bits (p : Polynomial) (names : List Nat) (shape : ∀ m ∈ p, m.Sublist names) :
    (P p).length ≤ p.length * (2*(N names).length+1) := by
  induction p with
  | nil => simp
  | cons m rest ih =>
    have small : (N m).length ≤ (N names).length :=
      length_encList_sublist encNat (shape m List.mem_cons_self)
    have later := ih (fun k hk => shape k (List.mem_cons_of_mem _ hk))
    change (frame (N m) ++ P rest).length ≤ (rest.length+1) * (2*(N names).length+1)
    rw [List.length_append,length_frame, Nat.succ_mul rest.length, Nat.add_comm (rest.length * _)]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 small) 1) later

private theorem cap_bits (q : Parameters) (es : XORSAT.System) :
    q.2 ≤ (I (q,es)).length := by
  have h := (length_le_encPair_right C encUnary q).trans (length_le_encPair_left Q G (q,es))
  simpa [encUnary_apply] using h

private theorem name_bits (q : Parameters) (es : XORSAT.System) :
    (N q.1.2).length ≤ (I (q,es)).length := by
  have h := length_le_encPair_right
    (encPair (encPair encCNF PinSummary.ExteriorScope.GuardImplicationTable.encOracle) N) N q.1
  exact h.trans ((length_le_encPair_left C encUnary q).trans (length_le_encPair_left Q G (q,es)))

theorem reachable_bits (q : Parameters) (es pre : XORSAT.System) :
    (A (run q pre)).length ≤ ((I (q,es)).length+1) * (2*(I (q,es)).length+1) + 1 := by
  cases h : run q pre with
  | none => simp
  | some p =>
    obtain ⟨count,shape⟩ := run_fits q pre p h
    have size := key_bits p q.1.2 shape
    have product := Nat.mul_le_mul (Nat.add_le_add_right (cap_bits q es) 1)
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (name_bits q es)) 1)
    simp only [encOption_some,List.length_cons]
    exact Nat.add_le_add_right (size.trans ((Nat.mul_le_mul_right _ count).trans product)) 1

set_option maxHeartbeats 1400000 in
theorem run_poly : ComputableInPolyTime (fun p : Parameters × XORSAT.System => run p.1 p.2) I A := by
  let size (p : Parameters × XORSAT.System) :=
    ((I p).length+1) * (2*(I p).length+1) + 1
  have bounded : PolyBounded (fun p => (I p).length) size :=
    (((PolyBounded.self).add (.const 1)).mul (((PolyBounded.const 2).mul .self).add (.const 1))).add (.const 1)
  have equations : ComputableInPolyTime (fun p : Parameters × XORSAT.System => p.2) I (encList E) :=
    snd Q G
  exact foldlWith (encA := E) (encL := encList E) (encB := A)
    (fst Q G) equations (const (some ([[]] : Polynomial))) advance_poly (B := size) bounded
    (fun p i _ => reachable_bits p.1 p.2 (p.2.take i))

end CanonicalResidual.BinaryFrameMonomials.Rolling
