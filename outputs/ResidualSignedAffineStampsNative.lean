import ResidualSignedAffineForest

namespace CanonicalResidual.SignedAffineStamps

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open XORSAT.Dense (encRow encSystem encInput)
open scoped Cslib.Complexity.XORSAT.Dense

set_option maxHeartbeats 1350000

private abbrev B := encBool
private abbrev N := encNat
private abbrev C := encCNF
private abbrev L := encList N
private abbrev R := encRow
private abbrev T := encList (encOption R)
private abbrev S := encPair N R
private abbrev D := encList S
private abbrev P := encPair D S
private abbrev E := encPair S S

private theorem unit_poly :
    ComputableInPolyTime (fun p : List Nat × Nat => unit p.1 p.2) (encPair L N) R := by
  let inp := encPair L N
  have bits := mapToBitsWithInput (f := fun (p : List Nat × Nat) x => x == p.2) (fst L N)
    (beq (snd inp N) (fst inp N).snd')
  exact (XORSAT.Dense.encRow_mk_polyTime bits (const false))

theorem stamp_poly :
    ComputableInPolyTime (fun p : (AffineSharedElimination.Tape × List Nat) × Nat =>
      stamp p.1.1 p.1.2 p.2) (encPair (encPair T L) N) S := by
  let p := fst (encPair T L) N
  let name := snd (encPair T L) N
  have query := unit_poly.comp (p.snd'.prod name)
  exact name.prod (AffineSharedElimination.replay_poly.comp (p.fst'.prod query))

private theorem labels_poly : ComputableInPolyTime XORSAT.labels XORSAT.encoding L := by
  unfold XORSAT.labels XORSAT.encoding
  fun_prop

theorem certificate_poly :
    ComputableInPolyTime certificate XORSAT.encoding (encPair T B) := by
  have read : ComputableInPolyTime (fun d : XORSAT.Dense.Input => (d.width,d.rows)) encInput (encPair encUnary encSystem) := by
    fun_prop
  exact ((AffineSharedElimination.scan_poly.comp read).comp XORSAT.computableInPolyTime_compile).of_enc_eq
    (fun _ => rfl)

theorem analyze_poly :
    ComputableInPolyTime analyze XORSAT.encoding (encPair B D) := by
  let base := encPair (encPair T B) L
  have collect : ComputableInPolyTime (fun p : (AffineSharedElimination.Tape × Bool) × List Nat =>
      p.2.map (stamp p.1.1 p.2)) base D :=
    mapWithInput (f := fun (p : (AffineSharedElimination.Tape × Bool) × List Nat) n => stamp p.1.1 p.2 n)
      (snd (encPair T B) L)
      (stamp_poly.comp (((fst base N).fst'.fst'.prod (fst base N).snd').prod (snd base N)))
  exact (((fst (encPair T B) L).snd'.prod collect).comp (certificate_poly.prod labels_poly)).of_enc_eq
    (fun _ => rfl)

private theorem coeffs_poly : ComputableInPolyTime (fun e : Stamp => e.2.coeffs) S encBits := by fun_prop
private theorem bit_poly : ComputableInPolyTime (fun e : Stamp => e.2.rhs) S B := by fun_prop

private theorem representative_poly :
    ComputableInPolyTime (fun p : Stamps × Stamp => representative p.1 p.2) P S := by
  let args := fst P S
  let candidate := snd P S
  have same := beq (coeffs_poly.comp candidate) (coeffs_poly.comp args.snd')
  exact optionGetDWithInput
    (findWithInput (test := fun (p : Stamps × Stamp) r => r.2.coeffs == p.2.2.coeffs) (fst D S) same)
    (snd D S)

theorem representativeEncoding_poly :
    ComputableInPolyTime (fun p : Stamps × Stamp => representative p.1 p.2) P S :=
  representative_poly

private theorem fixed_poly : ComputableInPolyTime fixed S C := by
  have all := bitsAllWithInput (test := fun (_ : Stamp) b => !b) coeffs_poly (bool_not.comp (snd S B))
  have lit := (fst N R).prod bit_poly
  have clauses := cons' (cons' lit (const [])) (const (encOut := C) [])
  exact all.ite clauses (const [])

private theorem links_poly :
    ComputableInPolyTime (fun p : Stamp × Stamp => links p.1 p.2) E C := by
  let l := fst S S
  let r := snd S S
  let left := l.fst'
  let right := r.fst'
  let b := bne (bit_poly.comp l) (bit_poly.comp r)
  have same := bool_and' (beq left right) (bool_not.comp b)
  have first := cons' (left.prod (const false)) (cons' (right.prod (bool_not.comp b)) (const []))
  have second := cons' (left.prod (const true)) (cons' (right.prod b) (const []))
  have h := same.ite (const (encOut := C) []) (cons' first (cons' second (const [])))
  exact h.of_enc_eq (fun p => by
    unfold links ProjectionWidth.CommonQuotient.rows
    simp only [Function.comp_apply,_root_.bne,Bool.not_not])

private theorem rowsFor_poly :
    ComputableInPolyTime (fun p : Stamps × Stamp => rowsFor p.1 p.2) P C :=
  listAppend' (fixed_poly.comp (snd D S)) (links_poly.comp ((snd D S).prod representative_poly))

theorem forest_poly : ComputableInPolyTime forest D C :=
  flatMapWithInput (f := rowsFor) id' rowsFor_poly

end CanonicalResidual.SignedAffineStamps

