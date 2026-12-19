import ResidualPairCoveredEraseClosure
import ResidualPairUniversalEraseNative

namespace CanonicalResidual.PairCoveredErase

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 760000

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev N := encNat
private abbrev B := encBool
private abbrev P := encPair N N
private abbrev X := encPair C P
private abbrev Fs := encList C
private abbrev Q := encPair C (encPair Fs R)

theorem scan_poly (n : Nat) : ComputableInPolyTime (scan n) Q B := by
  let base := fst C (encPair Fs R)
  let remain := (snd C (encPair Fs R)).fst'
  let joined := (snd C (encPair Fs R)).snd'
  induction n with
  | zero => exact CoveredPivot.coveredPair_poly.comp (base.prod joined)
  | succ n ih =>
    let state := fst Q R
    let row := snd Q R
    let advance := (base.comp state).prod (((tail (encA := C)).comp (remain.comp state)).prod
      (listAppend' (joined.comp state) row))
    exact allWithInput (test := fun (p : Query) r => scan n (p.1,p.2.1.tail,p.2.2 ++ r))
      ((headD (encA := C) (encL := Fs) ([[]] : CNF Nat)).comp remain) (ih.comp advance)

theorem safe_poly : ComputableInPolyTime safe X B :=
  (scan_poly 4).comp (PairProjection.outsideRows_poly.prod (JointPivot.pool_poly.prod (const [])))

theorem pick_poly : ComputableInPolyTime pick C (encOption P) :=
  findWithInput (test := fun (f : CNF Nat) p => safe (f,p)) PairUniversalErase.pairs_poly safe_poly

attribute [local irreducible] pick in
theorem step_poly : ComputableInPolyTime step C C :=
  optionElimWithInput (body := fun (f : CNF Nat) p => PairProjection.outsideRows (f,p)) pick_poly id' PairProjection.outsideRows_poly

theorem closure_poly : ComputableInPolyTime closure C C :=
  iterate (length_list R) id' step_poly PolyBounded.self
    (fun f i _ => length_encList_sublist R (rounds_sublist f i))

end CanonicalResidual.PairCoveredErase
