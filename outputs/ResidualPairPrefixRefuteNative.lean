import ResidualPairPrefixRefuteBatch
import ResidualPairCoveredEraseNative
import ResidualProbeNative

namespace CanonicalResidual.PairPrefixRefute

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 800000

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev N := encNat
private abbrev B := encBool
private abbrev P := encPair N N
private abbrev X := PairProjection.encInput
private abbrev Fs := encList C
private abbrev Q := encPair C (encPair Fs R)
private abbrev F := encPair C X
abbrev encPicks := encList P
abbrev encBatch := encPair C encPicks

theorem assumptions_poly : ComputableInPolyTime assumptions R C := by
  have flipped := (fst N B).prod (bool_not.comp (snd N B))
  exact map (cons' flipped (const (encOut := R) []))

theorem closes_poly (d : Nat) :
    ComputableInPolyTime (fun p : CNF Nat × Clause Nat => closes d p.1 p.2) (encPair C R) B := by
  have conditioned := listAppend' (fst C R) (assumptions_poly.comp (snd C R))
  refine (CoveredPivot.coveredPair_poly.ite (const true) ((Probe.scan_poly d).comp conditioned)).of_enc_eq ?_
  rintro ⟨f,r⟩
  cases test : CoveredPivot.coveredPair f r <;> simp [closes,test]

theorem scan_poly (d n : Nat) : ComputableInPolyTime (scan d n) Q B := by
  let base := fst C (encPair Fs R)
  let remain := (snd C (encPair Fs R)).fst'
  let joined := (snd C (encPair Fs R)).snd'
  let close := (closes_poly d).comp (base.prod joined)
  induction n with
  | zero => exact close
  | succ n ih =>
    let state := fst Q R
    let row := snd Q R
    let advance := (base.comp state).prod (((tail (encA := C)).comp (remain.comp state)).prod
      (listAppend' (joined.comp state) row))
    have traverse := allWithInput (test := fun (p : PairCoveredErase.Query) r =>
        scan d n (p.1,p.2.1.tail,p.2.2 ++ r))
      ((headD (encA := C) (encL := Fs) ([[]] : CNF Nat)).comp remain) (ih.comp advance)
    exact close.ite (const true) traverse

theorem safeAgainst_poly (d : Nat) :
    ComputableInPolyTime (fun p : CNF Nat × PairProjection.Input => safeAgainst d p.1 p.2) F B :=
  (scan_poly d 4).comp ((fst C X).prod ((JointPivot.pool_poly.comp (snd C X)).prod (const [])))

theorem safe_poly (d : Nat) : ComputableInPolyTime (safe d) X B :=
  (safeAgainst_poly d).comp (PairProjection.outsideRows_poly.prod id')

theorem scope_poly : ComputableInPolyTime scope encPicks (encList N) := by
  let names := cons' (fst N N) (cons' (snd N N) (const (encOut := encList N) []))
  exact flatMapWithInput (f := fun (_ : Picks) (p : Nat × Nat) => [p.1,p.2])
    (id' (encIn := encPicks)) (names.comp (snd encPicks P))

theorem retained_poly :
    ComputableInPolyTime (fun p : CNF Nat × Picks => retained p.1 p.2) encBatch C :=
  UniformAutarky.erase_poly.comp ((fst C encPicks).prod (scope_poly.comp (snd C encPicks)))

theorem batchReady_poly (d : Nat) :
    ComputableInPolyTime (fun p : CNF Nat × Picks => batchReady d p.1 p.2) encBatch B := by
  let context := encPair C encBatch
  have inspect := (safeAgainst_poly d).comp (((fst context P).fst').prod
    (((fst context P).snd'.fst').prod (snd context P)))
  have scanAll := allWithInput (test := fun (p : CNF Nat × (CNF Nat × Picks)) q =>
      safeAgainst d p.1 (p.2.1,q)) (snd C encBatch).snd' inspect
  exact scanAll.comp (retained_poly.prod id')

theorem batch_poly (d : Nat) :
    ComputableInPolyTime (fun p : CNF Nat × Picks => batch d p.1 p.2) encBatch C :=
  (batchReady_poly d).ite retained_poly (fst C encPicks)

end CanonicalResidual.PairPrefixRefute
