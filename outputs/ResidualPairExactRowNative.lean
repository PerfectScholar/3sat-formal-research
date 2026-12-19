import ResidualPairExactRow
import ResidualUniqueAutarky

namespace CanonicalResidual.PairExactRow

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 790000

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev B := encBool
private abbrev Fs := encList C
private abbrev S := encPair Fs R
private abbrev X := PairProjection.encInput
private abbrev I := encPair X R
private abbrev OC := encOption C
private abbrev ORow := encOption R

theorem covered_poly (n : Nat) : ComputableInPolyTime (covered n) S B :=
  (PairCoveredErase.scan_poly n).comp ((const (encOut := C) []).prod id')

theorem descend_poly (n : Nat) : ComputableInPolyTime (descend n) S R := by
  induction n with
  | zero => exact snd Fs R
  | succ n ih =>
    let before := fst S R
    let bank := before.fst'
    let acc := before.snd'
    let advance := ((tail (encA := C)).comp bank).prod (listAppend' acc (snd S R))
    let bankHead := (headD (encA := C) (encL := Fs) ([[]] : CNF Nat)).comp (fst Fs R)
    have choice := findWithInput (test := fun (q : Search) r =>
      !covered n (q.1.tail,q.2 ++ r)) bankHead (bool_not.comp ((covered_poly n).comp advance))
    exact optionElimWithInput (body := fun (q : Search) r => descend n (q.1.tail,q.2 ++ r))
      choice (snd Fs R) (ih.comp advance)

theorem blocker_poly : ComputableInPolyTime blocker X ORow := by
  let input := JointPivot.pool_poly.prod (const (encOut := R) [])
  exact (((covered_poly 4).ite (const (encOut := ORow) none)
    ((optionSome R).comp (descend_poly 4))).comp input)

private theorem unitCNF_poly : ComputableInPolyTime (fun l : Literal Nat => ([[l]] : CNF Nat)) L C :=
  cons' (cons' id' (const (encOut := R) [])) (const (encOut := C) [])

theorem literalCovers_poly :
    ComputableInPolyTime (fun q : PairProjection.Input × Literal Nat => literalCovers q.1 q.2)
      (encPair X L) B :=
  JointPhaseCover.covers_poly.comp ((unitCNF_poly.comp (snd X L)).prod
    (JointPivot.pool_poly.comp (fst X L)))

theorem recover_poly :
    ComputableInPolyTime (fun q : PairProjection.Input × Clause Nat => recover q.1 q.2) I R :=
  filterWithInput (test := fun (q : PairProjection.Input × Clause Nat) l => literalCovers q.1 l)
    ((AutarkyProfile.dedup_poly L).comp (snd X R))
    (literalCovers_poly.comp ((fst I L).fst'.prod (snd I L)))

private theorem singleton_poly : ComputableInPolyTime (fun r : Clause Nat => ([r] : CNF Nat)) R C :=
  cons' id' (const (encOut := C) [])

theorem entailsRecovered_poly :
    ComputableInPolyTime (fun q : PairProjection.Input × Clause Nat => entailsRecovered q.1 q.2) I B := by
  have test := JointPivot.implies_poly.comp ((snd I C).prod (singleton_poly.comp (fst I C).snd'))
  exact allWithInput (test := fun (q : PairProjection.Input × Clause Nat) g =>
    JointPivot.implies (g,[q.2])) (JointPivot.pool_poly.comp (fst X R)) test

attribute [local irreducible] recover entailsRecovered in
theorem verify_poly :
    ComputableInPolyTime (fun q : PairProjection.Input × Clause Nat => verify q.1 q.2) I OC := by
  have someRow := (optionSome C).comp (singleton_poly.comp (snd X R))
  exact (entailsRecovered_poly.ite someRow (const (encOut := OC) none)).comp ((fst X R).prod recover_poly)

attribute [local irreducible] blocker verify in
theorem summarize_poly : ComputableInPolyTime summarize X OC :=
  optionElimWithInput (body := verify) blocker_poly (const (encOut := OC) (some [])) verify_poly

end CanonicalResidual.PairExactRow
