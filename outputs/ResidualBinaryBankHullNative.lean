import ResidualBinaryBankHullPair
import ResidualHornPairNative

namespace CanonicalResidual.BinaryBankHull

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PairProjection (Input outsideRows)

set_option maxHeartbeats 800000

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev Vs := encList N
private abbrev Fs := encList C
private abbrev F := encPair Fs R
private abbrev Q := encPair C R
private abbrev X := PairProjection.encInput
private abbrev P := encPair N N
private abbrev O := encOption C

theorem names_poly : ComputableInPolyTime names Fs Vs :=
  (CNF.computableInPolyTime_distinctVars N).comp (ComputableInPolyTime.flatten R)

theorem catalogue_poly : ComputableInPolyTime catalogue Fs C :=
  (PairProjectionSupport.lists_poly L 2).comp (PairProjectionSupport.alphabet_poly.comp names_poly)

private theorem singleton_poly : ComputableInPolyTime (fun r : Clause Nat => ([r] : CNF Nat)) R C :=
  cons' id' (const (encOut := C) [])

theorem entails_poly : ComputableInPolyTime (fun q : Banks × Clause Nat => entails q.1 q.2) F B := by
  have run := JointPivot.implies_poly.comp ((snd F C).prod (singleton_poly.comp (fst F C).snd'))
  exact allWithInput (test := fun (q : Banks × Clause Nat) g => JointPivot.implies (g,[q.2]))
    (fst Fs R) run

theorem hull_poly : ComputableInPolyTime hull Fs C :=
  filterWithInput (test := entails) catalogue_poly entails_poly

theorem exactCheck_poly : ComputableInPolyTime exactCheck Fs B :=
  JointPhaseCover.covers_poly.comp (hull_poly.prod id')

private theorem unitCovers_poly : ComputableInPolyTime
    (fun q : CNF Nat × Clause Nat => unitCovers q.1 q.2) Q B := by
  have unit : ComputableInPolyTime (fun l : Literal Nat => ([l] : Clause Nat)) L R :=
    cons' id' (const (encOut := R) [])
  exact anyWithInput (test := fun (q : CNF Nat × Clause Nat) l => q.1.contains [l])
    (snd C R) (contains (fst Q L).fst' (unit.comp (snd Q L)))

private theorem keep_poly : ComputableInPolyTime (fun q : CNF Nat × Clause Nat => keep q.1 q.2) Q B := by
  have notTaut := bool_not.comp (HornPair.tautology_poly.comp (snd C R))
  have small := unary_le' ((length_list L).comp (snd C R)) (const (encOut := U) 1)
  exact bool_and' notTaut (bool_or' small (bool_not.comp unitCovers_poly))

theorem compact_poly : ComputableInPolyTime compact C C :=
  (contains id' (const (encOut := R) [])).ite (const (encOut := C) [[]])
    (filterWithInput (test := keep) id' keep_poly)

attribute [local irreducible] hull exactCheck compact in
theorem summary_poly : ComputableInPolyTime summary Fs O :=
  exactCheck_poly.ite ((optionSome C).comp (compact_poly.comp hull_poly)) (const none)

theorem tryLocal_poly : ComputableInPolyTime tryLocal X O :=
  optionElimWithInput (body := PairExactRow.accept) (summary_poly.comp JointPivot.pool_poly)
    (const none) PairExactRow.accept_poly

theorem framed_poly : ComputableInPolyTime framed X Fs := by
  let pair := fst X C
  let bank := snd X C
  exact mapWithInput (f := fun (p : Input) g => outsideRows p ++ g) JointPivot.pool_poly
    (listAppend' (PairProjection.outsideRows_poly.comp pair) bank)

theorem tryFramed_poly : ComputableInPolyTime tryFramed X O :=
  ((computableInPolyTime_all_length_le 2).comp PairProjection.outsideRows_poly).ite
    (summary_poly.comp framed_poly) (const none)

theorem solveFramed_poly : ComputableInPolyTime solveFramed X (encOption B) :=
  optionMapWithInput (f := fun (_ : Input) g => TwoSAT.solve g) tryFramed_poly
    (TwoSAT.computableInPolyTime_solve.comp (snd X C))

theorem pick_poly : ComputableInPolyTime pick C (encOption P) :=
  findWithInput (test := fun f p => (tryLocal (f,p)).isSome)
    PairUniversalErase.pairs_poly (optionIsSome tryLocal_poly)

attribute [local irreducible] pick tryLocal in
theorem step_poly : ComputableInPolyTime step C C := by
  have chosen : ComputableInPolyTime (fun p : Input => (tryLocal p).elim p.1 id) X C :=
    optionElimWithInput (body := fun (_ : Input) g => g) tryLocal_poly (fst C P) (snd X C)
  exact optionElimWithInput (body := fun f p => (tryLocal (f,p)).elim f id) pick_poly id' chosen

end CanonicalResidual.BinaryBankHull
