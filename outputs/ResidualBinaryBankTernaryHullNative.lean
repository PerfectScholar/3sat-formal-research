import ResidualBinaryBankTernaryHull
import ResidualBinaryBankFactoringNative
import ResidualPhaseHornHullNative

namespace CanonicalResidual.BinaryBankHull.TernaryHull

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ProjectionWidth

set_option maxHeartbeats 1050000
set_option maxRecDepth 13500

attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev B := encBool
private abbrev P := encPair C C
private abbrev Ch := encList P
private abbrev D := encPair R Ch
private abbrev H := encPair Ch C
abbrev encBanks := Factoring.encBanks
private abbrev E := encPair encBanks H
private abbrev Q := encPair E R
private abbrev O := encOption B
private abbrev Ans := encList O

theorem chart_poly : ComputableInPolyTime chart encBanks Ch :=
  Factoring.table_poly.comp (catalogue_poly.prod id')

theorem supported_poly : ComputableInPolyTime (fun p : Factoring.Chart × Clause Nat => supported p.1 p.2)
    (encPair Ch R) B := by
  let X := encPair Ch C
  let Y := encPair X P
  have hit := anyWithInput (test := fun p : (Factoring.Chart × CNF Nat) × (CNF Nat × CNF Nat) =>
      fun r => p.2.2.contains r)
    (fst X P).snd' (contains (fst Y R).snd'.snd' (snd Y R))
  have all := allWithInput (test := fun p : Factoring.Chart × CNF Nat =>
      fun e : CNF Nat × CNF Nat => p.2.any (fun r => e.2.contains r))
    (fst Ch C) hit
  exact all.comp ((fst Ch R).prod ((PairProjectionSupport.lists_poly L 2).comp (snd Ch R)))

theorem emit_poly : ComputableInPolyTime emit D C := by
  exact filterWithInput (test := fun (p : Clause Nat × Factoring.Chart) r => supported p.2 r)
    ((PairProjectionSupport.lists_poly L 3).comp (fst R Ch))
    (supported_poly.comp ((fst D R).snd'.prod (snd D R)))

theorem input_poly : ComputableInPolyTime input encBanks D :=
  (PairProjectionSupport.alphabet_poly.comp names_poly).prod chart_poly

theorem prepare_poly : ComputableInPolyTime
    (fun d : Banks × (Clause Nat × Factoring.Chart) => prepare d.1 d.2)
    (encPair encBanks D) E := by
  let body := snd encBanks D
  exact (fst encBanks D).prod (body.snd'.prod (emit_poly.comp body))

theorem short_cut_poly : ComputableInPolyTime (fun p : Factoring.Chart × Clause Nat => shortCut p.1 p.2)
    (encPair Ch R) B := by
  let A := encPair Ch R
  exact anyWithInput (test := fun (p : Factoring.Chart × Clause Nat) r => supported p.1 r)
    ((PairProjectionSupport.lists_poly L 3).comp (snd Ch R))
    (supported_poly.comp ((fst A R).fst'.prod (snd A R)))

private theorem guard_poly : ComputableInPolyTime (fun p : Query => blocked p.1.2.1 p.2) Q B := by
  let row := snd E R
  exact bool_or' (bool_not.comp (Unate.consistent_poly.comp row))
    (short_cut_poly.comp ((fst E R).snd'.fst'.prod row))

attribute [local irreducible] HornHull.query blocked in
theorem leaf_poly : ComputableInPolyTime leaf Q O := by
  have decide : ComputableInPolyTime (fun p : Query => HornHull.query p.1.2.2 p.2) Q O :=
    HornHull.query_poly.comp ((fst E R).snd'.snd'.prod (snd E R))
  unfold leaf
  exact guard_poly.ite (const (some false)) decide

private theorem merge_poly : ComputableInPolyTime merge Ans O := by
  let hasYes := contains (id' (encIn := Ans)) (const (some true))
  let allNo := allWithInput (test := fun (_ : List (Option Bool)) m => m == some false)
    id' (beq (snd Ans O) (const (some false)))
  exact hasYes.ite (const (some true)) (allNo.ite (const (some false)) (const none))

private theorem descend_poly : ComputableInPolyTime (fun p : Query × Clause Nat => descend p.1 p.2)
    (encPair Q R) Q := by
  let prior := fst Q R
  let remaining := prior.fst'.fst'
  let rest := (tail (encA := C)).comp remaining
  exact (rest.prod prior.fst'.snd').prod (listAppend' prior.snd' (snd Q R))

private theorem choices_poly : ComputableInPolyTime (fun p : Query => p.1.1.headD [[]]) Q C :=
  (headD (encA := C) (encL := encBanks) ([[]] : CNF Nat)).comp (fst E R).fst'

theorem scan_poly (n : Nat) : ComputableInPolyTime (scan n) Q O := by
  induction n with
  | zero => exact leaf_poly
  | succ n ih =>
    have split := merge_poly.comp (mapWithInput (f := fun (p : Query) r => scan n (descend p r))
      choices_poly (ih.comp descend_poly))
    exact guard_poly.ite (const (some false)) split

theorem valid_poly : ComputableInPolyTime valid encBanks B := by
  have few := unary_le' (length_list C) (const (encOut := encUnary) 4)
  have binary : ComputableInPolyTime (fun fs : Banks => fs.all (Factoring.widthOK 2)) encBanks B :=
    allWithInput (test := fun (_ : Banks) f => Factoring.widthOK 2 f) id'
      ((computableInPolyTime_all_length_le 2).comp (snd encBanks C))
  exact bool_and' few binary

private theorem prepared_poly : ComputableInPolyTime (fun fs => prepare fs (input fs)) encBanks E :=
  prepare_poly.comp (id'.prod input_poly)

private theorem offer_poly : ComputableInPolyTime (fun ctx : Context => scan 4 (ctx,[])) E O :=
  (scan_poly 4).comp (id'.prod (const (encOut := R) []))

private theorem keep_poly : ComputableInPolyTime keep E (encOption C) :=
  (beq offer_poly (const (some false))).ite ((optionSome C).comp (snd encBanks H).snd') (const none)

theorem check_poly : ComputableInPolyTime check encBanks O :=
  valid_poly.ite (offer_poly.comp prepared_poly) (const none)

theorem synth_poly : ComputableInPolyTime synth encBanks (encOption C) :=
  valid_poly.ite (keep_poly.comp prepared_poly) (const none)

end CanonicalResidual.BinaryBankHull.TernaryHull
