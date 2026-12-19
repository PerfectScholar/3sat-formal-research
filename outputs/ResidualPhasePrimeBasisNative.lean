import ResidualPhasePrimeBasisScan
import ResidualUnatePhaseWidthNative

namespace CanonicalResidual.ProjectionWidth.PrimeBasis

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Unate (Phases)

private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := BinarySubstitution.encCNF
private abbrev P := encPair C C
private abbrev Query := Phases × Clause Nat
private abbrev E := encPair P R
private abbrev At := Query × Clause Nat
private abbrev A := encPair E R

set_option maxHeartbeats 1500000

theorem vocabulary_poly : ComputableInPolyTime vocabulary P R := by
  let left := (flatten L).comp (fst C C)
  let right := (flatten L).comp (snd C C)
  exact (AutarkyProfile.dedup_poly L).comp (listAppend' left right)

private theorem unionRow_poly : ComputableInPolyTime (fun p : At => unionRow p.1.1 p.1.2 p.2) A R := by
  let pair := fst A L
  let node := snd A L
  let first := contains pair.fst'.snd' node
  let second := contains pair.snd' node
  exact filterWithInput (test := fun (p : At) l => p.1.2.contains l || p.2.contains l)
    (vocabulary_poly.comp (fst E R).fst') (bool_or' first second)

private theorem subset_poly : ComputableInPolyTime
    (fun p : Clause Nat × Clause Nat => p.1.all p.2.contains) (encPair R R) encBool := by
  let D := encPair R R
  exact allWithInput (fst R R) (contains (fst D L).snd' (snd D L))

theorem hits_poly : ComputableInPolyTime (fun p : CNF Nat × Clause Nat => hits p.1 p.2) (encPair C R) encBool := by
  let D := encPair C R
  let row := snd D R
  have covered := subset_poly.comp (row.prod (fst D R).snd')
  exact anyWithInput (test := fun (p : CNF Nat × Clause Nat) r => r.all p.2.contains) (fst C R) covered

private theorem rejectBoth_poly : ComputableInPolyTime (fun p : Query => rejectBoth p.1 p.2) E encBool := by
  let phase := fst P R
  let row := snd P R
  exact bool_and' (hits_poly.comp (phase.fst'.prod row)) (hits_poly.comp (phase.snd'.prod row))

private theorem remove_poly : ComputableInPolyTime (fun p : Clause Nat × Literal Nat => p.1.filter (· != p.2))
    (encPair R L) R := by
  let D := encPair R L
  let test := bool_not.comp (beq (snd D L) (fst D L).snd')
  exact filterWithInput (fst R L) test

theorem essential_poly : ComputableInPolyTime (fun p : Query => essential p.1 p.2) E encBool := by
  let state := fst E L
  let letter := snd E L
  have pruned := remove_poly.comp (state.snd'.prod letter)
  have scan := rejectBoth_poly.comp (state.fst'.prod pruned)
  exact allWithInput (test := fun (p : Query) l => !rejectBoth p.1 (p.2.filter (· != l))) (snd P R)
    (bool_not.comp scan)

private theorem wideAt_poly : ComputableInPolyTime (fun p : At => wideAt p.1.1 p.1.2 p.2) A encBool := by
  let pair := fst E R
  let q := (AutarkyProfile.dedup_poly L).comp (listAppend' pair.snd' (snd E R))
  let inspect := essential_poly.comp (pair.fst'.prod q)
  exact bool_and' (unary_lt' (const 3) ((length_list L).comp q)) inspect

private theorem scanRight_poly : ComputableInPolyTime (fun p : Query => p.1.2.any (wideAt p.1 p.2)) E encBool :=
  anyWithInput (fst P R).snd' wideAt_poly

theorem hasWide_poly : ComputableInPolyTime hasWide P encBool :=
  anyWithInput (fst C C) scanRight_poly

private theorem renderRight_poly : ComputableInPolyTime
    (fun p : Query => (p.1.2.filter (fun s => essential p.1 (unionRow p.1 p.2 s))).map (unionRow p.1 p.2)) E C := by
  let ctx := fst E R
  have test := essential_poly.comp (ctx.fst'.prod unionRow_poly)
  have survives := filterWithInput (test := fun (p : Query) s => essential p.1 (unionRow p.1 p.2 s)) (fst P R).snd' test
  exact mapWithInput (f := fun (p : Query) s => unionRow p.1 p.2 s) survives unionRow_poly

theorem render_poly : ComputableInPolyTime render P C := by
  have rows := flatMapWithInput (f := fun (p : Phases) r =>
    (p.2.filter (fun s => essential p (unionRow p r s))).map (unionRow p r)) (fst C C) renderRight_poly
  exact (AutarkyProfile.dedup_poly R).comp rows

theorem synthesize_poly : ComputableInPolyTime synthesize P (encOption C) := by
  have signs := Unate.consistent_poly.comp vocabulary_poly
  exact (bool_and' signs (bool_not.comp hasWide_poly)).ite ((optionSome C).comp render_poly) (const none)

end CanonicalResidual.ProjectionWidth.PrimeBasis

#print axioms CanonicalResidual.ProjectionWidth.PrimeBasis.hasWide_poly
#print axioms CanonicalResidual.ProjectionWidth.PrimeBasis.synthesize_poly
