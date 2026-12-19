import ResidualBinarySaturationPaddingMatching
import ResidualChainMatchingLayoutNative
import ResidualAffineEmptyThreeRecoveryNative
import ResidualScopeGuardStarTriangleFreeNative
import ResidualBinaryBankTernaryTripleNative

namespace CanonicalResidual.LocalBinary.PaddingMatching

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree
open CanonicalResidual.AffineEmptyThreeEncoding.Recovery (even readPadding_poly)
open ChainMatching.Layout (sameLits sameLits_poly)

set_option maxHeartbeats 1800000
attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev U := encUnary
private abbrev N := encNat
private abbrev B := encBool
private abbrev I := encPair C U

private theorem name_poly (j : Nat) : ComputableInPolyTime (fun i => address i j) U N :=
  binary_add' (binary_mul' (const 4)
    (binary_add' (binary_mul' (const 3) unary_to_binary) (const j))) (const 1)

private theorem marker_poly : ComputableInPolyTime marker U R := by
  let literal (j : Nat) := (name_poly j).prod (const (encOut := B) true)
  exact cons' (literal 0) (cons' (literal 1) (cons' (literal 2) (const [])))

private theorem hasMarker_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => hasMarker p.1 p.2) I B := by
  let q := fst I R
  let r := snd I R
  exact anyWithInput (test := fun (p : CNF Nat × Nat) row => sameLits (marker p.2) row)
    (fst C U) (sameLits_poly.comp ((marker_poly.comp q.snd').prod r))

private theorem sourceLit_poly : ComputableInPolyTime sourceLit R L := by
  let f := fst R L
  let l := snd R L
  have evenPoly : ComputableInPolyTime even L B := beq (binary_mod' (fst N B) (const 2)) (const 0)
  let found := findWithInput (test := fun (_ : Clause Nat) lit => even lit) id' (evenPoly.comp l)
  let selected := optionGetDWithInput found (const (0,false))
  exact ((binary_div' (fst N B) (const 2)).prod (snd N B)).comp selected

private theorem occurrence_poly (j : Nat) :
    ComputableInPolyTime (fun p : CNF Nat × Nat => readOccurrence p.1 p.2 j) I L := by
  let ctx := fst I R
  let target := (name_poly j).comp ctx.snd'
  let found := findWithInput (test := fun (p : CNF Nat × Nat) row => row.contains (address p.2 j,false))
    (fst C U) (contains (snd I R) (target.prod (const false)))
  exact sourceLit_poly.comp (optionGetDWithInput found (const []))

theorem readMiddle_poly : ComputableInPolyTime readMiddle C C := by
  let indices := unary_range' ((length_list L).comp (flatten L))
  let decoded := cons' (occurrence_poly 0) (cons' (occurrence_poly 1) (cons' (occurrence_poly 2) (const [])))
  exact CanonicalResidual.BinaryBankHull.LearnedFrame.TernaryTriples.filterMapWith
    (model := fun (f : CNF Nat) i => if hasMarker f i then
      some [readOccurrence f i 0,readOccurrence f i 1,readOccurrence f i 2] else none)
    indices (hasMarker_poly.ite ((optionSome R).comp decoded) (const none))

theorem candidate_poly : ComputableInPolyTime candidate C C := readPadding_poly.comp readMiddle_poly

theorem covers_poly : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => covers p.1 p.2) (encPair C C) B := by
  let P := encPair C C
  let Q := encPair P R
  let q := fst Q R
  let s := snd Q R
  have findRow := anyWithInput (test := fun (p : (CNF Nat × CNF Nat) × Clause Nat) row => sameLits p.2 row)
    (fst C C |>.comp (fst P R)) (sameLits_poly.comp (q.snd'.prod s))
  exact allWithInput (test := fun (p : CNF Nat × CNF Nat) row => p.1.any (sameLits row))
    (snd C C) findRow

private theorem certifies_poly (g : Padding.Gadget) :
    ComputableInPolyTime (fun p : CNF Nat × CNF Nat => certifies g p.1 p.2) (encPair C C) B := by
  let mid := AffineEmptyThreeEncoding.Padding.padded_poly.comp (snd C C)
  let check := EUThreeSAT.computableInPolyTime_syntaxCheck.comp mid
  let expected := (Encoding.encode_poly g).comp mid
  exact bool_and' check (covers_poly.comp ((fst C C).prod expected))

theorem rejects_poly (g : Padding.Gadget) : ComputableInPolyTime (rejects g) C B :=
  bool_and' (ChainMatching.reject_poly.comp candidate_poly)
    ((certifies_poly g).comp (id'.prod candidate_poly))

theorem run_poly (g : Padding.Gadget) : ComputableInPolyTime (run g) C (encOption B) :=
  (rejects_poly g).ite (const (some false)) ThreePin.run_poly

#print axioms readMiddle_poly
#print axioms run_poly

end CanonicalResidual.LocalBinary.PaddingMatching
