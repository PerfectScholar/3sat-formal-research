import ResidualAffineEmptyThreeRecovery
import ResidualAffineEmptyThreePaddingNative
import ResidualChainMatchingNative
import ResidualSharedAffineBinaryProbeNative

namespace CanonicalResidual.AffineEmptyThreeEncoding.Recovery

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure

set_option maxHeartbeats 1100000
set_option maxRecDepth 20000
attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev I := encPair C U

private theorem slot_poly (i : Nat) : ComputableInPolyTime (fun r => slot r i) R L :=
  EUThreeSAT.computableInPolyTime_literalAt i

private theorem unscale_poly : ComputableInPolyTime unscale L L :=
  (binary_div' (fst N B) (const 2)).prod (snd N B)

private theorem link_poly : ComputableInPolyTime link U N :=
  binary_add' (binary_mul' (const 4) unary_to_binary) (const 1)

private theorem pad_poly : ComputableInPolyTime pad U N :=
  binary_add' (binary_mul' (const 4) unary_to_binary) (const 3)

private theorem leftPart_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => leftPart p.1 p.2) I R := by
  let found := findWithInput (test := fun (p : CNF Nat × Nat) r => leftHit p.2 r) (fst C U)
    (beq ((slot_poly 2).comp (snd I R)) ((link_poly.comp (fst I R).snd').prod (const true)))
  exact optionGetDWithInput found (const [])

private theorem rightPart_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => rightPart p.1 p.2) I R := by
  let index := (fst I R).snd'
  let starts := beq ((slot_poly 0).comp (snd I R)) ((link_poly.comp index).prod (const false))
  let ends := beq ((slot_poly 2).comp (snd I R)) ((pad_poly.comp index).prod (const true))
  let found := findWithInput (test := fun (p : CNF Nat × Nat) r => rightHit p.2 r) (fst C U) (bool_and' starts ends)
  exact optionGetDWithInput found (const [])

private theorem readEntry_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => readEntry p.1 p.2) I R := by
  let pull (i : Nat) := unscale_poly.comp (slot_poly i)
  exact cons' ((pull 0).comp leftPart_poly) (cons' ((pull 1).comp leftPart_poly)
    (cons' ((pull 1).comp rightPart_poly) (const [])))

theorem readEncoding_poly : ComputableInPolyTime readEncoding C C :=
  mapWithInput (f := fun f i => readEntry f i) (unary_range' (unary_div' (length_list R) (const 3))) readEntry_poly

private theorem even_poly : ComputableInPolyTime even L B := beq (binary_mod' (fst N B) (const 2)) (const 0)

private theorem representative_poly : ComputableInPolyTime representative R B := by
  let a := slot_poly 0
  let b := slot_poly 1
  exact bool_or' (even_poly.comp a) (bool_and' a.snd' (bool_or' (even_poly.comp b) b.snd'))

private theorem readPadded_poly : ComputableInPolyTime readPadded R R := by
  let at1 := unscale_poly.comp (slot_poly 1)
  let unit := cons' (unscale_poly.comp (slot_poly 2)) (const ([] : Clause Nat))
  exact (even_poly.comp (slot_poly 0)).ite (map unscale_poly)
    ((even_poly.comp (slot_poly 1)).ite (cons' at1 unit) unit)

theorem readPadding_poly : ComputableInPolyTime readPadding C C := (map readPadded_poly).comp (filter representative_poly)

private theorem contained_poly : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => p.1.all p.2.contains)
    (encPair C C) B :=
  allWithInput (fst C C) (contains (fst (encPair C C) R).snd' (snd (encPair C C) R))

theorem sameRows_poly : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => sameRows p.1 p.2) (encPair C C) B :=
  bool_and' contained_poly (contained_poly.comp ((snd C C).prod (fst C C)))

private theorem verify_poly : ComputableInPolyTime (fun p : CNF Nat × CNF Nat × CNF Nat => verify p.1 p.2.1 p.2.2)
    (encPair C (encPair C C)) B := by
  let raw := fst C (encPair C C)
  let middle := (snd C (encPair C C)).fst'
  let source := (snd C (encPair C C)).snd'
  let first := sameRows_poly.comp (raw.prod (encode_poly.comp middle))
  let second := sameRows_poly.comp (middle.prod (Padding.padded_poly.comp source))
  exact bool_and' (bool_and' (EUThreeSAT.computableInPolyTime_syntaxCheck.comp middle) first) second

theorem recover_poly : ComputableInPolyTime recover C (encOption C) := by
  let source := readPadding_poly.comp readEncoding_poly
  let check := verify_poly.comp (id'.prod (readEncoding_poly.prod source))
  exact check.ite ((optionSome C).comp source) (const none)

theorem rejects_poly : ComputableInPolyTime rejects C B := by
  let replay := optionElimWithInput (body := fun (_ : CNF Nat) g => ChainMatching.reject g)
    recover_poly (const false) (ChainMatching.reject_poly.comp (snd C C))
  exact replay.of_enc_eq (fun f => by cases yes : recover f <;> simp [rejects,yes])

theorem run_poly : ComputableInPolyTime run C (encOption B) :=
  rejects_poly.ite (const (some false)) AffineFeedback.run_poly

end CanonicalResidual.AffineEmptyThreeEncoding.Recovery
