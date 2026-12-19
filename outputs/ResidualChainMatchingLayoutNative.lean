import ResidualChainMatchingLayout
import ResidualChainMatchingNative

namespace CanonicalResidual.ChainMatching.Layout

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 940000
set_option maxRecDepth 20000
attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev N := encNat
private abbrev Ns := encList N
private abbrev U := encUnary
private abbrev B := encBool
private abbrev P := encPair Ns R

private theorem size_poly (n : Nat) : ComputableInPolyTime (fun r : Clause Nat => r.length == n) R B :=
  beq (length_list L) (const (encOut := U) n)

theorem units_poly : ComputableInPolyTime units C R := (flatten L).comp (filter (size_poly 1))

private theorem keep_poly : ComputableInPolyTime (fun p : Clause Nat × Clause Nat => keep p.1 p.2) (encPair R R) B := by
  let short := (unary_le' (length_list L) (const 1)).comp (snd R R)
  let hit := anyWithInput (test := fun (p : Clause Nat × Clause Nat) l => p.1.contains l)
    (snd R R) (contains (fst (encPair R R) L).fst' (snd (encPair R R) L))
  exact bool_or' short (bool_not.comp hit)

theorem clean_poly : ComputableInPolyTime clean C C := by
  let test := keep_poly.comp ((fst (encPair R C) R).fst'.prod (snd (encPair R C) R))
  let scan := filterWithInput (test := fun (p : Clause Nat × CNF Nat) r => keep p.1 r) (snd R C) test
  exact scan.comp (units_poly.prod id')

theorem flags_poly : ComputableInPolyTime flags C Ns := by
  let triples := (flatten L).comp (filter (size_poly 3))
  let neg := (filter (bool_not.comp (snd N B))).comp triples
  exact (map (fst N B)).comp (listAppend' units_poly neg)

private theorem readLeft_poly : ComputableInPolyTime readLeft R L := by
  let scan := findWithInput (test := fun (_ : Clause Nat) (l : Literal Nat) => !l.2) (id' (encIn := R))
    (bool_not.comp (snd R L).snd')
  exact optionGetDWithInput scan (const (encOut := L) (0,false))

private theorem readTicket_poly : ComputableInPolyTime (fun p : List Nat × Clause Nat => readTicket p.1 p.2) P L := by
  let label := snd P L
  let listed := contains (fst P L).fst' label.fst'
  let found := findWithInput (test := fun (p : List Nat × Clause Nat) l => l.2 && !p.1.contains l.1)
    (snd Ns R) (bool_and' label.snd' (bool_not.comp listed))
  exact optionGetDWithInput found (const (0,false))

private theorem readFlag_poly : ComputableInPolyTime (fun p : List Nat × Clause Nat => readFlag p.1 p.2) P L := by
  let label := snd P L
  let listed := contains (fst P L).fst' label.fst'
  let found := findWithInput (test := fun (p : List Nat × Clause Nat) l => l.2 && p.1.contains l.1)
    (snd Ns R) (bool_and' label.snd' listed)
  exact optionGetDWithInput found (const (0,false))

private theorem ordered_poly : ComputableInPolyTime (fun p : List Nat × Clause Nat => ordered p.1 p.2) P R :=
  cons' (readLeft_poly.comp (snd Ns R)) (cons' readTicket_poly (cons' readFlag_poly (const [])))

private theorem subset_poly : ComputableInPolyTime (fun p : Clause Nat × Clause Nat => p.1.all p.2.contains)
    (encPair R R) B :=
  allWithInput (fst R R) (contains (fst (encPair R R) L).snd' (snd (encPair R R) L))

theorem sameLits_poly : ComputableInPolyTime (fun p : Clause Nat × Clause Nat => sameLits p.1 p.2)
    (encPair R R) B :=
  bool_and' subset_poly (subset_poly.comp ((snd R R).prod (fst R R)))

attribute [local irreducible] ordered sameLits in
theorem orient_poly : ComputableInPolyTime (fun p : List Nat × Clause Nat => orient p.1 p.2) P R := by
  let r := snd Ns R
  let checked := sameLits_poly.comp (r.prod ordered_poly)
  exact (bool_and' (size_poly 3 |>.comp r) checked).ite ordered_poly r

attribute [local irreducible] orient flags in
theorem layout_poly : ComputableInPolyTime layout C C := by
  let args := (fst (encPair Ns C) R).fst'.prod (snd (encPair Ns C) R)
  let scan := mapWithInput (f := fun (p : List Nat × CNF Nat) r => orient p.1 r) (snd Ns C) (orient_poly.comp args)
  exact scan.comp (flags_poly.prod id')

attribute [local irreducible] layout clean OrientedLinkBatch.Reduction.prepare in
theorem prepare_poly : ComputableInPolyTime prepare C C :=
  layout_poly.comp (clean_poly.comp OrientedLinkBatch.Reduction.prepare_poly)

attribute [local irreducible] prepare ChainMatching.reject OrientedLinkBatch.Reduction.run in
theorem run_poly : ComputableInPolyTime run C (encOption B) :=
  (ChainMatching.reject_poly.comp prepare_poly).ite (const (some false)) OrientedLinkBatch.Reduction.run_poly

end CanonicalResidual.ChainMatching.Layout
