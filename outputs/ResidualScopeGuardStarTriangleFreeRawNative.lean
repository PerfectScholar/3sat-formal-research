import ResidualScopeGuardStarTriangleFreeRawSharedPads
import ResidualBinaryBankTernaryTripleNative

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads.Raw

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Padding (Gadget freshName pad)

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev N := encNat
private abbrev B := encBool
private abbrev O := encOption C

set_option maxHeartbeats 1800000
set_option maxRecDepth 15500

private theorem tagged_poly : ComputableInPolyTime tagged L B :=
  beq (binary_mod' (fst N B) (const 4)) (const 3)

private theorem attachment_poly : ComputableInPolyTime attachment R B :=
  allWithInput (test := fun (_ : Clause Nat) l => tagged l) id' (tagged_poly.comp (snd R L))

private theorem body_poly : ComputableInPolyTime body C C :=
  filter (bool_not.comp attachment_poly)

private theorem attachments_poly : ComputableInPolyTime attachments C C :=
  filter attachment_poly

private theorem colourOf_poly (g : Gadget) : ComputableInPolyTime (colourOf g) L N :=
  binary_div' (binary_div' (fst N B) (const 4)) (const g.bound)

private theorem isPort_poly (g : Gadget) : ComputableInPolyTime (isPort g) L B :=
  beq (binary_mod' (binary_div' (fst N B) (const 4)) (const g.bound)) (const g.port.1)

private theorem colourList_poly (g : Gadget) : ComputableInPolyTime (colours g) C (encList N) :=
  (AutarkyProfile.dedup_poly N).comp ((map (colourOf_poly g)).comp ((filter tagged_poly).comp (flatten L)))

private theorem pad_poly (g : Gadget) : ComputableInPolyTime (pad g) N C := by
  let ctx := fst (encPair N R) L
  let atom := snd (encPair N R) L
  have fresh := binary_add' (binary_mul' (const 4)
    (binary_add' (binary_mul' (const g.bound) ctx.fst') atom.fst')) (const 3)
  exact mapWithInput (f := fun k r => r.relabel (freshName g k)) (const g.formula)
    (mapWithInput (f := fun (p : Nat × Clause Nat) (l : Literal Nat) =>
      (freshName g p.1 l.1,l.2)) (snd N R) (fresh.prod atom.snd'))

private theorem expected_poly (g : Gadget) : ComputableInPolyTime (expected g) C C :=
  flatMapWithInput (f := fun (_ : CNF Nat) k => pad g k) (colourList_poly g)
    ((pad_poly g).comp (snd C N))

private theorem covers_poly : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => covers p.1 p.2)
    (encPair C C) B :=
  allWithInput (test := fun (p : CNF Nat × CNF Nat) r => p.2.contains r) (fst C C)
    (contains (fst (encPair C C) R).snd' (snd (encPair C C) R))

theorem check_poly (g : Gadget) : ComputableInPolyTime (check g) C B := by
  have tagOK : ComputableInPolyTime (allowed g) L B :=
    bool_or' (bool_not.comp tagged_poly) (isPort_poly g)
  have rowOK : ComputableInPolyTime (fun r : Clause Nat => r.all (allowed g)) R B :=
    allWithInput (test := fun (_ : Clause Nat) l => allowed g l) id' (tagOK.comp (snd R L))
  have valid : ComputableInPolyTime (fun f : CNF Nat => (body f).all (fun r => r.all (allowed g))) C B :=
    allWithInput (test := fun (_ : CNF Nat) r => r.all (allowed g)) body_poly (rowOK.comp (snd C R))
  have needed := (expected_poly g).comp body_poly
  exact bool_and' (bool_and' valid (covers_poly.comp (needed.prod attachments_poly)))
    (covers_poly.comp (attachments_poly.prod needed))

private theorem rewriteRow_poly (g : Gadget) :
    ComputableInPolyTime (rewriteRow g) R (encOption R) := by
  have literal : ComputableInPolyTime (fun l : Literal Nat => tagged l && l.2 != g.port.2) L B :=
    bool_and' tagged_poly (bool_not.comp (beq (snd N B) (const g.port.2)))
  have satisfied := anyWithInput (test := fun (_ : Clause Nat) l => tagged l && l.2 != g.port.2)
    id' (literal.comp (snd R L))
  exact satisfied.ite (const none) ((optionSome R).comp (filter (bool_not.comp tagged_poly)))

theorem strip_poly (g : Gadget) : ComputableInPolyTime (strip g) C C :=
  CanonicalResidual.BinaryBankHull.LearnedFrame.TernaryTriples.filterMapWith (model := fun (_ : CNF Nat) r => rewriteRow g r)
    id' ((rewriteRow_poly g).comp (snd C R))

theorem extract_poly (g : Gadget) : ComputableInPolyTime (extract g) C O :=
  (check_poly g).ite ((optionSome C).comp ((strip_poly g).comp body_poly)) (const none)


end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads.Raw

