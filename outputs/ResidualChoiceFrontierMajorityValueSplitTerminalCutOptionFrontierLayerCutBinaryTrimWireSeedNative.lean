import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimWireSeed

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.WireSeed

open SignedSharing (Form Triple encForm encTriple)
open Merge (Edges)
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1750000

private abbrev N := encNat
private abbrev E := encPair N N
private abbrev G := encList E
private abbrev T := encTriple
private abbrev F := encForm
private abbrev Q := encPair F E
private abbrev B := encBool
private abbrev O := encOption B
private abbrev X := encPair F T

attribute [local irreducible] Wires.wire Components.solve trim BinaryTrim.solve

theorem wires_poly : ComputableInPolyTime Wires.wires F G := by
  let p := fst X T
  let r := snd X T
  have found := Wires.wire_poly.comp (p.snd'.prod r)
  have candidates := filterWithInput (test := fun (p : Form × Triple) t => Wires.wire p.2 t)
    (fst F T) found
  have turn : ComputableInPolyTime (fun p : (Form × Triple) × Triple => edge p.1.2.1 p.2.1)
      (encPair X T) E := edge_poly.comp (p.snd'.fst'.prod r.fst')
  have each := mapWithInput (f := fun (p : Form × Triple) t => edge p.2.1 t.1) candidates turn
  have all := flatMapWithInput
    (f := fun (f : Form) r => (f.filter (Wires.wire r)).map fun s => edge r.1 s.1) id' each
  exact (AutarkyProfile.dedup_poly E).comp all

theorem enrich_poly : ComputableInPolyTime enrich Q Q := by
  let add : ComputableInPolyTime equalityRow E T := (fst N N).prod ((snd N N).prod (snd N N))
  let rows := fst F E
  have append := ((map add).comp wires_poly).comp rows
  exact (listAppend' rows append).prod (snd F E)

theorem solve_poly (cap : Nat) : ComputableInPolyTime (solve cap) Q O := by
  have localDecide := (Components.solve_poly cap).comp (trim_poly.comp enrich_poly)
  have check := optionElimWithInput (body := fun (_ : Query) (b : Bool) => some b)
    localDecide (BinaryTrim.solve_poly cap) ((optionSome B).comp (snd Q B))
  exact check.of_enc_eq (fun q => by cases h : Components.solve cap (trim (enrich q)) <;> simp [solve,h])

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.WireSeed
