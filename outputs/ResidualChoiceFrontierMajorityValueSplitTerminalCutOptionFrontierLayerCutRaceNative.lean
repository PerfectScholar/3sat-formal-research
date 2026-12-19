import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutRace
import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.Race

open SignedSharing (encForm)
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1550000

private abbrev N := encNat
private abbrev V := encList N
private abbrev B := encBool
private abbrev E := encPair N N
private abbrev Q := encPair encForm E
private abbrev F := encPair Q (encPair V (encList E))
private abbrev S := encPair V (encPair V V)
private abbrev L := encPair V S

private theorem winners_poly :
    ComputableInPolyTime (fun p : List Nat × State => winners p.1 p.2.1 p.2.2.1 p.2.2.2) L V := by
  let p := (fst L N).snd'
  let v := snd L N
  have keep := contains p.snd'.snd' v
  have claimed := contains p.fst' v
  have excluded := bool_not.comp (contains p.snd'.fst' v)
  exact filterWithInput (test := fun (p : List Nat × State) v =>
    p.2.2.2.contains v || (p.2.1.contains v && !p.2.2.1.contains v))
    (fst V S) (bool_or' keep (bool_and' claimed excluded))

theorem step_poly :
    ComputableInPolyTime (fun p : Frame × State => step p.1 p.2) (encPair F S) S := by
  let f := fst F S
  let s := snd F S
  have h := grow_poly.comp (f.prod s.fst')
  have l := grow_poly.comp (f.prod s.snd'.fst')
  have w := winners_poly.comp (f.snd'.fst'.prod (h.prod s.snd'))
  exact h.prod (l.prod w)

private theorem step_size (f : Frame) (s : State) :
    (S (step f s)).length ≤ (S s).length + (5 * (V f.2.1).length + 2) := by
  have high := length_encList_sublist N (grow_sublist f s.1)
  have low := length_encList_sublist N (grow_sublist f s.2.1)
  have owners := length_encList_sublist N (winners_sublist f.2.1 (grow f s.1) s.2.1 s.2.2)
  change (V (grow f s.1)).length ≤ (V f.2.1).length at high
  change (V (grow f s.2.1)).length ≤ (V f.2.1).length at low
  change (V (winners f.2.1 (grow f s.1) s.2.1 s.2.2)).length ≤ (V f.2.1).length at owners
  simp only [S,step,length_encPair]
  omega

theorem finds_poly : ComputableInPolyTime finds Q B := by
  let vertices := Ports.Closure.keys_poly
  let pins := snd encForm E
  have high := cons' pins.fst' (const ([] : List Nat))
  have low := cons' pins.snd' (const ([] : List Nat))
  have initial : ComputableInPolyTime (fun q : Query => start (frame q)) Q S :=
    high.prod (low.prod high)
  have fuel := (length_list N).comp vertices
  have size := (PolyBounded.const 5).mul vertices.polyBounded_length |>.add (PolyBounded.const 2)
  have loop := iterateWith_of_bounded_growth (step := step) frame_poly fuel initial step_poly size
    (fun q s => step_size (frame q) s)
  have win := loop.snd'.snd'
  exact (passes_poly.comp (id'.prod win)).of_enc_eq (fun _ => by unfold finds run; rfl)

theorem solve_poly :
    ComputableInPolyTime (fun p : Nat × Query => solve p.1 p.2) (encPair encUnary Q) (encOption B) :=
  (finds_poly.comp (snd encUnary Q)).ite (const (some true)) LayerCut.solve_poly

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.Race
