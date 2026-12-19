import ResidualChoiceFrontierMajorityValueSplitTerminalCutPortsNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports

open SignedSharing (Form Triple encForm)
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

theorem body_unique {f : Form} {ports : Ends} {a b : Names} {r : Triple}
    (ha : a ∈ parts f ports) (hb : b ∈ parts f ports) (ra : r ∈ body f a) (rb : r ∈ body f b) :
    a = b := by
  obtain ⟨x,inRow,inB⟩ := (touches_exact ..).mp (List.mem_filter.mp rb).2
  obtain ⟨_,notFirst,notSecond⟩ := parts_interior hb inB
  have inA := ((parts_closed ha r ra x inRow).resolve_right (fun h => h.elim notFirst notSecond))
  exact parts_disjoint ha hb inA inB

def discover (f : Form) (ports : Ends) (seed : Nat) : Names :=
  flood (interiorGraph f ports) (interiorNames f ports) seed

theorem discover_valid {f : Form} {ports : Ends} {seed : Nat} (inside : seed ∈ interiorNames f ports) :
    discover f ports seed ∈ parts f ports ∧ Closed f ports (discover f ports seed) := by
  have seen := parts_exact.mpr ⟨seed,inside,rfl⟩
  exact ⟨seen,parts_closed seen⟩

def replaceFound (q : Query) (ports : Ends) (seed : Nat) : Query :=
  if (interiorNames q.1 ports).contains seed then tryReplace q ports (discover q.1 ports seed)
  else q

theorem replaceFound_pinned (q : Query) (ports : Ends) (seed : Nat) :
    Pinned (replaceFound q ports seed) ↔ Pinned q := by
  unfold replaceFound
  split
  · exact tryReplace_pinned ..
  · rfl

set_option maxHeartbeats 1400000

private abbrev N := encNat
private abbrev E := encPair N N
private abbrev K := encList N
private abbrev Q := encPair encForm E
private abbrev X := encPair Q (encPair E N)

theorem discover_poly : ComputableInPolyTime (fun p : (Form × Ends) × Nat => discover p.1.1 p.1.2 p.2)
    (encPair Q N) K := by
  let q := fst Q N
  let prep := (interiorGraph_poly.prod interiorNames_poly).comp q
  exact (flood_poly.comp (prep.prod (snd Q N))).of_enc_eq (fun _ => rfl)

theorem replaceFound_poly : ComputableInPolyTime (fun p : Query × Ends × Nat =>
    replaceFound p.1 p.2.1 p.2.2) X Q := by
  let src := fst Q (encPair E N)
  let region := snd Q (encPair E N)
  let draft := src.fst'.prod region.fst'
  have available := interiorNames_poly.comp draft
  have selected := discover_poly.comp (draft.prod region.snd')
  have known := tryReplace_poly.comp (src.prod (region.fst'.prod selected))
  exact ((contains available region.snd').ite known src).of_enc_eq (fun _ => rfl)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports
