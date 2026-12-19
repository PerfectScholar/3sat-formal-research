import ResidualColourTilePartialMatchNative
import ResidualColourTileScan

namespace CanonicalResidual.ColourApexFold.TilePartialScan

open TwoPortProjection (Proposal)
open TwoPortProjection.Discovery (Cut frame component)
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

def parts (g : Graph) : List (List Nat) :=
  (g.1.map fun s => component (g,s)).dedup

theorem component_listed {g : Graph} {s : Nat} (present : s ∈ g.1) :
    component (g,s) ∈ parts g :=
  List.mem_dedup.mpr (List.mem_map_of_mem present)

def joined (a b : List Nat) : List Nat := (a ++ b).dedup

def accept (p : Proposal) : Option Graph :=
  if p.2.2.length == 19 then TilePartialMatch.project p else none

abbrev FrameParts := Cut × List (List Nat)

def tryPair (p : (FrameParts × List Nat) × List Nat) : Option Graph :=
  accept (p.1.1.1.1,p.1.1.1.2,joined p.1.2 p.2)

def withFirst (p : FrameParts × List Nat) : Option Graph :=
  p.1.2.findSome? fun b => tryPair (p,b)

def fromParts (p : FrameParts) : Option Graph :=
  p.2.findSome? fun a => withFirst (p,a)

def atCut (q : Cut) : Option Graph := fromParts (q,parts (frame q))

def scan (g : Graph) : Option Graph := (TileScan.orderedCuts g).findSome? fun e => atCut (g,e)

set_option maxHeartbeats 1000000

attribute [local irreducible] TilePartialMatch.project in
theorem scan_exact {g h : Graph} (hit : scan g = some h) : Colourable h 3 ↔ Colourable g 3 := by
  change (TileScan.orderedCuts g).findSome? (fun e => atCut (g,e)) = some h at hit
  obtain ⟨e,_,found⟩ := List.exists_of_findSome?_eq_some hit
  let p : FrameParts := ((g,e),parts (frame (g,e)))
  change p.2.findSome? (fun a => withFirst (p,a)) = some h at found
  obtain ⟨a,_,left⟩ := List.exists_of_findSome?_eq_some found
  change p.2.findSome? (fun b => tryPair ((p,a),b)) = some h at left
  obtain ⟨b,_,checked⟩ := List.exists_of_findSome?_eq_some left
  change accept (g,e,joined a b) = some h at checked
  unfold accept at checked
  split at checked
  · exact TilePartialMatch.project_exact checked
  · contradiction

attribute [local irreducible] TilePartialMatch.project TilePartialMatch.identify in
theorem scan_complete_for_union {g : Graph} {e hole : Edge} {a b : List Nat} {move : Nat → Nat}
    (reference : hole ∈ TilePartialBlueprint.doubleCuts)
    (separate : AnchoredRefinement.separates (TilePartialBlueprint.badges hole) = true)
    (firstBlock : a ∈ parts (frame (g,e))) (secondBlock : b ∈ parts (frame (g,e)))
    (size : (joined a b).length = 19) (ready : TileMatcher.meeting (g,e,joined a b) = true)
    (shape : TileKeys.Renames (TilePartialBlueprint.double hole) (TileMask.patch g e (joined a b)) move)
    (left : move 0 = e.1) (right : move 22 = e.2) : scan g ≠ none := by
  let p : FrameParts := ((g,e),parts (frame (g,e)))
  have valid := (TileMatcher.meeting_exact.mp ready).1
  have recognized := TilePartialMatch.identify_complete reference separate ready shape left right
  have offered : tryPair ((p,a),b) ≠ none := by
    change accept (g,e,joined a b) ≠ none
    rw [accept,ite_eq_left (beq_iff_eq.mpr size)]
    unfold TilePartialMatch.project
    cases seen : TilePartialMatch.identify (g,e,joined a b) with
    | none => exact (recognized seen).elim
    | some pick => simp
  intro absent
  change (TileScan.orderedCuts g).findSome? (fun e => atCut (g,e)) = none at absent
  have cut := List.findSome?_eq_none_iff.mp absent e
    (TileScan.orderedCuts_complete valid.primary valid.secondary valid.distinct)
  change p.2.findSome? (fun a => withFirst (p,a)) = none at cut
  have one := List.findSome?_eq_none_iff.mp cut a firstBlock
  change p.2.findSome? (fun b => tryPair ((p,a),b)) = none at one
  exact offered (List.findSome?_eq_none_iff.mp one b secondBlock)

private abbrev N := encNat
private abbrev V := encList N
private abbrev Vs := encList V
private abbrev E := TileKeys.encPorts
private abbrev H := TileKeys.encNetwork
private abbrev P := encPair H (encPair E V)
private abbrev C := encPair H E
private abbrev F := encPair C Vs
private abbrev O := encOption H

attribute [local irreducible] component in
theorem parts_poly : ComputableInPolyTime parts H Vs := by
  let all := mapWithInput (f := fun (g : Graph) s => component (g,s))
    (fst V (encList E)) TwoPortProjection.Discovery.component_poly
  exact (AutarkyProfile.dedup_poly V).comp all

attribute [local irreducible] TilePartialMatch.project in
private theorem accept_poly : ComputableInPolyTime accept P O := by
  let r := (snd H (encPair E V)).snd'
  let gate := beq (length_list_binary' r) (const (encOut := N) 19)
  exact gate.ite TilePartialMatch.project_poly (const (encOut := O) none)

attribute [local irreducible] accept in
private theorem tryPair_poly : ComputableInPolyTime tryPair (encPair (encPair F V) V) O := by
  let z := fst (encPair F V) V
  let q := z.fst'.fst'
  let a := z.snd'
  let b := snd (encPair F V) V
  let r := (AutarkyProfile.dedup_poly N).comp (listAppend' a b)
  exact accept_poly.comp (q.fst'.prod (q.snd'.prod r))

attribute [local irreducible] tryPair parts TwoPortProjection.Discovery.frame TileScan.orderedCuts in
theorem scan_poly : ComputableInPolyTime scan H O := by
  let partList := (fst F V).snd'
  let one := findSome_poly (offer := fun u r => tryPair (u,r)) partList tryPair_poly
  let two := findSome_poly (offer := fun u r => withFirst (u,r)) (snd C Vs) one
  let built := parts_poly.comp TileScan.frame_polytime
  let attempt := two.comp ((id' (encIn := C)).prod built)
  exact findSome_poly (offer := fun g e => atCut (g,e)) TileScan.orderedCuts_polytime attempt

end CanonicalResidual.ColourApexFold.TilePartialScan
