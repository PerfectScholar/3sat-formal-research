import ResidualColourTileMatcherComplete
import ResidualColourTileMatcherNative
import ResidualColourTwoPortDiscoveryNative

namespace CanonicalResidual.ColourApexFold.TileScan

open TwoPortProjection (Proposal Enclosed)
open TwoPortProjection.Discovery (Cut frame available pairs component)
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

def reverse (e : Edge) : Edge := (e.2,e.1)

def orderedCuts (g : Graph) : List Edge := pairs g ++ (pairs g).map reverse

def eligibleSize (r : List Nat) : Bool := r.length == 20 || r.length == 21

def atProposal (p : Proposal) : Option Graph :=
  if eligibleSize p.2.2 then (TileMatcher.identify p).map (TileMatcher.simplify p) else none

def atSeed (p : (Cut × Graph) × Nat) : Option Graph :=
  atProposal (p.1.1.1,p.1.1.2,component (p.1.2,p.2))

def fromFrame (p : Cut × Graph) : Option Graph :=
  p.2.1.findSome? fun s => atSeed (p,s)

def fromCut (q : Cut) : Option Graph := fromFrame (q,frame q)

def scan (g : Graph) : Option Graph := (orderedCuts g).findSome? fun e => fromCut (g,e)

set_option maxHeartbeats 1000000

attribute [local irreducible] TileMatcher.identify TileMatcher.simplify in
theorem scan_exact {g h : Graph} (hit : scan g = some h) : Colourable h 3 ↔ Colourable g 3 := by
  change (orderedCuts g).findSome? (fun e => fromCut (g,e)) = some h at hit
  obtain ⟨e,_,placed⟩ := List.exists_of_findSome?_eq_some hit
  have offered' : ((frame (g,e)).1.findSome? fun s => atSeed (((g,e),frame (g,e)),s)) = some h := placed
  obtain ⟨s,_,offered⟩ := List.exists_of_findSome?_eq_some offered'
  let p : Proposal := (g,e,component (frame (g,e),s))
  change atProposal p = some h at offered
  unfold atProposal at offered
  split at offered
  · cases seen : TileMatcher.identify p with
    | none => simp [seen] at offered
    | some hole =>
      have same := Option.some.inj (by simpa only [seen,Option.map_some] using offered : some (TileMatcher.simplify p hole) = some h)
      exact same ▸ TileMatcher.simplify_exact seen
  · contradiction

theorem orderedCuts_complete {g : Graph} {e : Edge} (inside₁ : e.1 ∈ g.1) (inside₂ : e.2 ∈ g.1)
    (apart : e.1 ≠ e.2) : e ∈ orderedCuts g := by
  rcases lt_or_gt_of_ne apart with up | down
  · exact List.mem_append_left _ (TwoPortProjection.Discovery.mem_pairs.mpr ⟨inside₁,inside₂,up⟩)
  · exact List.mem_append_right _ (List.mem_map.mpr
      ⟨reverse e,TwoPortProjection.Discovery.mem_pairs.mpr ⟨inside₂,inside₁,down⟩,by cases e; rfl⟩)

theorem sizes_of_blueprints : TileBlueprint.holes.all
    (fun h => eligibleSize (TileBlueprint.retained h)) = true := by decide +kernel

private theorem region_size {p : Proposal} {hole : Nat} {move : Nat → Nat} (small : hole < 22)
    (shape : TileKeys.Renames (TileBlueprint.graph hole) (TileMask.patch p.1 p.2.1 p.2.2) move) :
    eligibleSize p.2.2 = true := by
  have len := shape.names.length_eq
  rw [List.length_map] at len
  change (0::22::TileBlueprint.retained hole).length = (p.2.1.1::p.2.1.2::p.2.2).length at len
  have eq : (TileBlueprint.retained hole).length = p.2.2.length := by simp only [List.length_cons] at len; omega
  simpa only [eligibleSize,eq] using List.all_eq_true.mp sizes_of_blueprints hole (List.mem_range.mpr small)

attribute [local irreducible] TileMatcher.identify TileMatcher.simplify in
theorem scan_complete_for_component {g : Graph} {e : Edge} {s hole : Nat} {move : Nat → Nat}
    (small : hole < 22) (seed : s ∈ (frame (g,e)).1)
    (ready : TileMatcher.meeting (g,e,component (frame (g,e),s)) = true)
    (shape : TileKeys.Renames (TileBlueprint.graph hole) (TileMask.patch g e (component (frame (g,e),s))) move)
    (first : move 0 = e.1) (last : move 22 = e.2) : scan g ≠ none := by
  let r := component (frame (g,e),s)
  let p : Proposal := (g,e,r)
  obtain ⟨closed,_⟩ := TileMatcher.meeting_exact.mp ready
  obtain ⟨found,hit⟩ := TileMatcher.identify_complete small ready shape first last
  change TileMatcher.identify p = some found at hit
  have okSize : eligibleSize r = true := region_size (p := p) small shape
  have startWorks : atSeed (((g,e),frame (g,e)),s) ≠ none := by
    change (if eligibleSize r then (TileMatcher.identify p).map (TileMatcher.simplify p) else none) ≠ none
    rw [ite_eq_left okSize,hit]
    simp
  intro absent
  change (orderedCuts g).findSome? (fun e => fromCut (g,e)) = none at absent
  have checked := List.findSome?_eq_none_iff.mp absent e (orderedCuts_complete closed.primary closed.secondary closed.distinct)
  change ((frame (g,e)).1.findSome? fun s => atSeed (((g,e),frame (g,e)),s)) = none at checked
  exact startWorks (List.findSome?_eq_none_iff.mp checked s seed)

private abbrev N := encNat
private abbrev V := encList N
private abbrev E := TileKeys.encPorts
private abbrev Es := encList E
private abbrev H := TileKeys.encNetwork
private abbrev P := encPair H (encPair E V)
private abbrev C := encPair H E
private abbrev F := encPair C H
private abbrev O := encOption H

set_option maxHeartbeats 830000

private theorem orderedCuts_poly : ComputableInPolyTime orderedCuts H Es := by
  let e := snd H E
  let base := filterWithInput (test := fun (_ : Graph) (e : Edge) => e.1 != e.2)
    (PairQuotient.pool_poly.comp ((AutarkyProfile.dedup_poly N).comp (fst V Es)))
    (bool_not.comp (beq e.fst' e.snd'))
  let swap := (snd N N).prod (fst N N)
  let pairsAndSwapped := listAppend' (id' (encIn := Es)) (mapWithInput
    (f := fun (_ : List Edge) (e : Edge) => reverse e) (id' (encIn := Es)) (swap.comp (snd Es E)))
  exact pairsAndSwapped.comp base

private theorem frame_poly : ComputableInPolyTime TwoPortProjection.Discovery.frame C H := by
  let q := fst C N
  let x := snd C N
  let endpoints := q.snd'
  let away := bool_and' (bool_not.comp (beq x endpoints.fst')) (bool_not.comp (beq x endpoints.snd'))
  let candidates := (AutarkyProfile.dedup_poly N).comp (fst H E).fst'
  let nodes := filterWithInput (test := fun (q : Cut) v => v != q.2.1 && v != q.2.2) candidates away
  exact induce_poly.comp ((fst H E).prod nodes)

attribute [local irreducible] TileMatcher.identify TileMatcher.simplify in
theorem atProposal_poly : ComputableInPolyTime atProposal P O := by
  let size := length_list_binary' (snd H (encPair E V)).snd'
  let gate := bool_or' (beq size (const (encOut := N) 20)) (beq size (const (encOut := N) 21))
  let packed := optionMapWithInput (f := TileMatcher.simplify) TileMatcher.identify_poly TileMatcher.simplify_poly
  exact gate.ite packed (const (encOut := O) none)

attribute [local irreducible] atProposal component in
private theorem atSeed_poly : ComputableInPolyTime atSeed (encPair F N) O := by
  let p := fst F N
  let labels := TwoPortProjection.Discovery.component_poly.comp (p.snd'.prod (snd F N))
  exact atProposal_poly.comp (p.fst'.fst'.prod (p.fst'.snd'.prod labels))

attribute [local irreducible] atSeed TwoPortProjection.Discovery.frame orderedCuts in
theorem scan_poly : ComputableInPolyTime scan H O := by
  let seeds := findSome_poly (offer := fun p s => atSeed (p,s)) (snd C H).fst' atSeed_poly
  let fromCut := seeds.comp ((id' (encIn := C)).prod frame_poly)
  exact findSome_poly (offer := fun g e => fromFrame ((g,e),TwoPortProjection.Discovery.frame (g,e))) orderedCuts_poly fromCut

theorem orderedCuts_polytime : ComputableInPolyTime orderedCuts H Es := orderedCuts_poly

theorem frame_polytime : ComputableInPolyTime TwoPortProjection.Discovery.frame C H := frame_poly

end CanonicalResidual.ColourApexFold.TileScan
