import ResidualColourTilePartialBlueprint
import ResidualColourTileMatcher

namespace CanonicalResidual.ColourApexFold.TilePartialMatch

open AnchoredRefinement (Ranks refine separates separates_exact)
open TwoPortProjection (Proposal Enclosed exterior)
open TilePartialBlueprint (double doubleCuts badges missingPair)

def pack (rank : Nat) : TileKeys.Key := ((rank,0,0),0)

def asKeys (ranks : Ranks) : TileKeys.Keys := ranks.map fun r => (r.1,pack r.2)

abbrev Entry := Edge × Graph × TileKeys.Keys

def entry (p : Edge) : Entry := (p,double p,asKeys (badges p))

def catalogue : List Entry := doubleCuts.map entry

def compatible (host : Graph) (e : Edge) (measured : TileKeys.Keys) (reference : Entry) : Bool :=
  TileMatcher.verify reference.2.1 host e (TileMatcher.correspondence reference.2.2 measured)

def identify (p : Proposal) : Option Edge :=
  if TileMatcher.meeting p then
    let host := TileMask.patch p.1 p.2.1 p.2.2
    let measured := asKeys (refine host p.2.1 TilePartialBlueprint.rounds)
    (catalogue.find? (compatible host p.2.1 measured)).map Prod.fst
  else none

set_option maxHeartbeats 1000000

private theorem recovered_name {g h : Graph} {move : Nat → Nat} (rename : TileKeys.Renames g h move)
    (nodup : g.1.Nodup) (p q : Edge) (a : p.1 ∈ g.1) (b : p.2 ∈ g.1)
    (pins : (move p.1,move p.2) = q) (n : Nat) (separated : separates (refine g p n) = true)
    {x : Nat} (here : x ∈ g.1) :
    TileMatcher.decode (TileMatcher.correspondence (asKeys (refine g p n)) (asKeys (refine h q n))) x = move x := by
  let old := TileKeys.lookup 0 (refine g p n)
  let current := TileKeys.lookup 0 (refine h q n)
  have leftMap : asKeys (refine g p n) = g.1.map (fun x => (x,pack (old x))) := by
    unfold asKeys
    conv_lhs => rw [AnchoredRefinement.refine_eq_map g p n]
    simp only [List.map_map,Function.comp_def,old]
  have rightMap : asKeys (refine h q n) = h.1.map (fun x => (x,pack (current x))) := by
    unfold asKeys
    conv_lhs => rw [AnchoredRefinement.refine_eq_map h q n]
    simp only [List.map_map,Function.comp_def,current]
  have agree := AnchoredRefinement.read_rename rename a b n
  rw [pins] at agree
  have uniq : (g.1.map old).Nodup := by
    have sound := separates_exact.mp separated
    have rebuild := congrArg (List.map Prod.snd) (AnchoredRefinement.refine_eq_map g p n)
    rw [rebuild] at sound
    simpa only [List.map_map,Function.comp_def,old] using sound
  let measured := h.1.map (fun x => (x,pack (current x)))
  have present : (move x,pack (old x)) ∈ measured :=
    List.mem_map.mpr ⟨move x,rename.names.mem_iff.mp (List.mem_map_of_mem here),
      Prod.ext rfl (congrArg pack (agree x here).symm)⟩
  have name : TileMatcher.nameAt measured (pack (old x)) = move x := by
    unfold TileMatcher.nameAt
    cases hit : measured.find? (fun row => row.2 == pack (old x)) with
    | none => exact ((List.find?_eq_none.mp hit _ present) (by simp)).elim
    | some tag =>
      have beq : (tag.2 == pack (old x)) = true :=
        List.find?_some (p := fun row : Nat × TileKeys.Key => row.2 == pack (old x)) hit
      obtain ⟨y,yIn,equal⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hit)
      obtain ⟨z,zIn,moved⟩ := List.mem_map.mp (rename.names.mem_iff.mpr yIn)
      have samePacked : pack (old z) = pack (old x) := by
        rw [show old z = current (move z) from agree z zIn,moved]
        exact (congrArg Prod.snd equal).trans (beq_iff_eq.mp beq)
      have sameRank : old z = old x := congrArg (fun k : TileKeys.Key => k.1.1) samePacked
      have sameName := (List.nodup_map_iff_inj_on nodup).mp uniq z zIn x here sameRank
      exact (congrArg Prod.fst equal).symm.trans (moved.symm.trans (congrArg move sameName))
  rw [leftMap,rightMap]
  unfold TileMatcher.decode TileMatcher.correspondence
  rw [List.map_map]
  exact (TileKeys.lookup_map 0 (fun y => TileMatcher.nameAt measured (pack (old y))) here).trans name

theorem identify_complete {p : Proposal} {cut : Edge} {move : Nat → Nat}
    (permitted : cut ∈ doubleCuts) (separate : separates (badges cut) = true)
    (ready : TileMatcher.meeting p = true)
    (shape : TileKeys.Renames (double cut) (TileMask.patch p.1 p.2.1 p.2.2) move)
    (first : move 0 = p.2.1.1) (last : move 22 = p.2.1.2) : identify p ≠ none := by
  let host := TileMask.patch p.1 p.2.1 p.2.2
  let refs := asKeys (badges cut)
  let keys := asKeys (refine host p.2.1 TilePartialBlueprint.rounds)
  let m := TileMatcher.correspondence refs keys
  have agrees : ∀ x ∈ (double cut).1,TileMatcher.decode m x = move x :=
    fun _ used => recovered_name shape (TilePartialBlueprint.graph_nodup _) (0,22) p.2.1
      (TilePartialBlueprint.first _) (TilePartialBlueprint.last _) (Prod.ext first last) _ separate used
  have verifies : TileKeys.Renames (double cut) host (TileMatcher.decode m) := by
    refine ⟨?_,?_,?_⟩
    · rw [List.map_congr_left agrees]
      exact shape.names
    · intro x hx y hy equal
      exact shape.unique x hx y hy ((agrees x hx).symm.trans (equal.trans (agrees y hy)))
    · intro x hx y hy
      rw [agrees x hx,agrees y hy]
      exact shape.edges x hx y hy
  obtain ⟨closed,unique⟩ := TileMatcher.meeting_exact.mp ready
  have found : compatible host p.2.1 keys (entry cut) = true :=
    TileMatcher.verify_complete (TileMatcher.patch_nodup closed unique) verifies
      ((agrees _ (TilePartialBlueprint.first _)).trans first)
      ((agrees _ (TilePartialBlueprint.last _)).trans last)
  have listed : entry cut ∈ catalogue := List.mem_map_of_mem permitted
  rw [identify,ite_eq_left ready]
  change (catalogue.find? (compatible host p.2.1 keys)).map Prod.fst ≠ none
  cases hit : catalogue.find? (compatible host p.2.1 keys) with
  | none => exact ((List.find?_eq_none.mp hit _ listed) found).elim
  | some item => simp

theorem identify_sound {p : Proposal} {cut : Edge} (hit : identify p = some cut) :
    cut ∈ doubleCuts ∧ Enclosed p.1 p.2.1 p.2.2 ∧
      ∀ phase,TwoPortProjection.Phase (TileMask.mask p.1 p.2.2) p.2.1 p.2.2 phase := by
  unfold identify at hit
  split at hit
  · rename_i ready
    obtain ⟨closed,unique⟩ := TileMatcher.meeting_exact.mp ready
    let host := TileMask.patch p.1 p.2.1 p.2.2
    let rows := asKeys (refine host p.2.1 TilePartialBlueprint.rounds)
    change (catalogue.find? (compatible host p.2.1 rows)).map Prod.fst = some cut at hit
    cases chosen : catalogue.find? (compatible host p.2.1 rows) with
    | none => simp [chosen] at hit
    | some item =>
      have matchCut := Option.some.inj (by simpa only [chosen,Option.map_some] using hit :
        some item.1 = some cut)
      obtain ⟨c,within,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some chosen : item ∈ catalogue)
      have cHit : c = cut := matchCut
      have ⟨lo,up,hi⟩ := TilePartialBlueprint.mem_doubleCuts.mp within
      have accepted : compatible host p.2.1 rows (entry c) = true :=
        List.find?_some (p := compatible host p.2.1 rows) chosen
      obtain ⟨move,first,last⟩ := TileMatcher.verify_sound (TilePartialBlueprint.graph_nodup (missingPair c))
        (TileMatcher.patch_nodup closed unique) accepted
      refine ⟨cHit ▸ within,closed,fun phase => ?_⟩
      have canonical := TilePartialBlueprint.both_phases lo (up.trans hi)
        (omitted := missingPair c) List.mem_cons_self phase
      have transferred := (TileMatcher.models_rename move (TilePartialBlueprint.first _) (TilePartialBlueprint.last _)
        (c := 0) (d := TwoPortProjection.phaseColour phase)).mp canonical
      simpa only [TwoPortProjection.Phase,TileMask.patch,first,last] using transferred
  · contradiction

def simplified (p : Proposal) : Graph := PairQuotient.normalize (exterior p.1 p.2.2)

theorem simplified_exact {p : Proposal} {cut : Edge} (hit : identify p = some cut) :
    Colourable (simplified p) 3 ↔ Colourable p.1 3 := by
  obtain ⟨_,closed,phases⟩ := identify_sound hit
  exact TileMask.rewrite_masked_exact (same := true) (different := true) closed
    ⟨fun _ => phases true,fun _ => rfl⟩ ⟨fun _ => phases false,fun _ => rfl⟩

def project (p : Proposal) : Option Graph :=
  (identify p).map fun _ => simplified p

theorem project_exact {p : Proposal} {h : Graph} (hit : project p = some h) :
    Colourable h 3 ↔ Colourable p.1 3 := by
  cases seen : identify p with
  | none => simp [project,seen] at hit
  | some cut =>
    have eq := Option.some.inj (by simpa only [project,seen,Option.map_some] using hit :
      some (simplified p) = some h)
    exact eq ▸ simplified_exact seen

end CanonicalResidual.ColourApexFold.TilePartialMatch
