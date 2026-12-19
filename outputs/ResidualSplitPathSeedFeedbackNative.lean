import ResidualSplitPathSeedFeedback
import ResidualSplitPathSeedBoundaryNative

namespace CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.SeedFeedback

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (Names outsideRows_poly)
open TwoTerminal.SignedIncidence.Components (atSeed)
open SeedAutarky (Marks markNames trigger)
open SeedBoundary (Context)

set_option maxHeartbeats 1800000

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev K := encList N
private abbrev Z := encList K
private abbrev P := encPair N N
private abbrev E := encPair P K
private abbrev T := encList E
private abbrev G := encPair C R
private abbrev J := encPair T K
private abbrev S := encPair G J
private abbrev Input := encPair S L
private abbrev Work := encPair Input R
private abbrev Check := encPair (encPair (encPair R K) L) R

private theorem outside_poly : ComputableInPolyTime
    (fun p : Context × Marks => outside p.1 p.2) (encPair S R) K :=
  SeedBoundary.excluded_poly.comp (((fst S R).snd'.fst').prod ((map (fst N B)).comp (snd S R)))

theorem forced_poly : ComputableInPolyTime
    (fun p : ((Marks × Names) × Lit) × Clause Nat => forced p.1.1.1 p.1.1.2 p.1.2 p.2) Check B := by
  let header := fst (encPair (encPair R K) L) R
  let row := snd (encPair (encPair R K) L) R
  let q := header.snd'
  let trace := header.fst'.fst'
  let ctx := fst Check L
  let l := snd Check L
  have alternatives := bool_or' (bool_or' (beq l (q.comp ctx))
    (contains (trace.comp ctx) (SeedAutarky.negate_poly.comp l)))
    (contains (header.fst'.snd'.comp ctx) l.fst')
  have all := allWithInput (test := fun (p : ((Marks × Names) × Lit) × Clause Nat) l =>
      l == p.1.2 || p.1.1.1.contains l.negate || p.1.1.2.contains l.1) row alternatives
  exact bool_and' (bool_and' (contains row q) (SeedAutarky.trigger_poly.comp (trace.prod row))) all

attribute [local irreducible] outside ComputableInPolyTime in
theorem grow_poly : ComputableInPolyTime
    (fun p : Context × Marks => grow p.1 p.2) (encPair S R) R := by
  let prepared := encPair (encPair S R) K
  let item := encPair prepared L
  let state := (fst prepared L).fst'
  let q := snd prepared L
  let outer := fst item R
  let ref := state.snd'.prod (fst prepared L).snd'
  have rowTest := forced_poly.comp (((ref.prod q).comp outer).prod (snd item R))
  have someRow := anyWithInput (test := fun (x : ((Context × Marks) × Names) × Lit) r =>
    forced x.1.1.2 x.1.2 x.2 r) state.fst'.fst'.fst' rowTest
  have next := filterWithInput (test := fun (p : (Context × Marks) × Names) q =>
    p.1.2.contains q || p.1.1.1.1.any (forced p.1.2 p.2 q))
    (fst (encPair S R) K).fst'.fst'.snd' (bool_or' (contains state.snd' q) someRow)
  exact next.comp (id'.prod outside_poly)

attribute [local irreducible] grow ComputableInPolyTime in
theorem close_poly : ComputableInPolyTime
    (fun p : Context × Lit => close p.1 p.2) Input R := by
  let parent := fst S L
  let vertices := parent.fst'.snd'
  have start : ComputableInPolyTime (fun p : Context × Lit => initial p.1 p.2) Input R :=
    filterWithInput (test := fun (p : Context × Lit) l => l == p.2) vertices
      (beq (snd Input L) (fst Input L).snd')
  let rounds := (length_list L).comp vertices
  have growth (ctx : Context) (s : Marks) :
      (R (grow ctx s)).length ≤ (R s).length + (R ctx.1.2).length :=
    (length_encList_sublist L (grow_sublist ctx s)).trans (Nat.le_add_left ..)
  exact iterateWith_of_bounded_growth (step := grow) parent rounds start grow_poly
    vertices.polyBounded_length (fun p s => growth p.1 s)

private theorem impossible_poly : ComputableInPolyTime
    (fun p : Context × Marks => impossible p.1 p.2) (encPair S R) B := by
  let ctx := encPair S R
  let data := ((map (fst N B)).comp (snd S R)).prod outside_poly
  have hit := anyWithInput (test := fun (p : Names × Names) v => p.2.contains v)
    (fst K K) (contains (fst (encPair K K) N).snd' (snd (encPair K K) N))
  exact bool_or' (SeedAutarky.clash_poly.comp (snd S R)) (hit.comp data)

attribute [local irreducible] close atSeed SeedBoundary.mask impossible ComputableInPolyTime in
theorem component_poly : ComputableInPolyTime (fun p : Context × Lit => component p.1 p.2) Input K := by
  let original := fst Input R
  let src := original.fst'
  let seen := snd Input R
  let marks := (map (fst N B)).comp seen
  have data : ComputableInPolyTime
      (fun p : (Context × Lit) × Marks => (p.1.1.2.2,p.1.1.2.1,markNames p.2))
      Work (encPair K J) := src.snd'.snd'.prod (src.snd'.fst'.prod marks)
  let withMask := src.fst'.fst'.prod (SeedBoundary.mask_poly.comp data)
  have discover : ComputableInPolyTime
      (fun p : (Context × Lit) × Marks =>
        atSeed (p.1.1.1.1,SeedBoundary.mask p.1.1.2.2 p.1.1.2.1 (markNames p.2)) p.1.2.1)
      Work K := PairBoundary.seed_poly.comp (withMask.prod original.snd'.fst')
  exact ((impossible_poly.comp (src.prod seen)).ite (const []) discover).comp (id'.prod close_poly)

attribute [local irreducible] component SeedBoundary.setup ComputableInPolyTime in
theorem regions_poly : ComputableInPolyTime regions C Z :=
  ((AutarkyProfile.dedup_poly K).comp
    (mapWithInput (f := component) (fst G J).snd' component_poly)).comp SeedBoundary.setup_poly

theorem selected_poly : ComputableInPolyTime selected C Z :=
  filterWithInput (test := passes) regions_poly BinaryAutarky.passes_poly

attribute [local irreducible] selected in
theorem erase_poly : ComputableInPolyTime erase C C :=
  outsideRows_poly.comp (id'.prod ((flatten N).comp selected_poly))

theorem attempt_poly : ComputableInPolyTime attempt C (encOption B) :=
  optionElimWithInput (body := fun (_ : CNF Nat) b => some b) SeedBoundary.attempt_poly
    (SeedBoundary.attempt_poly.comp erase_poly) ((optionSome B).comp (snd C B))

end CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.SeedFeedback
