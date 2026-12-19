import ResidualSplitPathSeedBoundary
import ResidualSplitPathPairBoundaryNative
import ResidualSeedAutarkyNative

namespace CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.SeedBoundary

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (Names outsideRows_poly)
open TwoTerminal.SignedIncidence.Components (atSeed)

set_option maxHeartbeats 1550000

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

theorem setup_poly : ComputableInPolyTime setup C S :=
  SeedAutarky.setup_poly.prod (PairBoundary.index_poly.prod (CNF.computableInPolyTime_distinctVars N))

private theorem tracedPair_poly : ComputableInPolyTime (fun p : Names × Item => tracedPair p.1 p.2)
    (encPair K E) B := by
  let ns := fst K E
  let pair := (snd K E).fst'
  exact bool_and' (contains ns pair.fst') (contains ns pair.snd')

private theorem thirds_poly : ComputableInPolyTime thirds E K := by
  let pair := (fst E N).fst'
  let v := snd E N
  exact filterWithInput (test := isThird) (snd P K)
    (bool_and' (bool_not.comp (beq v pair.fst')) (bool_not.comp (beq v pair.snd')))

theorem excluded_poly : ComputableInPolyTime (fun p : Index × Names => excluded p.1 p.2)
    (encPair T K) K := by
  let src := encPair T K
  let ns := (fst src E).snd'
  let item := snd src E
  let found := filterWithInput (test := fun (p : Index × Names) e => tracedPair p.2 e)
    (fst T K) (tracedPair_poly.comp (ns.prod item))
  exact flatMapWithInput (f := fun (_ : Index × Names) e => thirds e) found (thirds_poly.comp item)

private theorem keep_poly : ComputableInPolyTime (fun p : Names × Names => keep p.1 p.2)
    (encPair K K) K := by
  let src := encPair K K
  exact filterWithInput (test := fun (p : Names × Names) v => !p.2.contains v)
    (fst K K) (bool_not.comp (contains (fst src N).snd' (snd src N)))

attribute [local irreducible] excluded ComputableInPolyTime in
theorem mask_poly : ComputableInPolyTime (fun p : Names × (Index × Names) => mask p.1 p.2.1 p.2.2)
    (encPair K J) K :=
  keep_poly.comp ((fst K J).prod (excluded_poly.comp (snd K J)))

attribute [local irreducible] SeedAutarky.traceOn atSeed mask ComputableInPolyTime in
theorem component_poly : ComputableInPolyTime (fun p : Context × Lit => component p.1 p.2) Input K := by
  let context := fst S L
  have trace : ComputableInPolyTime (fun p : Context × Lit => SeedAutarky.traceOn p.1.1 p.2) Input R :=
    SeedAutarky.traceOn_poly.comp (context.fst'.prod (snd S L))
  let original := fst Input R
  let src := original.fst'
  let marks := (map (fst N B)).comp (snd Input R)
  have data : ComputableInPolyTime
      (fun p : (Context × Lit) × SeedAutarky.Marks => (p.1.1.2.2,p.1.1.2.1,SeedAutarky.markNames p.2))
      Work (encPair K J) := src.snd'.snd'.prod (src.snd'.fst'.prod marks)
  let withMask := src.fst'.fst'.prod (mask_poly.comp data)
  have find : ComputableInPolyTime
      (fun p : (Context × Lit) × SeedAutarky.Marks =>
        atSeed (p.1.1.1.1,mask p.1.1.2.2 p.1.1.2.1 (SeedAutarky.markNames p.2)) p.1.2.1)
      Work K := PairBoundary.seed_poly.comp (withMask.prod original.snd'.fst')
  exact (((SeedAutarky.clash_poly.comp (snd Input R)).ite (const []) find).comp (id'.prod trace))

attribute [local irreducible] component setup ComputableInPolyTime in
theorem regions_poly : ComputableInPolyTime regions C Z :=
  ((AutarkyProfile.dedup_poly K).comp
    (mapWithInput (f := component) (fst G J).snd' component_poly)).comp setup_poly

theorem selected_poly : ComputableInPolyTime selected C Z :=
  filterWithInput (test := passes) regions_poly BinaryAutarky.passes_poly

attribute [local irreducible] selected in
theorem erase_poly : ComputableInPolyTime erase C C :=
  outsideRows_poly.comp (id'.prod ((flatten N).comp selected_poly))

theorem attempt_poly : ComputableInPolyTime attempt C (encOption B) :=
  optionElimWithInput (body := fun (_ : CNF Nat) b => some b) PairBoundary.attempt_poly
    (PairBoundary.attempt_poly.comp erase_poly) ((optionSome B).comp (snd C B))

end CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.SeedBoundary
