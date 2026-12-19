import ResidualSplitPathPairBoundary
import ResidualSplitPathBinaryAutarkyNative

namespace CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.PairBoundary

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (Names outsideRows_poly)
open TwoTerminal.SignedIncidence.Components (atSeed)
open PhaseJoin.Cofactor
open ProjectionWidth.RelativeBorder.Search (reach_poly fuel)

set_option maxHeartbeats 1800000

private abbrev N := encNat
private abbrev B := encBool
private abbrev Q := encPair N N
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev K := encList N
private abbrev Z := encList K
private abbrev E := encPair Q K
private abbrev T := encList E
private abbrev A := encPair K T
private abbrev S := encPair T Q

private theorem pairsOn_poly : ComputableInPolyTime pairsOn K (encList Q) := by
  let ctx := encPair K N
  let sub := filterWithInput (test := fun (p : Names × Nat) v => decide (p.2 < v))
    (fst K N) (binary_lt' (fst ctx N).snd' (snd ctx N))
  let form := mapWithInput (f := fun (p : Names × Nat) v => (p.2,v)) sub ((fst ctx N).snd'.prod (snd ctx N))
  exact flatMapWithInput (f := fun (ns : Names) u => (ns.filter fun v => decide (u < v)).map (u,·)) id' form

private theorem rowEntries_poly : ComputableInPolyTime rowEntries R T := by
  let names := map (fst N B)
  have entries : ComputableInPolyTime (fun ns : Names => (pairsOn ns).map (·,ns)) K T :=
    mapWithInput (f := fun (ns : Names) p => (p,ns)) pairsOn_poly ((snd K Q).prod (fst K Q))
  exact entries.comp names

theorem index_poly : ComputableInPolyTime index C T :=
  flatMapWithInput (f := fun (_ : CNF Nat) r => rowEntries r) id' (rowEntries_poly.comp (snd C R))

private theorem pairs_poly : ComputableInPolyTime pairs T (encList Q) :=
  (AutarkyProfile.dedup_poly Q).comp (map (fst Q K))

private theorem containsThird_poly : ComputableInPolyTime
    (fun p : (Index × Pair) × Nat => containsThird p.1.1 p.1.2 p.2) (encPair S N) B := by
  let input := encPair S N
  let p := (fst S N).snd'
  let v := snd S N
  let diff (side : Nat × Nat → Nat) (pick : ComputableInPolyTime side Q N) :=
    bool_not.comp (beq v (pick.comp p))
  let data := fst input E
  let e := snd input E
  let key := data.fst'.snd'
  let matching := bool_and' (beq e.fst' key) (contains e.snd' data.snd')
  let search := anyWithInput (test := fun (x : (Index × Pair) × Nat) e =>
    e.1 == x.1.2 && e.2.contains x.2) (fst S N).fst' matching
  exact bool_and' (bool_and' (diff Prod.fst (fst N N)) (diff Prod.snd (snd N N))) search

private theorem mask_poly : ComputableInPolyTime
    (fun p : (Names × Index) × Pair => mask p.1.1 p.1.2 p.2) (encPair A Q) K := by
  let ctx := encPair A Q
  let p := fst ctx N
  let parameters := p.fst'.snd'.prod p.snd'
  let check := containsThird_poly.comp (parameters.prod (snd ctx N))
  exact filterWithInput (test := fun (x : (Names × Index) × Pair) v => !containsThird x.1.2 x.2 v)
    (fst A Q).fst' (bool_not.comp check)

theorem seed_poly : ComputableInPolyTime (fun p : Trim.Query × Nat => atSeed p.1 p.2)
    (encPair Trim.encQuery N) K :=
  filterWithInput (test := fun (p : Trim.Query × Nat) v => (Blocks.reach (fuel p.1) p.1 p.2).contains v)
    (Blocks.active_poly.comp (fst Trim.encQuery N)) (contains (reach_poly.comp (fst (encPair Trim.encQuery N) N))
      (snd (encPair Trim.encQuery N) N))

private abbrev F := encPair C T

attribute [local irreducible] atSeed mask ComputableInPolyTime in
private theorem seedComponent_poly : ComputableInPolyTime
    (fun x : (CNF Nat × Index) × Pair => seedComponent x.1.1 x.1.2 x.2) (encPair F Q) K := by
  let f := (fst F Q).fst'
  let t := (fst F Q).snd'
  let p := snd F Q
  have data : ComputableInPolyTime
      (fun x : (CNF Nat × Index) × Pair => ((x.1.1.distinctVars,x.1.2),x.2))
      (encPair F Q) (encPair A Q) :=
    (((CNF.computableInPolyTime_distinctVars N).comp f).prod t).prod p
  have keep : ComputableInPolyTime
      (fun x : (CNF Nat × Index) × Pair => mask x.1.1.distinctVars x.1.2 x.2)
      (encPair F Q) K := mask_poly.comp data
  exact seed_poly.comp ((f.prod keep).prod p.fst')

attribute [local irreducible] seedComponent pairs index ComputableInPolyTime in
theorem regions_poly : ComputableInPolyTime regions C Z := by
  have found : ComputableInPolyTime
      (fun p : CNF Nat × Index => (pairs p.2).map (seedComponent p.1 p.2)) F Z :=
    mapWithInput (f := fun (p : CNF Nat × Index) e => seedComponent p.1 p.2 e)
      (pairs_poly.comp (snd C T)) seedComponent_poly
  have prepare : ComputableInPolyTime (fun f : CNF Nat => (f,index f)) C F := id'.prod index_poly
  exact ((AutarkyProfile.dedup_poly K).comp found).comp prepare

theorem selected_poly : ComputableInPolyTime selected C Z :=
  filterWithInput (test := passes) regions_poly BinaryAutarky.passes_poly

attribute [local irreducible] selected in
theorem erase_poly : ComputableInPolyTime erase C C :=
  outsideRows_poly.comp (id'.prod ((flatten N).comp selected_poly))

theorem attempt_poly : ComputableInPolyTime attempt C (encOption B) :=
  optionElimWithInput (body := fun (_ : CNF Nat) b => some b) BinaryAutarky.attempt_poly
    (BinaryAutarky.attempt_poly.comp erase_poly) ((optionSome B).comp (snd C B))

end CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.PairBoundary
