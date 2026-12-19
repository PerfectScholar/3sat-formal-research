import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourThreePortRun

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.ThreePort

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ColourApexFold (Edge induce_poly)
open ColourApexFold.TwoPortProjection (indexedColour_poly properIndexed_poly paletteWords)
open ColourApexFold.TwoPortProjection.Discovery (pairs_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxRecDepth 16000
set_option maxHeartbeats 3500000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev V := encList N
private abbrev Vs := encList V
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev T := encPair N E
private abbrev H := encPair V Es
private abbrev G := encList H
private abbrev K := encPair B N
private abbrev P := encPair H (encPair T K)
private abbrev Q := encPair H T
private abbrev R := encPair H V
private abbrev O := encOption B
private abbrev Os := encList O

private theorem pins_poly : ComputableInPolyTime pins T V := by
  let t := id' (encIn := T)
  exact cons' t.fst' (cons' t.snd'.fst' (cons' t.snd'.snd' (const (encOut := V) [])))

private theorem at_two_poly : ComputableInPolyTime atTwo T E :=
  (fst N E).prod (snd N E).fst'

private theorem outside_names_poly :
    ComputableInPolyTime (fun p : ColourGraph × List Nat => outsideNames p.1 p.2) R V := by
  let names := (CanonicalResidual.AutarkyProfile.dedup_poly N).comp (fst H V).fst'
  let state := fst R N
  let item := snd R N
  exact filterWithInput (test := fun (p : ColourGraph × List Nat) v => !p.2.contains v)
    names (bool_not.comp (contains state.snd' item))

private theorem regions_poly :
    ComputableInPolyTime (fun p : ColourGraph × List Nat => regions p.1 p.2) R Vs :=
  cons' (const (encOut := V) []) (ColourApexFold.TilePartialScan.parts_poly.comp
    (induce_poly.comp ((fst H V).prod outside_names_poly)))

private theorem blocks_poly : ComputableInPolyTime blocks Q G := by
  let q := fst H T
  let boundary := pins_poly.comp (snd H T)
  let menu := (q.prod boundary)
  let key := fst (encPair R Vs) V
  let part := snd (encPair R Vs) V
  let make := induce_poly.comp (key.fst'.fst'.prod (listAppend' key.fst'.snd' part))
  let capture := mapWithInput (f := fun (p : (ColourGraph × List Nat) × List (List Nat)) vs =>
    block p.1.1 p.1.2 vs) (snd R Vs) make
  exact capture.comp ((id' (encIn := R)).prod regions_poly) |>.comp menu

private theorem free_for_poly :
    ComputableInPolyTime (fun p : ColourGraph × Triple => freeFor p.1 p.2) Q V := by
  let t := snd H T
  let names := cons' t.fst' (cons' t.snd'.fst' (const (encOut := V) []))
  exact outside_names_poly.comp ((fst H T).prod names)

private theorem check_word_poly : ComputableInPolyTime
    (fun p : LocalInput × List Nat => checkWord p.1 p.2) (encPair P V) B := by
  let p := fst P V
  let w := snd P V
  let t := p.snd'.fst'
  let k := p.snd'.snd'
  let e := at_two_poly.comp t
  let labels := (zip N N).comp ((free_for_poly.comp (p.fst'.prod t)).prod w)
  let labelQuery := e.prod (k.fst'.prod labels)
  let source := (p.fst'.prod (e.prod k.fst')).prod labels
  let checked := properIndexed_poly.comp source
  let actual := indexedColour_poly.comp (labelQuery.prod t.snd'.snd')
  let expected := binary_mod' k.snd' (const (encOut := N) 3)
  exact bool_and' checked (beq actual expected)

theorem capped_poly (cap : Nat) : ComputableInPolyTime (capped cap) P O := by
  let p := id' (encIn := P)
  let names := free_for_poly.comp (p.fst'.prod p.snd'.fst')
  let size := binary_le' (length_list_binary' names) (const (encOut := N) (cap+1))
  let passes := anyWithInput (test := checkWord) (const (encOut := Vs) (paletteWords (cap+1))) check_word_poly
  exact (size.ite ((optionSome B).comp passes) (const (encOut := O) none)).of_enc_eq
    (fun q => by
      by_cases small : (freeFor q.1 q.2.1).length ≤ cap+1 <;> simp [capped,small,Function.comp_apply])

private theorem collect_poly (want : Bool) : ComputableInPolyTime (collect want) Os O := by
  let present := contains (id' (encIn := Os)) (const (encOut := O) (some want))
  let a := snd Os O
  let every := allWithInput (test := fun (_ : List (Option Bool)) x => x == some (!want))
    (id' (encIn := Os)) (beq a (const (encOut := O) (some (!want))))
  exact present.ite (const (encOut := O) (some want))
    (every.ite (const (encOut := O) (some (!want))) (const (encOut := O) none))

private theorem on_blocks_poly {check : LocalCheck} (time : ComputableInPolyTime check P O) :
    ComputableInPolyTime (fun p : Triple × List ColourGraph => onBlocks check p.1 p.2) (encPair T G) O := by
  let state := encPair T G
  let pick := encPair state K
  let query := fst pick H
  let graph := snd pick H
  let call := time.comp (graph.prod (query.fst'.fst'.prod query.snd'))
  let within := mapWithInput (f := fun (u : (Triple × List ColourGraph) × PinCode) g => check (g,u.1.1,u.2))
    (fst state K).snd' call
  let phase := (collect_poly false).comp within
  let answers := mapWithInput (f := fun (p : Triple × List ColourGraph) k =>
    collect false (p.2.map fun g => check (g,p.1,k))) (const (encOut := encList K) codes) phase
  exact (collect_poly true).comp answers

private theorem solve_at_poly {check : LocalCheck} (time : ComputableInPolyTime check P O) :
    ComputableInPolyTime (solveAt check) Q O :=
  (on_blocks_poly time).comp ((snd H T).prod blocks_poly)

private theorem select_third_poly :
    ComputableInPolyTime (fun q : ColourGraph × Edge => selectThird q.1 q.2) (encPair H E) (encList T) := by
  let s := encPair H E
  let base := fst s N
  let candidate := snd s N
  let ordered := binary_lt' base.snd'.snd' candidate
  let use := filterWithInput (test := fun (q : ColourGraph × Edge) v => decide (q.2.2 < v))
    (fst H E).fst' ordered
  let make := base.snd'.fst'.prod (base.snd'.snd'.prod candidate)
  exact mapWithInput (f := fun (q : ColourGraph × Edge) v => (q.2.1,q.2.2,v)) use make

theorem candidates_poly : ComputableInPolyTime candidates H (encList T) :=
  flatMapWithInput (f := fun g e => selectThird g e) pairs_poly select_third_poly

theorem solve_graph_poly {check : LocalCheck} (time : ComputableInPolyTime check P O) :
    ComputableInPolyTime (solveGraph check) H O :=
  findSome_poly (offer := fun g t => solveAt check (g,t)) candidates_poly (solve_at_poly time)

theorem solve_cnf_poly (cap : Nat) : ComputableInPolyTime (solveCNF cap) encCNF O :=
  (optionElimWithInput (body := fun (_ : CNF Nat) g => solveGraph (capped cap) g)
    (read_colour_graph_poly.comp parity_source_poly) (const (encOut := O) none)
    ((solve_graph_poly (capped_poly cap)).comp (snd encCNF H))).of_enc_eq (fun f => by
      unfold solveCNF
      simp only [Function.comp_apply]
      cases readColourGraph (paritySource f) <;> rfl)

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.ThreePort
