import ResidualAffineCoverAliasContactLearning
import ResidualAutarkyProfileNative

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Saturation.QuietCofactor.ThreePin.ConnectedProbe.Enumeration

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure
open CanonicalResidual.PinSummary.ExteriorScope.GuardAnchorSelector (triples_poly)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding
  (shapeCheck_poly)

set_option maxRecDepth 8500
set_option maxHeartbeats 2250000

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev V := encList N
private abbrev M := encList V
private abbrev P := encPair N N
private abbrev PP := encList P
private abbrev T := encPair N P
private abbrev TL := encList T
private abbrev ST := encPair L (encPair L L)
private abbrev SL := encList ST
private abbrev E := encPair N V
private abbrev I := encList E
private abbrev J := encPair N (encPair V V)

private theorem flat_map_poly {α β : Type} {run : α → List β}
    {ein : α ↪ List Bool} {eout : β ↪ List Bool}
    (step : ComputableInPolyTime run ein (encList eout)) :
    ComputableInPolyTime (fun xs => xs.flatMap run) (encList ein) (encList eout) :=
  flatMapWith (step.comp (snd B ein)) (const true) id'

private theorem index_with_poly : ComputableInPolyTime indexWith (encPair M V) I := by
  let c := encPair M V
  let q := fst c N
  let x := snd c N
  let ns := (AutarkyProfile.dedup_poly N).comp (neighbors_poly.comp (q.fst'.prod x))
  exact mapWithInput (f := fun (p : Rows × Names) x => (x,(neighbors (p.1,x)).dedup))
    (snd M V) (x.prod ns)

theorem index_poly : ComputableInPolyTime index C I :=
  index_with_poly.comp (deck_poly.prod (CNF.computableInPolyTime_distinctVars N))

theorem around_poly : ComputableInPolyTime around (encPair I N) V := by
  let q := encPair I N
  let chosen := findWithInput (test := fun (p : Index × Nat) e => e.1 == p.2)
    (fst I N) (beq (snd q E).fst' (fst q E).snd')
  have result := optionElimWithInput (body := fun (_ : Index × Nat) e => e.2)
    chosen (const []) (snd q E).snd'
  exact result.of_enc_eq (fun p => by cases h : p.1.find? (fun e => e.1 == p.2) <;> simp [around,h])

theorem templates_poly : ComputableInPolyTime templates C TL := (flat_map_poly triples_poly).comp deck_poly

private theorem orientations_poly : ComputableInPolyTime orientations T TL := by
  let p := fst N P
  let q := (snd N P).fst'
  let w := (snd N P).snd'
  exact cons' (p.prod (q.prod w)) (cons' (q.prod (p.prod w)) (cons' (q.prod (w.prod p)) (const [])))

private theorem join_poly : ComputableInPolyTime join J TL := by
  let q := fst J N
  let input := encPair J N
  let ts := (fst input N).fst'.fst'.prod ((fst input N).snd'.prod (snd input N))
  have row := flatMapWithInput (encIn := input)
    (f := fun (p : (Nat × Names × Names) × Nat) w => orientations (p.1.1,p.2,w))
    q.snd'.snd' (orientations_poly.comp ts)
  exact flatMapWithInput
    (f := fun (p : Nat × Names × Names) v => p.2.2.flatMap fun w => orientations (p.1,v,w))
    (snd N (encPair V V)).fst' row

private theorem expand_poly : ComputableInPolyTime expand (encPair I T) TL := by
  let catalog := fst I T
  let triple := snd I T
  let x := triple.snd'.fst'
  let y := triple.snd'.snd'
  let u := around_poly.comp (catalog.prod x)
  let v := around_poly.comp (catalog.prod y)
  let work := join_poly.comp (triple.fst'.prod (u.prod v))
  exact (beq x y).ite (const []) work

theorem pathMenu_poly : ComputableInPolyTime pathMenu C TL :=
  flatMapWith expand_poly index_poly templates_poly

private theorem pairs_poly : ComputableInPolyTime pairs V PP := by
  let p := encPair V N
  have line := mapWithInput (f := fun (q : Names × Nat) v => (q.2,v))
    (fst V N) ((fst p N).snd'.prod (snd p N))
  exact flatMapWithInput (f := fun (xs : Names) u => xs.map fun v => (u,v)) id' line

theorem sharedPairs_poly : ComputableInPolyTime sharedPairs C PP := (flat_map_poly pairs_poly).comp deck_poly

private theorem pair_placements_poly : ComputableInPolyTime pairPlacements T TL := by
  let p := fst N P
  let q := (snd N P).fst'
  let w := (snd N P).snd'
  exact cons' (p.prod (q.prod w)) (cons' (p.prod (w.prod q)) (cons' (w.prod (p.prod q)) (const [])))

private theorem pair_offers_poly : ComputableInPolyTime pairOffers (encPair V P) TL := by
  let input := encPair V P
  let pair := (fst input N).snd'
  let argument := pair.fst'.prod (pair.snd'.prod (snd input N))
  exact flatMapWithInput (f := fun (p : Names × Pair) w => pairPlacements (p.2.1,p.2.2,w))
    (fst V P) (pair_placements_poly.comp argument)

theorem sharedMenu_poly : ComputableInPolyTime sharedMenu C TL :=
  flatMapWith pair_offers_poly (CNF.computableInPolyTime_distinctVars N) sharedPairs_poly

private theorem distinct_tags_poly : ComputableInPolyTime distinctTags T B := by
  let u := fst N P
  let v := (snd N P).fst'
  let w := (snd N P).snd'
  exact bool_and' (bool_not.comp (beq u v))
    (bool_and' (bool_not.comp (beq u w)) (bool_not.comp (beq v w)))

theorem nameMenu_poly : ComputableInPolyTime nameMenu C TL := by
  let guided := listAppend' pathMenu_poly sharedMenu_poly
  let exhaustive := triples_poly.comp (CNF.computableInPolyTime_distinctVars N)
  let menu := shapeCheck_poly.ite guided exhaustive
  exact (AutarkyProfile.dedup_poly T).comp ((filter distinct_tags_poly).comp menu)

theorem signed_poly : ComputableInPolyTime signed T SL := by
  let u := fst N P
  let v := (snd N P).fst'
  let w := (snd N P).snd'
  let one (a b c : Bool) :=
    (u.prod (const (encOut := B) a)).prod ((v.prod (const (encOut := B) b)).prod (w.prod (const (encOut := B) c)))
  exact cons' (one false false false)
    (cons' (one false false true)
    (cons' (one false true false)
    (cons' (one false true true)
    (cons' (one true false false)
    (cons' (one true false true)
    (cons' (one true true false)
    (cons' (one true true true) (const []))))))))

theorem offer_poly : ComputableInPolyTime offer C SL := (flat_map_poly signed_poly).comp nameMenu_poly

private theorem pins_of_poly : ComputableInPolyTime (fun t : SignedTriple => [t.1,t.2.1,t.2.2]) ST R :=
  cons' (fst L (encPair L L)) (cons' (snd L (encPair L L)).fst'
    (cons' (snd L (encPair L L)).snd' (const [])))

theorem refuted_poly : ComputableInPolyTime refuted C SL := by
  have toQuery : ComputableInPolyTime query (encPair C ST) (encPair C R) :=
    (fst C ST).prod (pins_of_poly.comp (snd C ST))
  have evaluate : ComputableInPolyTime (fun p : SignedQuery => trial (query p)) (encPair C ST) B :=
    trial_poly.comp toQuery
  have test : ComputableInPolyTime (fun p : SignedQuery => trial (query (p.1,p.2))) (encPair C ST) B :=
    evaluate.of_enc_eq (by rintro ⟨f,t⟩; rfl)
  unfold refuted
  exact filterWithInput (encIn := C) (encA := ST) (list := offer)
    (test := fun f t => trial (query (f,t))) offer_poly test

private theorem clause_poly : ComputableInPolyTime
    (fun t : SignedTriple => ([t.1,t.2.1,t.2.2] : Clause Nat).map Std.Sat.Literal.negate) ST R := by
  have opposite : ComputableInPolyTime (Std.Sat.Literal.negate (α := Nat)) L L :=
    (fst N B).prod (bool_not.comp (snd N B))
  exact (map opposite).comp pins_of_poly

theorem learned_poly : ComputableInPolyTime learned C C := (map clause_poly).comp refuted_poly

theorem addLearned_poly : ComputableInPolyTime addLearned C C := listAppend' id' learned_poly

end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Saturation.QuietCofactor.ThreePin.ConnectedProbe.Enumeration
