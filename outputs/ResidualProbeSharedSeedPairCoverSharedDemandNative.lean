import ResidualProbeSharedSeedPairCoverSharedDemandPlan

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.SharedDemand

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CoverSeparator (Plan)
open CoverAdditive (Factor)
open TwinQuotient (WeightedQuery)

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev R := encPair B Ns
private abbrev Keys := encList R
private abbrev Price := encPair (encList (encPair Ns N)) N
private abbrev F := encPair Ns Price
private abbrev P := encPair (encPair Ns Es) (encList F)
private abbrev W := encPair (encPair Es Es) N
private abbrev T := encPair Ns (encList (encPair Ns N))
private abbrev Net := encList T
private abbrev G := encPair Es Ns
private abbrev A := encPair G (encPair Ns N)
private abbrev GP := encPair Es P
private abbrev WireArgs := encPair G (encPair Keys F)

set_option maxHeartbeats 1300000

private theorem adjacent_poly : ComputableInPolyTime (fun p : Edges × (Nat × Nat) =>
    adjacent p.1 p.2.1 p.2.2) (encPair Es E) B := by
  let g := fst Es E
  let e := snd Es E
  exact bool_or' (contains g e) (contains g (e.snd'.prod e.fst'))

theorem requirement_poly : ComputableInPolyTime (fun p : (Edges × List Nat) × (List Nat × Nat) =>
    requirement p.1.1 p.1.2 p.2.1 p.2.2) A R := by
  let q := fst G (encPair Ns N)
  let localData := snd G (encPair Ns N)
  let a := fst A N
  let z := snd A N
  have ports := CoverPlateau.ports_poly.comp (q.fst'.prod localData.fst')
  have neighbors := filterWithInput (test := fun (p : (Edges × List Nat) × (List Nat × Nat)) z =>
    adjacent p.1.1 z p.2.2) ports (adjacent_poly.comp (a.fst'.fst'.prod (z.prod a.snd'.snd')))
  have outside := anyWithInput (test := fun (p : (Edges × List Nat) × (List Nat × Nat)) z =>
    !p.1.2.contains z) neighbors (bool_not.comp (contains a.fst'.snd' z))
  exact outside.ite (const (true,([] : List Nat))) ((const false).prod neighbors)

attribute [local irreducible] requirement

theorem requirements_poly : ComputableInPolyTime (fun p : Edges × Plan => requirements p.1 p.2) GP Keys := by
  let j := encPair GP F
  let ctx := fst j N
  let graph := ctx.fst'.fst'
  let cut := ctx.fst'.snd'.fst'.fst'
  let part := ctx.snd'.fst'
  have each := requirement_poly.comp ((graph.prod cut).prod (part.prod (snd j N)))
  have group := mapWithInput (f := fun (p : (Edges × Plan) × Factor) x =>
    requirement p.1.1 p.1.2.1.1 p.2.1 x) (snd GP F).fst' each
  have all := flatMapWithInput (f := fun (p : Edges × Plan) (f : Factor) =>
    f.1.map (requirement p.1 p.2.1.1 f.1)) (snd Es P).snd' group
  exact (AutarkyProfile.dedup_poly R).comp all

theorem original_poly : ComputableInPolyTime original N N := binary_mul' (const 2) id'

theorem flag_poly : ComputableInPolyTime (fun p : List Requirement × Requirement => flag p.1 p.2)
    (encPair Keys R) N := by
  let args := encPair Keys R
  have equal : ComputableInPolyTime (fun a : (List Requirement × Requirement) × Requirement =>
      a.2 == a.1.2) (encPair args R) B :=
    beq (snd args R) (fst args R).snd'
  have scan := findIdxWithInput (pred := fun (p : List Requirement × Requirement) r => r == p.2)
    (fst Keys R) equal
  have pos : ComputableInPolyTime (fun p : List Requirement × Requirement => p.1.idxOf p.2) args encUnary :=
    scan.of_enc_eq (fun _ => rfl)
  exact binary_add' (original_poly.comp (unary_to_binary.comp pos)) (const 1)

attribute [local irreducible] flag original

theorem forceEdges_poly : ComputableInPolyTime (fun p : List Requirement × Requirement => forceEdges p.1 p.2)
    (encPair Keys R) Es := by
  let kr := encPair Keys R
  let ctx := fst kr N
  let name := flag_poly
  have links := mapWithInput (f := fun (p : List Requirement × Requirement) x => (original x,flag p.1 p.2))
    (snd Keys R).snd' ((original_poly.comp (snd kr N)).prod (name.comp ctx))
  have one := cons' (name.prod name) (const ([] : Edges))
  exact (snd Keys R).fst'.ite one links

theorem obligations_poly : ComputableInPolyTime obligations Keys Es :=
  flatMapWithInput (f := forceEdges) id' forceEdges_poly

theorem wire_poly : ComputableInPolyTime (fun p : (Edges × List Nat) × (List Requirement × Factor) =>
    wire p.1.1 p.1.2 p.2.1 p.2.2) WireArgs Es := by
  let ctx := fst WireArgs N
  let x := snd WireArgs N
  have wanted := requirement_poly.comp (ctx.fst'.prod (ctx.snd'.snd'.fst'.prod x))
  have label := flag_poly.comp (ctx.snd'.fst'.prod wanted)
  exact mapWithInput (f := fun (p : (Edges × List Nat) × (List Requirement × Factor)) x =>
    (x,flag p.2.1 (requirement p.1.1 p.1.2 p.2.2.1 x))) (snd G (encPair Keys F)).snd'.fst' (x.prod label)

theorem wiredTable_poly (cap : Nat) : ComputableInPolyTime (fun p : Edges × (CoverPlateau.CostRows × Nat) =>
    wiredTable cap p.1 p.2) (encPair Es Price) T := by
  let job := encPair Es Price
  let ctx := fst job Ns
  let sel := snd job Ns
  let arg := encPair job Ns
  have ids := (AutarkyProfile.dedup_poly N).comp ((map (snd N N)).comp (fst Es Price))
  have passed := filterWithInput (test := fun (p : (Edges × (CoverPlateau.CostRows × Nat)) × List Nat) e =>
    p.2.contains e.2) ctx.fst' (contains (fst arg E).snd' (snd arg E).snd')
  have forced := (map (fst N N)).comp passed
  exact CoverEliminate.tableOf_poly cap ids (CoverPlateau.readCost_poly.comp (ctx.snd'.prod forced))

theorem cutTable_poly : ComputableInPolyTime (fun p : Edges × Nat => cutTable p.1 p.2) (encPair Es N) T := by
  let arg := encPair Es N
  let ctx := fst arg Ns
  let x := original_poly.comp (snd Es N)
  have scope := cons' x (const ([] : List Nat))
  have paid := (contains (snd arg Ns) (x.comp ctx)).ite (WeightedTwins.readWeight_poly.comp ctx) (const 0)
  exact CoverEliminate.tableOf_poly 1 scope paid

theorem edgeTable_poly : ComputableInPolyTime (fun p : Nat × (Nat × Nat) =>
    CoverEliminate.edgeTable p.1 p.2) (encPair N E) T := by
  let e := snd N E
  let ctx := fst (encPair N E) Ns
  let key := snd (encPair N E) Ns
  let scope := (AutarkyProfile.dedup_poly N).comp (cons' e.fst' (cons' e.snd' (const ([] : List Nat))))
  have hit := bool_or' (contains key ctx.snd'.fst') (contains key ctx.snd'.snd')
  exact CoverEliminate.tableOf_poly 2 scope (hit.ite (const 0) (binary_add' ctx.fst' (const 1)))

private abbrev WP := encPair W P
private abbrev Prepared := encPair WP Keys

attribute [local irreducible] wire wiredTable requirements obligations

theorem costTables_poly (cap : Nat) : ComputableInPolyTime
    (fun p : WeightedQuery × Plan => costTables cap p.1 p.2) WP Net := by
  let q := (fst WP Keys).fst'
  let plan := (fst WP Keys).snd'
  let keys := snd WP Keys
  let cut := plan.fst'.fst'
  let graph := q.fst'.fst'
  let leaf := fst Prepared F
  let f := snd Prepared F
  have wired := wire_poly.comp (((graph.comp leaf).prod (cut.comp leaf)).prod ((keys.comp leaf).prod f))
  have parts := mapWithInput (f := fun (p : (WeightedQuery × Plan) × List Requirement) (f : Factor) =>
    wiredTable cap (wire p.1.1.1.1 p.1.2.1.1 p.2 f) f.2) plan.snd'
    ((wiredTable_poly cap).comp (wired.prod f.snd'))
  have tag : ComputableInPolyTime taggedEdge E E := (original_poly.comp (fst N N)).prod (original_poly.comp (snd N N))
  have edges := listAppend' ((map tag).comp plan.fst'.snd') (obligations_poly.comp keys)
  let link := fst Prepared E
  have fees := mapWithInput (f := fun (p : (WeightedQuery × Plan) × List Requirement) e =>
    CoverEliminate.edgeTable p.1.1.2 e) edges (edgeTable_poly.comp ((q.snd'.comp link).prod (snd Prepared E)))
  let varCtx := fst Prepared N
  have costs := mapWithInput (f := fun (p : (WeightedQuery × Plan) × List Requirement) x =>
    cutTable p.1.1.1.2 x) cut (cutTable_poly.comp ((q.fst'.snd'.comp varCtx).prod (snd Prepared N)))
  have bank := requirements_poly.comp ((fst W P).fst'.fst'.prod (snd W P))
  exact ((listAppend' (listAppend' costs fees) parts).comp (id'.prod bank)).of_enc_eq (fun _ => rfl)

theorem fullCut_poly (cap : Nat) : ComputableInPolyTime (fullCut cap) Es Ns := by
  have steps := (length_list N).comp vertices_poly
  have pieces := (SeparatorWitness.Packing.collect_poly cap).comp ((id'.prod vertices_poly).prod steps)
  have flat : ComputableInPolyTime (List.flatten (α := Nat)) (encList Ns) Ns := by
    simpa only [List.flatMap_id'] using
      (flatMapWithInput (f := fun (_ : List (List Nat)) row => row) id' (snd (encList Ns) Ns))
  exact flat.comp pieces

attribute [local irreducible] fullCut

theorem build_poly (cap : Nat) : ComputableInPolyTime (build cap) W (encOption P) := by
  let g := (fst (encPair Es Es) N).fst'
  have args : ComputableInPolyTime (fun q : WeightedQuery =>
      ((q,vertices q.1.1),fullCut cap q.1.1)) W (encPair (encPair W Ns) Ns) :=
    (id'.prod (vertices_poly.comp g)).prod ((fullCut_poly cap).comp g)
  exact ((CoverSeparator.cacheAt_poly cap).comp args).of_enc_eq (fun _ => rfl)

attribute [local irreducible] costTables build

theorem run_poly (cap width : Nat) : ComputableInPolyTime (run cap width) W (encOption B) := by
  have solve := (CoverEliminate.decideWithin_poly width).comp ((fst W P).snd'.prod (costTables_poly cap))
  exact optionElimWithInput (body := fun (q : WeightedQuery) p =>
    CoverEliminate.decideWithin width q.2 (costTables cap q p)) (build_poly cap) (const none) solve

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.SharedDemand
