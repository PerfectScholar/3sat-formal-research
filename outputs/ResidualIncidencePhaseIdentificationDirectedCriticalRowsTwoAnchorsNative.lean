import ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsEntry

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (encOracle)
open CanonicalResidual.PinSummary.ExteriorScope.GuardedPrivateEnvelope (pins_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination (pivots_poly narrow_poly narrow)

set_option maxRecDepth 19500
set_option maxHeartbeats 2300000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev O := encOracle
private abbrev G := encPair L O
private abbrev Gs := encList G
private abbrev Ns := encList N
private abbrev I := encPair N (encPair N N)
private abbrev X := encPair B B
private abbrev W := encPair X X
private abbrev M := encPair W W
private abbrev D := encPair I W
private abbrev Q := encPair D B
private abbrev P := encPair Q X
private abbrev Trial := encPair (encPair F Gs) I
private abbrev Assessment := encPair (encPair F M) I
private abbrev Out := encOption F
private abbrev Verdict := encOption B

private theorem readBit_poly :
    ComputableInPolyTime (fun p : Word × (Bool × Bool) => readBit p.1 p.2.1 p.2.2)
      (encPair W X) B := by
  let w := fst W X
  let p := snd W X
  exact p.fst'.ite (p.snd'.ite w.snd'.snd' w.snd'.fst') (p.snd'.ite w.fst'.snd' w.fst'.fst')

attribute [local irreducible] ProjectedPins.Shared.check in
private theorem needs_fixed_poly (sign a b : Bool) :
    ComputableInPolyTime (fun p : List Report × Index => needs p.1 p.2 sign a b) (encPair Gs I) B := by
  let header := encPair Gs I
  let pick := (fst header G).snd'
  let rep := snd header G
  let wanted := pick.fst'.prod (const (encOut := B) sign)
  let px := pick.snd'.fst'.prod (const (encOut := B) a)
  let py := pick.snd'.snd'.prod (const (encOut := B) b)
  let pins := cons' px (cons' py (const (encOut := R) []))
  let test (p : List Report × Index) (r : Report) :=
    (r.1 == (p.2.1,sign)) && ProjectedPins.Shared.check r.2 [(p.2.2.1,a),(p.2.2.2,b)]
  have time : ComputableInPolyTime (fun p : (List Report × Index) × Report => test p.1 p.2)
      (encPair header G) B :=
    bool_and' (beq rep.fst' wanted) (pins_poly.comp (rep.snd'.prod pins))
  exact anyWithInput (test := test) (fst Gs I) time

attribute [local irreducible] needs in
theorem masks_poly :
    ComputableInPolyTime (fun p : List Report × Index => masks p.1 p.2) (encPair Gs I) M := by
  let one (sign : Bool) :=
    ((needs_fixed_poly sign false false).prod (needs_fixed_poly sign false true)).prod
      ((needs_fixed_poly sign true false).prod (needs_fixed_poly sign true true))
  exact (one false).prod (one true)

attribute [local irreducible] readBit in
theorem fits_poly :
    ComputableInPolyTime (fun p : Masks × Word => fits p.1 p.2) (encPair M W) B := by
  let q := fst (encPair M W) X
  let p := snd (encPair M W) X
  let yes := readBit_poly.comp (q.snd'.prod p)
  let lo := readBit_poly.comp (q.fst'.fst'.prod p)
  let hi := readBit_poly.comp (q.fst'.snd'.prod p)
  let test (w : Masks × Word) (p : Bool × Bool) :=
    !(readBit w.1.1 p.1 p.2 && readBit w.2 p.1 p.2) &&
    !(readBit w.1.2 p.1 p.2 && !readBit w.2 p.1 p.2)
  have time : ComputableInPolyTime (fun p : (Masks × Word) × (Bool × Bool) => test p.1 p.2)
      (encPair (encPair M W) X) B :=
    bool_and' (bool_not.comp (bool_and' lo yes)) (bool_not.comp (bool_and' hi (bool_not.comp yes)))
  exact allWithInput (test := test) (const (encOut := encList X) cells) time

attribute [local irreducible] readBit in
private theorem forbidCell_poly :
    ComputableInPolyTime (fun p : (Move × Bool) × (Bool × Bool) => forbidCell p.1.1 p.1.2 p.2) P F := by
  let d := (fst Q X).fst'
  let sign := (fst Q X).snd'
  let cell := snd Q X
  let word := d.snd'
  let dx := bool_not.comp cell.fst'
  let dz := bool_not.comp cell.snd'
  let here := readBit_poly.comp (word.prod cell)
  let row := readBit_poly.comp (word.prod (cell.fst'.prod dz))
  let col := readBit_poly.comp (word.prod (dx.prod cell.snd'))
  let x := d.fst'.snd'.fst'.prod dx
  let z := d.fst'.snd'.snd'.prod dz
  let empty := const (encIn := P) (encOut := R) []
  let emitX := cons' (cons' x empty) (const (encOut := F) [])
  let emitZ := cons' (cons' z empty) (const (encOut := F) [])
  let emitBoth := cons' (cons' x (cons' z empty)) (const (encOut := F) [])
  exact (beq here sign).ite (const [])
    ((bool_not.comp (beq row sign)).ite emitX ((bool_not.comp (beq col sign)).ite emitZ emitBoth))

attribute [local irreducible] forbidCell in
private theorem guards_poly :
    ComputableInPolyTime (fun p : Move × Bool => guards p.1 p.2) Q F :=
  flatMapWithInput (f := fun (p : Move × Bool) c => forbidCell p.1 p.2 c)
    (const (encOut := encList X) cells) forbidCell_poly

private theorem tail_poly :
    ComputableInPolyTime (fun p : Clause' × Nat => tail p.1 p.2) (encPair R N) R := by
  let pair := encPair R N
  let allowed := bool_not.comp (beq (snd pair L).fst' (fst pair L).snd')
  have rule : ComputableInPolyTime (fun p : (Clause' × Nat) × Literal Nat => p.2.1 != p.1.2)
      (encPair pair L) B := allowed
  exact Canonical.canonical_poly.comp
    (filterWithInput (test := fun (p : Clause' × Nat) (l : Literal Nat) => l.1 != p.2) (fst R N) rule)

attribute [local irreducible] guards Canonical.canonical in
private theorem withGuards_poly :
    ComputableInPolyTime (fun p : (Move × Bool) × Clause' => withGuards p.1.1 p.1.2 p.2)
      (encPair Q R) F := by
  let q := encPair Q R
  let data := guards_poly.comp (fst Q R)
  let attach := Canonical.canonical_poly.comp
    (listAppend' (fst q R).snd' (snd q R))
  let all := mapWithInput (f := fun (p : (Move × Bool) × Clause') h => mergeRow p.2 h) data attach
  exact (filter (bool_not.comp HornPair.tautology_poly)).comp all

attribute [local irreducible] withGuards tail in
private theorem emitRow_poly :
    ComputableInPolyTime (fun p : Move × Clause' => emitRow p.1 p.2) (encPair D R) F := by
  let job := fst D R
  let r := snd D R
  let y := job.fst'.fst'
  let mark (b : Bool) := contains r (y.prod (const (encOut := B) b))
  let rest := tail_poly.comp (r.prod y)
  let emit (b : Bool) := withGuards_poly.comp ((job.prod (const (encOut := B) b)).prod rest)
  exact (mark false).ite ((mark true).ite (const []) (emit false))
    ((mark true).ite (emit true) (cons' r (const [])))

attribute [local irreducible] emitRow in
private theorem fitsWidth_poly :
    ComputableInPolyTime (fun p : Rows × Move => fitsWidth p.1 p.2) (encPair F D) B := by
  let q := encPair F D
  let atRow := (fst q R).snd'.prod (snd q R)
  let short := allWithInput (test := fun (_ : Rows) r => decide (r.length ≤ 3)) id'
    (unary_le' ((length_list L).comp (snd F R)) (const 3))
  exact allWithInput (test := fun (p : Rows × Move) r =>
    (emitRow p.2 r).all (fun t => decide (t.length ≤ 3))) (fst F D) (short.comp (emitRow_poly.comp atRow))

attribute [local irreducible] emitRow in
theorem rewrite_poly :
    ComputableInPolyTime (fun p : Rows × Move => rewrite p.1 p.2) (encPair F D) F := by
  let q := encPair F D
  let atRow := (fst q R).snd'.prod (snd q R)
  let doAll := flatMapWithInput (f := fun (p : Rows × Move) r => emitRow p.2 r)
    (fst F D) (emitRow_poly.comp atRow)
  exact (AutarkyProfile.dedup_poly R).comp doAll

theorem admissible_poly : ComputableInPolyTime admissible I B := by
  let y := fst N (encPair N N)
  let x := (snd N (encPair N N)).fst'
  let z := (snd N (encPair N N)).snd'
  exact bool_and' (bool_and' (bool_not.comp (beq x y)) (bool_not.comp (beq z y))) (bool_not.comp (beq x z))

attribute [local irreducible] masks fitsWidth fits admissible in
theorem pick_poly :
    ComputableInPolyTime (fun p : (Rows × List Report) × Index => pick p.1.1 p.1.2 p.2)
      Trial (encOption W) := by
  let data := fst (encPair F Gs) I
  let ids := snd (encPair F Gs) I
  let needed := masks_poly.comp (data.snd'.prod ids)
  let env := fst Assessment W
  let word := snd Assessment W
  let test := bool_and' (fits_poly.comp (env.fst'.snd'.prod word))
    (fitsWidth_poly.comp (env.fst'.fst'.prod (env.snd'.prod word)))
  let scan := findWithInput (test := fun (p : (Rows × Masks) × Index) w =>
    fits p.1.2 w && fitsWidth p.1.1 (p.2,w)) (const (encOut := encList W) words) test
  exact (admissible_poly.comp ids).ite (scan.comp ((data.fst'.prod needed).prod ids)) (const none)

attribute [local irreducible] pick rewrite in
private theorem offer_poly :
    ComputableInPolyTime (fun p : (Rows × List Report) × Index => offer p.1.1 p.1.2 p.2)
      Trial Out := by
  let source := fst Trial W
  let args := source.fst'.fst'.prod (source.snd'.prod (snd Trial W))
  exact optionMapWithInput (f := fun (p : (Rows × List Report) × Index) w => rewrite p.1.1 (p.2,w))
    pick_poly (rewrite_poly.comp args)

private theorem triples_poly : ComputableInPolyTime triples Ns (encList I) := by
  let a := encPair Ns N
  let b := encPair a N
  let start := fst b N
  let triple := start.fst'.snd'.prod (start.snd'.prod (snd b N))
  let last := mapWithInput (f := fun (p : (List Nat × Nat) × Nat) z => (p.1.2,p.2,z))
    (fst a N).fst' triple
  let mid := flatMapWithInput (f := fun (p : List Nat × Nat) x => p.1.map (fun z => (p.2,x,z))) (fst Ns N) last
  exact flatMapWithInput (f := fun (ns : List Nat) y => ns.flatMap (fun x => ns.map (fun z => (y,x,z)))) id' mid

attribute [local irreducible] triples reports offer in
theorem next_poly : ComputableInPolyTime next F Out := by
  let job := encPair (encPair F Gs) Ns
  let data := (id'.prod reports_poly).prod pivots_poly
  let directions := triples_poly.comp (snd (encPair F Gs) Ns)
  let tryOffer (p : (Rows × List Report) × List Nat) (i : Index) := offer p.1.1 p.1.2 i
  have time : ComputableInPolyTime (fun p : ((Rows × List Report) × List Nat) × Index => tryOffer p.1 p.2)
      (encPair job I) Out := offer_poly.comp ((fst job I).fst'.prod (snd job I))
  let scan := findSome_poly (offer := tryOffer) directions time
  exact scan.comp data

attribute [local irreducible] next CriticalRows.solve narrow in
theorem solve_poly : ComputableInPolyTime solve F Verdict := by
  let retry := optionElimWithInput (body := fun (_ : Rows) g => CriticalRows.solve g)
    next_poly (const none) (CriticalRows.solve_poly.comp (snd F F))
  let fallback := narrow_poly.ite retry (const none)
  let program := optionElimWithInput (body := fun (_ : Rows) b => some b)
    CriticalRows.solve_poly fallback ((optionSome B).comp (snd F B))
  exact program.of_enc_eq (fun f => by
    unfold solve
    cases CriticalRows.solve f
    · cases narrow f <;> cases next f <;> simp
    · rfl)

#print axioms masks_poly
#print axioms fits_poly
#print axioms admissible_poly
#print axioms rewrite_poly
#print axioms pick_poly
#print axioms next_poly
#print axioms solve_poly

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors
