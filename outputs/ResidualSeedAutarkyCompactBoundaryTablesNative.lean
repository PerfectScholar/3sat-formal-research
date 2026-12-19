import ResidualSeedAutarkyCompactBoundaryTablesSolve
import ResidualSeedAutarkyCompactBoundaryReplayNative

namespace CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (Names localRows localRows_poly)
open GuardedRegions (collectAll)
open TwoTerminal.SignedIncidence.Components (discover_poly)
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain.ImplicationCover (check_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover

set_option maxRecDepth 25000
set_option maxHeartbeats 3400000
attribute [local irreducible] ComputableInPolyTime
attribute [local irreducible] feasible regionWord regionTile region price table clauseTile
attribute [local irreducible] Replay.slices Symbolic.scope Symbolic.repeated
attribute [local irreducible] CoverEliminate.Order.schedule CoverEliminate.Order.Held.schedule
attribute [local irreducible] CoverEliminate.Order.answer GuardImplicationTable.build

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev Ss := encList Ns
private abbrev C := encCNF
private abbrev Cs := encList C
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev Q := encPair C Ns
private abbrev O := GuardImplicationTable.encOracle
private abbrev Os := encList O
private abbrev W := encPair Ns (encPair B Ns)
private abbrev Ws := encList W
private abbrev T := encPair Ns (encPair Ns Ws)
private abbrev Ts := encList T
private abbrev Cost := encPair Ns N
private abbrev Factor := encPair Ns (encList Cost)
private abbrev Net := encList Factor
abbrev encRoute := encPair Ts Ns

private theorem pins_poly : ComputableInPolyTime (fun p : Names × Names => pins p.1 p.2)
    (encPair Ns Ns) R := by
  let d := encPair Ns Ns
  let x := snd d N
  let key := (fst d N).snd'
  unfold pins
  exact mapWithInput (f := fun (p : Names × Names) v => (v,p.2.contains v))
    (fst Ns Ns) (x.prod (contains key x))

private theorem feasible_poly :
    ComputableInPolyTime (fun p : List GuardImplicationTable.Oracle × Clause Nat => feasible p.1 p.2)
      (encPair Os R) B := by
  let d := encPair Os R
  let oracle := snd d O
  let pinset := (fst d O).snd'
  unfold feasible
  exact anyWithInput (test := fun (p : List GuardImplicationTable.Oracle × Clause Nat) o =>
    ProjectedPins.Shared.check o p.2) (fst Os R) (check_poly.comp (oracle.prod pinset))

private theorem wordData_poly :
    ComputableInPolyTime (fun p : (List GuardImplicationTable.Oracle × Names) × (Names × Clause Nat) =>
      (p.2.1,feasible p.1.1 p.2.2,
        p.1.2.filter fun v => feasible p.1.1 ((v,true) :: p.2.2)))
      (encPair (encPair Os Ns) (encPair Ns R)) W := by
  let d := encPair (encPair Os Ns) (encPair Ns R)
  let input := fst (encPair Os Ns) (encPair Ns R)
  let cond := snd (encPair Os Ns) (encPair Ns R)
  let p := fst d N
  let v := snd d N
  let tested := v.prod (const (encOut := B) true)
  let pinsWith := cons' tested p.snd'.snd'
  let hit := feasible_poly.comp (p.fst'.fst'.prod pinsWith)
  let all := filterWithInput (test := fun (p : (List GuardImplicationTable.Oracle × Names) × (Names × Clause Nat)) v =>
    feasible p.1.1 ((v,true) :: p.2.2)) input.snd' hit
  exact cond.fst'.prod ((feasible_poly.comp (input.fst'.prod cond.snd')).prod all)

private theorem regionWord_poly :
    ComputableInPolyTime (fun p : (List GuardImplicationTable.Oracle × Names) × (Names × Names) =>
      regionWord p.1.1 p.1.2 p.2.1 p.2.2) (encPair (encPair Os Ns) (encPair Ns Ns)) W := by
  let context := fst (encPair Os Ns) (encPair Ns Ns)
  let bits := snd (encPair Os Ns) (encPair Ns Ns)
  unfold regionWord
  exact wordData_poly.comp (context.prod (bits.snd'.prod (pins_poly.comp bits)))

private theorem regionTile_poly :
    ComputableInPolyTime (fun q : (Names × Names) × List (CNF Nat) => regionTile q.1.1 q.1.2 q.2)
      (encPair (encPair Ns Ns) Cs) T := by
  let i := encPair Ns Ns
  let db := (map GuardImplicationTable.build_poly).comp (snd i Cs)
  let t := (fst i Cs).fst'
  let local_ := (fst i Cs).snd'
  let declared := encPair (encPair Os Ns) Ns
  let fixed := fst declared Ns
  let mode := snd declared Ns
  let cases_ := (Pendant.alternatives_poly 3).comp (snd (encPair Os Ns) Ns)
  let draw := mapWithInput (f := fun (p : (List GuardImplicationTable.Oracle × Names) × Names) key =>
    regionWord p.1.1 p.1.2 p.2 key) cases_
    (regionWord_poly.comp (fixed.fst'.prod (fixed.snd'.prod mode)))
  unfold regionTile
  exact t.prod (local_.prod (draw.comp ((db.prod local_).prod t)))

theorem region_poly :
    ComputableInPolyTime (fun p : Query × Names => region p.1 p.2) (encPair Q Ns) (encOption T) := by
  let d := encPair Q Ns
  let form := localRows_poly.comp ((fst Q Ns).fst'.prod (snd Q Ns))
  let visible := Symbolic.scope_poly.comp (form.prod (fst Q Ns).snd')
  let data := fst d Cs
  let compiled := Replay.slices_poly.comp form
  let tile := regionTile_poly.comp (((visible.comp data).prod data.snd').prod (snd d Cs))
  let accepted := optionMapWithInput
    (f := fun (p : Query × Names) bs => regionTile (Symbolic.scope (localRows p.1.1 p.2) p.1.2) p.2 bs)
    compiled tile
  let small := unary_le' ((length_list N).comp visible) (const 3)
  unfold region
  refine (small.ite accepted (const none)).of_enc_eq ?_
  intro p
  simp only [Function.comp_apply,decide_eq_true_eq]

private theorem clauseNames_poly : ComputableInPolyTime clauseNames R Ns :=
  (AutarkyProfile.dedup_poly N).comp (map (fst N B))

private theorem clauseWord_poly :
    ComputableInPolyTime (fun p : Clause Nat × Names => (p.2,p.1.eval p.2.contains,([] : Names)))
      (encPair R Ns) W := by
  let d := encPair R Ns
  let l := snd d L
  let key := (fst d L).snd'
  let sat := beq (contains key l.fst') l.snd'
  let yes := anyWithInput (test := fun (p : Clause Nat × Names) (l : Literal Nat) => Literal.eval p.2.contains l) (fst R Ns) sat
  exact (snd R Ns).prod (yes.prod (const []))

private theorem clauseTile_poly : ComputableInPolyTime clauseTile R T := by
  let keys := (Pendant.alternatives_poly 3).comp clauseNames_poly
  let table := mapWithInput (f := fun (r : Clause Nat) key => (key,r.eval key.contains,([] : Names)))
    keys clauseWord_poly
  unfold clauseTile
  exact clauseNames_poly.prod ((const []).prod table)

private theorem carrier_poly : ComputableInPolyTime carrier N T := by
  let single := cons' (id' (encIn := N)) (const (encOut := Ns) [])
  let blank := const (encIn := N) (encOut := W) (([],true,[]) : Word)
  let full := single.prod (const (encOut := encPair B Ns) (true,[]))
  unfold carrier
  exact single.prod ((const []).prod (cons' blank (cons' full (const []))))

private theorem price_poly :
    ComputableInPolyTime (fun p : (Names × Names × Nat) × Word => price p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair Ns (encPair Ns N)) W) N := by
  let info := encPair Ns (encPair Ns N)
  let cfg := fst info W
  let w := snd info W
  let v := cfg.snd'.snd'
  let onBoundary := contains cfg.fst' v
  let inRegion := contains cfg.snd'.fst' v
  let base := w.snd'.fst'
  let fixed := contains w.fst' v
  let activated := contains w.snd'.snd' v
  let possible := bool_and' base (onBoundary.ite fixed (inRegion.ite activated (const true)))
  unfold price
  exact possible.ite (const 0) (const 1)

theorem table_poly :
    ComputableInPolyTime (fun p : Nat × Tile => table p.1 p.2) (encPair N T) Factor := by
  let d := encPair N T
  let t := snd N T
  let p := fst d W
  let w := snd d W
  let args := (p.snd'.fst'.prod (p.snd'.snd'.fst'.prod p.fst')).prod w
  let row := w.fst'.prod (price_poly.comp args)
  unfold table
  exact t.fst'.prod (mapWithInput (f := fun (p : Nat × Tile) w => (w.1,price p.2.1 p.2.2.1 p.1 w))
    t.snd'.snd' row)

theorem assembled_poly :
    ComputableInPolyTime (fun p : Query × List Tile => assembled p.1 p.2) (encPair Q Ts) Ts := by
  let q := fst Q Ts
  let boundary := (map carrier_poly).comp q.snd'
  let guards := (map clauseTile_poly).comp (PairCut.guard_poly.comp q)
  unfold assembled
  exact listAppend' (listAppend' boundary guards) (snd Q Ts)

theorem scopes_poly :
    ComputableInPolyTime (fun p : Query × List Names => scopes p.1 p.2) (encPair Q Ss) Ss := by
  let d := encPair Q Ss
  let q := fst Q Ss
  let regions := snd Q Ss
  let singles := map (cons' (id' (encIn := N)) (const (encOut := Ns) []))
  let fixed := listAppend' (singles.comp q.snd')
    ((map clauseNames_poly).comp (PairCut.guard_poly.comp q))
  let p := fst d Ns
  let s := snd d Ns
  let f := localRows_poly.comp (p.fst'.fst'.prod s)
  let boundary := Symbolic.scope_poly.comp (f.prod p.fst'.snd')
  let read := mapWithInput (f := fun (p : Query × List Names) s => Symbolic.scope (TwoTerminal.localRows p.1.1 s) p.1.2)
    regions boundary
  unfold scopes
  exact listAppend' fixed read

theorem order_poly : ComputableInPolyTime order Ss (encOption Ns) := by
  let input := (const (encOut := N) 3).prod (id' (encIn := Ss))
  let first := CoverEliminate.Order.schedule_poly.comp input
  let second := CoverEliminate.Order.Held.schedule_poly.comp input
  let use := optionElimWithInput (body := fun (_ : List Names) ps => some ps)
    first second ((optionSome Ns).comp (snd Ss Ns))
  refine use.of_enc_eq ?_
  intro ss
  unfold order
  dsimp only [Function.comp_apply]
  cases CoverEliminate.Order.schedule 3 ss <;> rfl

theorem prepare_poly :
    ComputableInPolyTime (fun p : Query × List Names => prepare p.1 p.2) (encPair Q Ss) (encOption encRoute) := by
  let d := encPair Q Ss
  let accepted := allWithInput (test := fun (_ : List Names) s => decide (s.length ≤ 3)) (id' (encIn := Ss))
    (unary_le' ((length_list N).comp (snd Ss Ns)) (const 3))
  let okay := accepted.comp scopes_poly
  let planned := order_poly.comp scopes_poly
  let cfg := fst d Ns
  let s := snd d Ns
  let local_ := region_poly.comp (cfg.fst'.prod s)
  let records := mapWithInput (f := fun (p : Query × List Names) s => region p.1 s) (snd Q Ss) local_
  let completed := (GuardedRegions.collectAll_poly T).comp records
  let stage := encPair d Ns
  let expose := completed.comp (fst d Ns)
  let input := fst stage Ts
  let rs := snd stage Ts
  let out := assembled_poly.comp (input.fst'.fst'.prod rs)
  let bundle := optionMapWithInput (f := fun (p : (Query × List Names) × Names) rs => (assembled p.1.1 rs,p.2))
    expose (out.prod input.snd')
  let joined := optionElimWithInput (body := fun (p : Query × List Names) ps =>
    (collectAll (p.2.map (region p.1))).map fun rs => (assembled p.1 rs,ps)) planned (const none) bundle
  refine (okay.ite joined (const none)).of_enc_eq ?_
  intro p
  unfold prepare
  dsimp only [Function.comp_apply]
  split
  · cases order (scopes p.1 p.2) <;> rfl
  · rfl

theorem compile_poly : ComputableInPolyTime compile Q (encOption encRoute) :=
  prepare_poly.comp ((id' (encIn := Q)).prod (discover_poly.comp PairCut.cutQuery_poly))

theorem reach_poly :
    ComputableInPolyTime (fun p : Route × Nat => reach p.1 p.2) (encPair encRoute N) B := by
  let d := encPair encRoute N
  let q := fst encRoute N
  let item := snd d T
  let v := (fst d T).snd'
  let ts := mapWithInput (f := fun (p : Route × Nat) t => table p.2 t) q.fst'
    (table_poly.comp (v.prod item))
  let setup := ((const (encOut := N) 0).prod ts).prod q.snd'
  let solved := (CoverEliminate.Order.answer_poly 3).comp setup
  unfold reach network
  exact optionGetDWithInput solved (const false)

theorem attempt_poly : ComputableInPolyTime attempt C (encOption encRoute) :=
  compile_poly.comp ((id' (encIn := C)).prod Symbolic.repeated_poly)

#print axioms order_poly
#print axioms prepare_poly
#print axioms compile_poly
#print axioms reach_poly
#print axioms attempt_poly

end CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables
