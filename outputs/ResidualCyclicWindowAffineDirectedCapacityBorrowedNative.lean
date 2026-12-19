import ResidualCyclicWindowAffineDirectedCapacityBorrowed

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin CanonicalResidual.PinSummary.ExteriorScope
open AffineAbsorption (State)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins
open Shared (compatible)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxRecDepth 18000
set_option maxHeartbeats 7000000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev U := encUnary
private abbrev N := encNat
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev O := GuardImplicationTable.encOracle
private abbrev M := encPair L L
private abbrev P := encPair (encPair R L) (encPair M M)
private abbrev Ps := encList P
private abbrev Pos := encPair O (encPair F F)
private abbrev I := encPair (encPair Pos R) L
private abbrev Q := encPair (encPair O F) (encPair (encPair R L) M)
private abbrev Out := encOption F

private theorem remaining_poly : ComputableInPolyTime (fun p : Clause Nat × Lit => remaining p.1 p.2) (encPair R L) R := by
  let p := fst (encPair R L) L
  let l := snd (encPair R L) L
  exact filterWithInput (test := fun (p : Clause Nat × Lit) l => l != p.2)
    (fst R L) (bool_not.comp (beq l p.snd'))

attribute [local irreducible] compatible in
private theorem stable_poly : ComputableInPolyTime
    (fun p : (Oracle × CNF Nat) × ((Clause Nat × Lit) × Move) => stable p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2) Q B := by
  let p := fst Q R
  let s := snd Q R
  let q := fst (encPair Q R) L
  let z := snd (encPair Q R) L
  let o := q.fst'.fst'.fst'
  let rule := q.fst'.snd'
  let d := rule.fst'.snd'
  let host := rule.snd'.fst'
  let next := rule.snd'.snd'
  let orig := Shared.compatible_poly.comp (o.prod (d.prod z))
  let watched := Shared.compatible_poly.comp (o.prod (host.prod z))
  let new := Shared.compatible_poly.comp (o.prod (next.prod z))
  let safe := bool_or' (bool_not.comp orig) (bool_or' (bool_not.comp watched) new)
  let row := allWithInput
    (test := fun (p : ((Oracle × CNF Nat) × ((Clause Nat × Lit) × Move)) × Clause Nat) z =>
      !compatible p.1.1.1 p.1.2.1.2 z || (!compatible p.1.1.1 p.1.2.2.1 z || compatible p.1.1.1 p.1.2.2.2 z))
    (snd Q R) safe
  let scan := allWithInput
    (test := fun (p : (Oracle × CNF Nat) × ((Clause Nat × Lit) × Move)) s => s == p.2.1.1 ||
      s.all fun z => !compatible p.1.1 p.2.1.2 z || (!compatible p.1.1 p.2.2.1 z || compatible p.1.1 p.2.2.2 z))
    (fst (encPair O F) (encPair (encPair R L) M)).snd'
    (bool_or' (beq s p.snd'.fst'.fst') row)
  let inp := id' (encIn := Q)
  let y := inp.snd'.snd'.snd'
  exact bool_and' (Shared.compatible_poly.comp (inp.fst'.fst'.prod (y.prod y))) scan

attribute [local irreducible] stable remaining in
private theorem read_poly : ComputableInPolyTime
    (fun p : ((Position × Clause Nat) × Lit) × Lit => read p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair I L) (encOption L) := by
  let W := encPair I L
  let p := fst W L
  let y := snd W L
  let env := p.fst'.fst'.fst'
  let r := p.fst'.fst'.snd'
  let d := p.fst'.snd'
  let x := p.snd'
  let test := stable_poly.comp ((env.fst'.prod env.snd'.fst').prod ((r.prod d).prod (x.prod y)))
  let source := remaining_poly.comp (((fst I L).fst'.snd').prod (fst I L).snd')
  exact findWithInput (test := fun (p : ((Position × Clause Nat) × Lit) × Lit) y =>
    stable p.1.1.1.1 p.1.1.1.2.1 p.1.1.2 p.1.2 (p.2,y)) source test

attribute [local irreducible] read in
private theorem read_witness_poly : ComputableInPolyTime
    (fun p : ((Position × Clause Nat) × Lit) × Clause Nat => readWitness p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair I R) (encOption P) := by
  let W := encPair I R
  let packed := fst I R
  let proxy := snd I R
  let x := listGetDWithInput proxy (const (encOut := U) 0) (0,false)
  let y := listGetDWithInput proxy (const (encOut := U) 1) (0,false)
  let first := read_poly.comp (packed.prod x)
  let second := read_poly.comp (packed.prod y)
  let D := encPair W L
  let p := (fst D L).fst'
  let u := (fst D L).snd'
  let v := snd D L
  let source := packed.fst'.snd'.prod packed.snd'
  let choose := (source.comp p).prod (((x.comp p).prod u).prod ((y.comp p).prod v))
  let next := optionMapWithInput
    (f := fun (q : (((Position × Clause Nat) × Lit) × Clause Nat) × Lit) v =>
      ((q.1.1.1.2,q.1.1.2),((q.1.2.getD 0 (0,false),q.2),(q.1.2.getD 1 (0,false),v))))
    (second.comp (fst W L)) choose
  let found := optionElimWithInput
    (body := fun (p : ((Position × Clause Nat) × Lit) × Clause Nat) u =>
      (read p.1.1.1 p.1.1.2 p.1.2 (p.2.getD 1 (0,false))).map fun v =>
        ((p.1.1.2,p.1.2),((p.2.getD 0 (0,false),u),(p.2.getD 1 (0,false),v))))
    first (const none) next
  let width := beq ((length_list L).comp proxy) (const (encOut := U) 2)
  refine (width.ite found (const none)).of_enc_eq fun p => ?_
  have bind_eq (u : Option Lit) (k : Lit → Option Plan) : u.bind k = u.elim none k := by
    cases u <;> rfl
  simp [readWitness,bind_eq]

attribute [local irreducible] readWitness remaining in
theorem propose_poly : ComputableInPolyTime (fun p : Position × Clause Nat => propose p.1 p.2)
    (encPair Pos R) (encOption P) := by
  let p := fst (encPair Pos R) L
  let d := snd (encPair Pos R) L
  let trial := findSome_poly (offer := fun q w => readWitness q.1.1 q.1.2 q.2 w)
    ((fst (encPair Pos R) L).fst'.snd'.snd') read_witness_poly
  let width := unary_le' ((length_list L).comp (remaining_poly.comp (p.snd'.prod d))) (const (encOut := U) 2)
  exact findSome_poly
    (offer := fun (p : Position × Clause Nat) d =>
      if (remaining p.2 d).length ≤ 2 then p.1.2.2.findSome? (readWitness p.1 p.2 d) else none)
    (snd Pos R) ((width.ite trial (const none)).of_enc_eq (fun _ => by simp only [Function.comp_apply,decide_eq_true_eq]))

attribute [local irreducible] compatible in
theorem trim_poly : ComputableInPolyTime (fun p : Oracle × Clause Nat => trim p.1 p.2) (encPair O R) R := by
  let q := fst (encPair O R) L
  let x := snd (encPair O R) L
  exact filterWithInput (test := fun (p : Oracle × Clause Nat) l => compatible p.1 l l) (snd O R)
    (Shared.compatible_poly.comp (q.fst'.prod (x.prod x)))

attribute [local irreducible] trim GuardImplicationTable.build in
theorem prepare_poly : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => prepare p.1 p.2)
    (encPair F F) Pos := by
  let q := encPair O F
  let p := fst q R
  let row := snd q R
  let live := mapWithInput (f := fun (p : Oracle × CNF Nat) r => trim p.1 r)
    (snd O F) (trim_poly.comp (p.fst'.prod row))
  let width := length_list L
  let wide := filter (unary_lt' (const (encOut := U) 2) width)
  let pair := filter (beq width (const (encOut := U) 2))
  let batch := (fst O F).prod ((wide.prod pair).comp live)
  exact batch.comp ((GuardImplicationTable.build_poly.comp (fst F F)).prod (snd F F))

attribute [local irreducible] propose in
theorem plans_poly : ComputableInPolyTime plans Pos Ps := by
  let D := encPair Pos R
  let output := optionElimWithInput (body := fun (_ : Position × Clause Nat) q => [q])
    propose_poly (const []) (cons' (snd D P) (const []))
  let joined := flatMapWithInput (f := fun p r => (propose p r).elim [] (fun q => [q]))
    (snd O (encPair F F)).fst' output
  refine joined.of_enc_eq fun p => ?_
  apply congrArg Ps
  unfold plans
  generalize p.2.1 = ds
  induction ds with
  | nil => rfl
  | cons r rest ih => cases h : propose p r <;> simp [h,ih]

attribute [local irreducible] compatible in
private theorem together_poly : ComputableInPolyTime
    (fun p : (Oracle × Plan) × Plan => together p.1.1 p.1.2 p.2) (encPair (encPair O P) P) B := by
  let C := encPair (encPair O P) P
  let here := fst (encPair C M) M
  let y := snd (encPair C M) M
  let p := here.fst'
  let x := here.snd'
  let o := p.fst'.fst'
  let test := Shared.compatible_poly.comp (o.prod (x.snd'.prod y.snd'))
  let ctx := fst C M
  let q := ctx.snd'
  let left := ctx.fst'.snd'
  let moves : ComputableInPolyTime (fun p : Plan => [p.2.1,p.2.2]) P (encList M) :=
    cons' (snd (encPair R L) (encPair M M)).fst' (cons' (snd (encPair R L) (encPair M M)).snd' (const []))
  let scans := allWithInput
    (test := fun (p : ((Oracle × Plan) × Plan) × Move) (y : Move) => compatible p.1.1.1 p.2.2 y.2)
    (moves.comp q) test
  let pair := allWithInput
    (test := fun (p : (Oracle × Plan) × Plan) (x : Move) => [p.2.2.1,p.2.2.2].all fun (y : Move) => compatible p.1.1 x.2 y.2)
    (moves.comp (fst (encPair O P) P).snd') scans
  let a := fst (encPair O P) P
  let b := snd (encPair O P) P
  let old := Shared.compatible_poly.comp (a.fst'.prod (a.snd'.fst'.snd'.prod b.fst'.snd'))
  exact bool_or' (beq a.snd' b) (bool_or' (bool_not.comp old) pair)

attribute [local irreducible] remaining in
private theorem clauses_poly : ComputableInPolyTime clauses Ps F :=
  map (remaining_poly.comp (fst (encPair R L) (encPair M M)))

attribute [local irreducible] prepare plans together clauses in
theorem project_poly : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => project p.1 p.2) (encPair F F) Out := by
  let Pack := encPair F (encPair O Ps)
  let W := encPair Pack P
  let p := fst W P
  let r := snd W P
  let ps := (snd F (encPair O Ps)).snd'
  let inner := allWithInput (test := fun (p : (CNF Nat × (Oracle × List Plan)) × Plan) r =>
    together p.1.2.1 p.2 r) (ps.comp (fst Pack P))
    (together_poly.comp ((p.fst'.snd'.fst'.prod p.snd').prod r))
  let outer := allWithInput (test := fun (p : CNF Nat × (Oracle × List Plan)) q =>
    p.2.2.all (together p.2.1 q)) ps inner
  let out := listAppend' (fst F (encPair O Ps)) (clauses_poly.comp ps)
  let run := outer.ite ((optionSome F).comp out) (const none)
  let wrap := (fst F F).prod (((fst O (encPair F F)).prod plans_poly).comp prepare_poly)
  exact (run.comp wrap).of_enc_eq fun _ => rfl

#print axioms propose_poly
#print axioms plans_poly
#print axioms project_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed
