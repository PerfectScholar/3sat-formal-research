import ResidualLinearPacketSyndromeWedgeSourceSeeds

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.SourceSeeds

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.NonGrowingPivot.Overlap.PairModes
open CanonicalResidual.PhaseJoin.AffineRows (encEqn)

set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev C := encCNF
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev G := XORSAT.encoding
private abbrev L := encClause N
private abbrev Ns := encList N
private abbrev A := encPair N C
private abbrev Q := encPair G Es

theorem host_poly : ComputableInPolyTime host C C :=
  NAE.listFlatMap_poly NAEEUThreeSAT.computableInPolyTime_clause

theorem offset_poly : ComputableInPolyTime offset C N :=
  unary_to_binary.comp ((length_list L).comp (LinearPacket.Hardness.source_poly wire))

private theorem portAt_poly : ComputableInPolyTime (fun p : Nat × NAE.Wire => wirePins p.1 p.2)
    (encPair N E) encBoard := by
  let shift := fst N E
  let input := snd N E
  let read (i : Nat) := binary_add' shift ((NAE.placedName_poly wire).comp (input.prod (const i)))
  let first := ((read 1).prod (read 2)).prod (const (encOut := B) false)
  let third := ((read 1).prod (read 3)).prod (const (encOut := B) false)
  exact cons' first (cons' third (const []))

theorem portSeeds_poly : ComputableInPolyTime portSeeds C encBoard := by
  let env := encPair N Es
  let wires := NAE.wires_poly.comp host_poly
  have visit : ComputableInPolyTime (fun p : Nat × List NAE.Wire => p.2.flatMap (wirePins p.1))
      env encBoard :=
    flatMapWithInput (f := fun (p : Nat × List NAE.Wire) w => wirePins p.1 w)
      (snd N Es) (portAt_poly.comp ((fst env E).fst'.prod (snd env E)))
  exact visit.comp (offset_poly.prod wires)

private theorem addressAt_poly : ComputableInPolyTime (fun p : Nat × Nat => addressAt p.1 p.2) E N :=
  binary_add' (fst N N) (binary_mul' (const 2) (snd N N))

private theorem quartetAt_poly : ComputableInPolyTime (fun p : Nat × Clause Nat => quartetAt p.1 p.2)
    (encPair N L) encEqn := by
  let n := fst N L
  let r := snd N L
  let v (i : Nat) := ((EUThreeSAT.computableInPolyTime_literalAt i).comp r).fst'
  let shifted (i : Nat) := addressAt_poly.comp (n.prod (binary_add' (v i) (const 1)))
  let ref := addressAt_poly.comp (n.prod (const 0))
  let names := cons' (shifted 0) (cons' (shifted 1) (cons' (shifted 2) (cons' ref (const []))))
  exact encAffineEquation_mk_polyTime N names (const false)

theorem shadow_poly : ComputableInPolyTime shadow C G := by
  let env := fst A L
  have walk : ComputableInPolyTime (fun p : Nat × CNF Nat => p.2.map (quartetAt p.1)) A G :=
    mapWithInput (f := fun (p : Nat × CNF Nat) c => quartetAt p.1 c)
      (snd N C) (quartetAt_poly.comp (env.fst'.prod (snd A L)))
  exact walk.comp (offset_poly.prod id')

theorem vertices_poly : ComputableInPolyTime vertices C Ns := by
  let n := fst N Ns
  let e := encPair N Ns
  let k := snd e N
  let base := ((CNF.computableInPolyTime_vars N).comp (snd N C))
  have mapped : ComputableInPolyTime
      (fun p : Nat × List Nat => p.2.map (fun v => addressAt p.1 (v+1))) e Ns :=
    mapWithInput (f := fun (p : Nat × List Nat) v => addressAt p.1 (v+1))
      (snd N Ns) (addressAt_poly.comp ((fst e N).fst'.prod (binary_add' k (const 1))))
  let core := mapped.comp ((fst N C).prod base)
  let ref := addressAt_poly.comp ((fst N C).prod (const 0))
  exact ((AutarkyProfile.dedup_poly N).comp (cons' ref core)).comp (offset_poly.prod id')

theorem pairs_poly : ComputableInPolyTime pairs Ns Es := by
  let ctx := encPair Ns N
  let outer := fst ctx N
  let y := snd ctx N
  let accepted := filterWithInput (test := fun (p : List Nat × Nat) v => p.2 < v)
    (fst Ns N) (binary_lt' outer.snd' y)
  have row : ComputableInPolyTime (fun p : List Nat × Nat =>
      (p.1.filter (fun y => p.2 < y)).map (fun y => (p.2,y))) ctx Es :=
    mapWithInput (f := fun (p : List Nat × Nat) y => (p.2,y)) accepted (outer.snd'.prod y)
  exact flatMapWithInput (f := fun (ns : List Nat) x => (ns.filter (fun y => x < y)).map (fun y => (x,y)))
    (id' (encIn := Ns)) row

theorem tests_poly : ComputableInPolyTime (fun p : XORSAT.System × Edge => tests p.1 p.2)
    (encPair G E) B := by
  let e := snd G E
  let row := encAffineEquation_mk_polyTime N (cons' e.fst' (cons' e.snd' (const []))) (const true)
  exact bool_not.comp (XORSAT.computableInPolyTime_solve.comp (cons' row (fst G E)))

theorem shadowSeeds_poly : ComputableInPolyTime shadowSeeds C encBoard := by
  let offered := pairs_poly.comp vertices_poly
  let chosen := filterWithInput (test := fun (p : XORSAT.System × List Edge) e => tests p.1 e)
    (snd G Es) (tests_poly.comp ((fst Q E).fst'.prod (snd Q E)))
  let pack := map ((id' (encIn := E)).prod (const (encOut := B) false))
  exact pack.comp (chosen.comp (shadow_poly.prod offered))

theorem seeds_poly : ComputableInPolyTime seeds C encBoard := listAppend' portSeeds_poly shadowSeeds_poly

attribute [local irreducible] PairFusion.Joint.solveCNF toPositiveOneInExactThreeSATThree in
theorem solve_poly : ComputableInPolyTime solve C (encOption B) := by
  unfold solve
  exact PairFusion.Joint.solveCNF_poly.comp
    (id'.prod (seeds_poly.comp computableInPolyTime_toPositiveOneInExactThreeSATThree))

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.SourceSeeds
