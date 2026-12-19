import ResidualColourPaletteBoundaryGateWitnessComponents
import ResidualColourPaletteBoundaryGateWitnessNative
import ResidualProbeSharedSeedPairCoverAdditiveNative

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessSplit

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverAdditive (parts_poly)
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay
open GuardImplicationTable (Oracle)
open Support (Bank Table Scope Setup)

set_option maxRecDepth 6500
set_option maxHeartbeats 1750000

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev E := encList C
private abbrev I := encPair (encList (encPair (encPair L L) R)) C
private abbrev O := GuardImplicationTable.encOracle
private abbrev D := GuardImplicationTable.encRows
private abbrev H := encPair D C
private abbrev S := encPair H R
private abbrev Names := encList N
private abbrev G := encList Names
private abbrev Z := encPair R N
private abbrev Zs := encList Z
private abbrev J := encPair D Zs
private abbrev A := encPair N N
private abbrev As := encList A
private abbrev K := encPair (encPair D R) R
private abbrev Q := encPair B S

private theorem viable_poly : ComputableInPolyTime viable (encPair D R) R := by
  let input := encPair D R
  let l := snd input L
  exact filterWithInput (snd D R)
    (Support.allowed_pair_poly.comp ((fst input L).fst'.prod (l.prod l)))

theorem trim_poly : ComputableInPolyTime trim H C :=
  mapWithInput (f := fun (s : Scope) r => viable (s.1,r)) (snd D C)
    (viable_poly.comp ((fst H R).fst'.prod (snd H R)))

private theorem across_poly : ComputableInPolyTime across K B := by
  let node := fst K L
  let allowed := GuardImplicationTable.read_poly.comp (node.fst'.fst'.prod (snd K L))
  let claimed := node.snd'
  let pair := encPair R R
  have allContained : ComputableInPolyTime (fun p : Clause Nat × Clause Nat => p.2.all p.1.contains) pair B :=
    allWithInput (snd R R) (contains (fst pair L).fst' (snd pair L))
  exact allWithInput (fst (encPair D R) R).snd' (allContained.comp (allowed.prod claimed))

private theorem coupled_poly : ComputableInPolyTime coupled (encPair (encPair D Z) Z) B := by
  let head := fst (encPair D Z) Z
  let dest := snd (encPair D Z) Z
  let same := beq head.snd'.snd' dest.snd'
  let compare := across_poly.comp ((head.fst'.prod head.snd'.fst').prod dest.fst')
  exact bool_and' (bool_not.comp same) (bool_not.comp compare)

private theorem links_poly : ComputableInPolyTime links J As := by
  let branch := encPair J Z
  let select := (fst branch Z).fst'.fst'.prod (fst branch Z).snd'
  let test := coupled_poly.comp (select.prod (snd branch Z))
  have near := filterWithInput (test := fun (p : (Table × Indexed) × (Clause Nat × Nat)) v =>
    coupled ((p.1.1,p.2),v)) (fst J Z).snd' test
  have row := mapWithInput (f := fun (p : (Table × Indexed) × (Clause Nat × Nat)) v =>
    (p.2.2,v.2)) near ((fst branch Z).snd'.snd'.prod (snd branch Z).snd')
  exact flatMapWithInput (f := fun (p : Table × Indexed) u =>
    (p.2.filter fun v => coupled ((p.1,u),v)).map fun v => (u.2,v.2)) (snd D Zs) row

private theorem groups_poly : ComputableInPolyTime indexGroups J G := by
  let names := (ComputableInPolyTime.map (snd R N)).comp (snd D Zs)
  have machine := parts_poly.comp (links_poly.prod names)
  refine machine.of_enc_eq ?_
  intro q
  unfold indexGroups
  rfl

private theorem piece_poly : ComputableInPolyTime piece (encPair Zs Names) C := by
  let q := encPair Zs Names
  have chosen := filterWithInput
    (test := fun (p : Indexed × List Nat) (e : Clause Nat × Nat) => p.2.contains e.2)
    (fst Zs Names) (contains (fst q Z).snd' (snd q Z).snd')
  exact (ComputableInPolyTime.map (fst R N)).comp chosen

theorem components_poly : ComputableInPolyTime components H E := by
  have transport : ComputableInPolyTime (id (α := Clause Nat × Nat))
      (encPair R encUnary) Z :=
    (((fst R encUnary).prod (unary_to_binary.comp (snd R encUnary)))).of_enc_eq (fun _ => rfl)
  let indexed := (ComputableInPolyTime.map transport).comp (zipIdx R)
  have grouped := mapWithInput (f := fun (p : Table × Indexed) ns => piece (p.2,ns))
    groups_poly (piece_poly.comp ((fst J Names).snd'.prod (snd J Names)))
  have program := grouped.comp ((fst D C).prod (indexed.comp (snd D C)))
  refine program.of_enc_eq ?_
  intro s
  simp only [Function.comp_def,List.map_id_fun]
  rfl

theorem project_table_poly : ComputableInPolyTime projectTable (encPair D R) D := by
  let q := encPair D R
  let job := encPair q L
  let p := snd q L
  let read := GuardImplicationTable.read_poly.comp ((fst q L).fst'.prod p)
  let pair := encPair R R
  have restrict : ComputableInPolyTime (fun x : Clause Nat × Clause Nat => x.2.filter x.1.contains) pair R :=
    filterWithInput (snd R R) (contains (fst pair L).fst' (snd pair L))
  let backed := restrict.comp (read.prod (fst q L).snd')
  have scan := mapWithInput
    (f := fun (x : Table × Clause Nat) l => (l,x.2.filter (GuardImplicationTable.read x.1 l).contains))
    (snd D R) (p.prod backed)
  exact scan.of_enc_eq (fun _ => rfl)

theorem local_setup_poly : ComputableInPolyTime localSetup H S := by
  let letters := (CanonicalResidual.AutarkyProfile.dedup_poly L).comp ((flatten L).comp (snd D C))
  let table := project_table_poly.comp ((fst D C).prod letters)
  exact ((table.prod (snd D C)).prod letters).of_enc_eq (fun _ => rfl)

theorem local_yes_poly : ComputableInPolyTime localYes (encPair S C) B :=
  (Witness.any_seed_poly.comp local_setup_poly).comp ((fst S C).fst'.fst'.prod (snd S C))

private theorem short_poly : ComputableInPolyTime Backbone.short R B :=
  unary_le' (length_list L) (const 2)

theorem prepare_poly : ComputableInPolyTime prepare C Q := by
  have binary : ComputableInPolyTime Cones.board C C :=
    filterWithInput id' (short_poly.comp (snd C R))
  have long : ComputableInPolyTime Cones.wide C C :=
    filterWithInput id' (bool_not.comp (short_poly.comp (snd C R)))
  let order := GuardImplicationTable.vertices_poly
  let core := GuardImplicationTable.build_poly.comp binary
  let job := encPair O (encPair R C)
  let frontier := snd O (encPair R C)
  let table := Support.cache_poly.comp ((fst O (encPair R C)).prod frontier.fst')
  have finish := (fst O (encPair R C)).fst'.prod ((table.prod frontier.snd').prod frontier.fst')
  exact (finish.comp (core.prod (order.prod long))).of_enc_eq (fun _ => rfl)

theorem attempt_poly : ComputableInPolyTime attempt Q (encOption B) := by
  let job := encPair S C
  let parts := components_poly.comp ((fst S C).fst'.fst'.prod (snd S C))
  have checked := allWithInput
    (test := fun (x : Setup × CNF Nat) r => localYes (x.1,r))
    parts (local_yes_poly.comp ((fst job C).fst'.prod (snd job C)))
  let empty := contains (snd S C) (const ([] : Clause Nat))
  let fail := const (encIn := job) (encOut := encOption B) (some false)
  let pass := const (encIn := job) (encOut := encOption B) (some true)
  let miss := const (encIn := job) (encOut := encOption B) none
  let finish := empty.ite fail (checked.ite pass miss)
  let plan := ((snd B S).prod (trim_poly.comp (snd B S).fst'))
  have machine := (fst B S).ite (const (some false)) (finish.comp plan)
  exact machine.of_enc_eq (fun _ => rfl)

theorem run_bank_poly : ComputableInPolyTime runBank E (encOption B) := by
  let main := attempt_poly.comp (prepare_poly.comp (flatten R))
  let keep := (optionSome B).comp (snd E B)
  refine (optionElimWithInput (body := fun (_ : Bank) b => some b)
    main Witness.run_bank_poly keep).of_enc_eq ?_
  intro b
  unfold runBank
  simp only [Function.comp_def]
  cases attempt (prepare b.flatten) <;> rfl

theorem run_poly : ComputableInPolyTime run I (encOption B) := by
  have lift (solve : Bank → Option Bool) (certificate : ComputableInPolyTime solve E (encOption B)) :
      ComputableInPolyTime (fun q : Input => (Leaves.compile q).bind solve) I (encOption B) := by
    let finish := certificate.comp (snd I E)
    have machine := optionElimWithInput (body := fun (_ : Input) b => solve b)
      Leaves.compile_poly (const (encOut := encOption B) none) finish
    exact machine.of_enc_eq (fun q => by cases Leaves.compile q <;> rfl)
  exact (lift runBank run_bank_poly).of_enc_eq (fun _ => rfl)

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessSplit
