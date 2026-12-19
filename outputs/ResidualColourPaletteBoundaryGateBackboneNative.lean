import ResidualColourPaletteBoundaryGateBackbone
import ResidualColourPaletteBoundaryGateTwoPortsNative

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.Backbone

open Cslib.Logic.PL Cslib.Complexity
open Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.BinaryFrameMonomials.SharedProjection (clauseCheck clauseCheck_poly)
open Interface (Names)

set_option maxRecDepth 6500
set_option maxHeartbeats 1800000

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev E := encList C
private abbrev I := encPair (encList (encPair (encPair L L) R)) C
private abbrev O := GuardImplicationTable.encOracle
private abbrev S := encPair O (encList N)
private abbrev D := encPair (encOption B) L
private abbrev Entry := encPair N D
private abbrev T := encList Entry
private abbrev Q := encPair S N

private theorem related_poly :
    ComputableInPolyTime (fun p : Oracle × (Nat × Literal Nat) => related p.1 p.2.1 p.2.2)
      (encPair O (encPair N L)) B := by
  let pair := snd O (encPair N L)
  let lhs := pair.fst'.prod (const (encOut := B) true)
  let rhs := pair.snd'
  let query := GuardImplicationTable.precedes_poly
  let source := fst O (encPair N L)
  exact bool_and' (query.comp (source.prod (lhs.prod rhs))) (query.comp (source.prod (rhs.prod lhs)))

private theorem equivalent_poly :
    ComputableInPolyTime (fun p : Oracle × (Nat × Nat) => equivalent p.1 p.2.1 p.2.2)
      (encPair O (encPair N N)) B := by
  let pair := snd O (encPair N N)
  let arguments (s : Bool) :=
    (fst O (encPair N N)).prod (pair.fst'.prod (pair.snd'.prod (const (encOut := B) s)))
  exact bool_or' (related_poly.comp (arguments true)) (related_poly.comp (arguments false))

private theorem representative_poly : ComputableInPolyTime representative Q L := by
  let args := fst Q N
  let name := snd Q N
  let source := args.fst'.fst'
  let chosen := findWithInput
    (test := fun (q : Scope × Nat) y => equivalent q.1.1 q.2 y)
    ((fst S N).snd') (equivalent_poly.comp (source.prod (args.snd'.prod name)))
  let signed := related_poly.comp (source.prod (args.snd'.prod (name.prod (const true))))
  have painted := optionMapWithInput
    (f := fun (q : Scope × Nat) y => (y,related q.1.1 q.2 (y,true))) chosen (name.prod signed)
  exact optionGetDWithInput painted ((snd S N).prod (const true))

private theorem choose_poly : ComputableInPolyTime choose Q D := by
  let name := (snd S N).prod (const (encOut := B) true)
  have test (sign : Bool) :=
    clauseCheck_poly.comp ((fst S N).fst'.prod (cons' ((snd S N).prod (const sign)) (const [])))
  exact (test true).ite ((const (some true)).prod name)
    ((test false).ite ((const (some false)).prod name) ((const none).prod representative_poly))

theorem entries_poly : ComputableInPolyTime entries S T :=
  mapWithInput (f := fun (q : Scope) x => (x,choose (q,x))) (snd O (encList N))
    ((snd S N).prod choose_poly)

theorem lookup_poly : ComputableInPolyTime lookup (encPair T N) D := by
  let input := encPair T N
  let destination := snd input Entry
  let chosen := findWithInput (test := fun (q : Table × Nat) (e : Nat × Datum) => e.1 == q.2)
    (fst T N) (beq destination.fst' (fst input Entry).snd')
  let result := optionMapWithInput (f := fun (_ : Table × Nat) (e : Nat × Datum) => e.2)
    chosen destination.snd'
  exact optionGetDWithInput result ((const none).prod ((snd T N).prod (const true)))

private theorem view_poly : ComputableInPolyTime view (encPair T L) D := by
  let p := encPair D B
  let tag := (fst D B).fst'
  let l := (fst D B).snd'
  let s := snd D B
  have fixed := optionMapWithInput (f := fun (q : Datum × Bool) b => b == q.2)
    tag (beq (snd p B) (fst p B).snd')
  have symbol := s.ite l (l.fst'.prod (bool_not.comp l.snd'))
  have job := (lookup_poly.comp ((fst T L).prod (snd T L).fst')).prod (snd T L).snd'
  exact (fixed.prod symbol).comp job

private theorem residual_poly : ComputableInPolyTime residual (encList D) (encOption R) := by
  let src := snd (encList D) D
  have satisfied := anyWithInput (test := fun (_ : List View) v => v.1 == some true) id'
    (beq src.fst' (const (some true)))
  have keep : ComputableInPolyTime (fun p : List View × View => !p.2.1.isSome)
      (encPair (encList D) D) B :=
    (bool_not.comp (optionIsSome src.fst')).of_enc_eq (fun _ => rfl)
  have retain : ComputableInPolyTime (fun ls : List View => ls.filter (fun v => !v.1.isSome))
      (encList D) (encList D) :=
    filterWithInput id' keep
  have literals := (ComputableInPolyTime.map (snd (encOption B) L)).comp retain
  have tidy := (CanonicalResidual.AutarkyProfile.dedup_poly L).comp literals
  exact satisfied.ite (const none) ((optionSome R).comp tidy)

private theorem row_poly : ComputableInPolyTime row (encPair T R) (encOption R) := by
  let input := encPair T R
  have scan := mapWithInput (f := fun (q : Table × Clause Nat) l => view (q.1,l))
    (snd T R) (view_poly.comp ((fst input L).fst'.prod (snd input L)))
  exact residual_poly.comp scan

theorem rewrite_poly : ComputableInPolyTime rewrite (encPair T C) C := by
  let input := encPair T C
  let r := row_poly.comp ((fst input R).fst'.prod (snd input R))
  have singleton : ComputableInPolyTime (Option.toList (α := Clause Nat)) (encOption R) C :=
    (optionElimWithInput (body := fun (_ : Option (Clause Nat)) c => [c])
      (id' (encIn := encOption R)) (const [])
      (cons' (snd (encOption R) R) (const []))).of_enc_eq (fun a => by cases a <;> rfl)
  have compact := flatMapWithInput
    (f := fun (q : Table × CNF Nat) c => (row (q.1,c)).toList) (snd T C) (singleton.comp r)
  have clean : ComputableInPolyTime
      (fun f : CNF Nat => f.filter (fun c => !SignedPropagationSubstitution.tautology c)) C C :=
    filterWithInput id' (bool_not.comp (HornPair.tautology_poly.comp (snd C R)))
  have same (t : Table) (f : CNF Nat) :
      f.filterMap (fun c => row (t,c)) = f.flatMap (fun c => (row (t,c)).toList) := by
    induction f with
    | nil => rfl
    | cons c f ih => cases h : row (t,c) <;> simp [h,ih]
  refine (clean.comp compact).of_enc_eq ?_
  intro q
  unfold rewrite
  rw [same]
  rfl

private theorem short_poly : ComputableInPolyTime short R B :=
  unary_le' (length_list L) (const 2)

private theorem binary_poly : ComputableInPolyTime binary E C :=
  filterWithInput (flatten R) (short_poly.comp (snd E R))

private theorem split_rows_poly : ComputableInPolyTime splitRows E E := by
  have long : ComputableInPolyTime (fun f : CNF Nat => f.filter (fun c => !short c)) C C :=
    filterWithInput id' (bool_not.comp (short_poly.comp (snd C R)))
  exact cons' binary_poly (ComputableInPolyTime.map long)

private theorem scope_poly : ComputableInPolyTime scope E S :=
  (GuardImplicationTable.build_poly.comp binary_poly).prod
    ((CNF.computableInPolyTime_distinctVars N).comp (flatten R))

private theorem contract_with_poly : ComputableInPolyTime contractWith (encPair E S) E := by
  let input := encPair T E
  have scan := mapWithInput (f := fun (q : Table × Bank) f => rewrite (q.1,f)) (snd T E)
    (rewrite_poly.comp ((fst input C).fst'.prod (snd input C)))
  have machine := (split_rows_poly.comp scan).comp ((entries_poly.comp (snd E S)).prod (fst E S))
  refine machine.of_enc_eq ?_
  intro q
  unfold contractWith
  rfl

theorem contract_poly : ComputableInPolyTime contract E E :=
  contract_with_poly.comp (id'.prod scope_poly)

theorem run_bank_poly : ComputableInPolyTime runBank E (encOption B) := by
  let conflicting := (snd E S).fst'.fst'
  have decideRest := TwoPorts.solve_bank_poly.comp contract_with_poly
  have machine := (conflicting.ite (const (some false)) decideRest).comp (id'.prod scope_poly)
  refine machine.of_enc_eq ?_
  intro b
  unfold runBank
  rfl

theorem run_poly : ComputableInPolyTime run I (encOption B) := by
  have finish := run_bank_poly.comp (snd I E)
  refine (optionElimWithInput (body := fun (_ : Input) b => runBank b)
    Leaves.compile_poly (const none) finish).of_enc_eq ?_
  intro q
  unfold run
  cases Leaves.compile q <;> rfl

private def outputGate (x y z : Nat) : CNF Nat :=
  [[(x,false),(z,true)],[(y,false),(z,true)],[(x,true),(y,true),(z,false)]]

private def threeWires (s : Bool) : Bank :=
  [outputGate 0 2 1,outputGate 4 6 5,[[(1,false),(5,false)]],
    [[(0,s),(4,s)]],[[(2,s),(6,s)]]]

theorem three_wire_contraction :
    ((entries (scope (threeWires true))).map (fun e => e.2.2.1)).dedup.length = 1 ∧
    (entries (scope (threeWires true))).all (fun e => !e.2.1.isSome) = true ∧
    (contract (threeWires true)).flatten = [] := by
  decide +kernel

theorem paired_controls :
    TwoPorts.solveBank (threeWires true) = none ∧ runBank (threeWires true) = some true ∧
    ((entries (scope (threeWires false))).map (fun e => e.2.2.1)).dedup.length = 6 ∧
    runBank (threeWires false) = none := by
  decide +kernel

theorem pinned_controls :
    (entries (scope (threeWires true ++ [[[(0,false)]]]))).all (fun e => e.2.1.isSome) = true ∧
    runBank (threeWires true ++ [[[(0,false)]]]) = some true ∧
    runBank (threeWires true ++ [[[(1,true)]],[[(5,true)]]]) = some false := by
  decide +kernel

private def packetCore : Input :=
  ([(((0,true),(1,true)),[]),(((2,true),(3,true)),[])],
    [[(1,false),(5,false)],[(0,true),(4,true)],[(2,true),(6,true)]])

theorem actual_control : TwoPorts.run packetCore = none ∧ run packetCore = some true := by
  decide +kernel

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.Backbone
