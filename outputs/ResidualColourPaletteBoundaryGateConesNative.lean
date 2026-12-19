import ResidualColourPaletteBoundaryGateCones
import ResidualColourPaletteBoundaryGateBackboneNative

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.Cones

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope

set_option maxRecDepth 6500
set_option maxHeartbeats 1800000

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev E := encList C
private abbrev I := encPair (encList (encPair (encPair L L) R)) C
private abbrev D := GuardImplicationTable.encRows
private abbrev V := encList N
private abbrev H := encPair D C
private abbrev S := encPair H R
private abbrev P := encPair H L
private abbrev Key := encPair D L
private abbrev T := encPair Key R
private abbrev PaintCode := encPair (encPair D R) L

private theorem flip_poly : ComputableInPolyTime flip L L :=
  (fst N B).prod (bool_not.comp (snd N B))

private theorem short_poly : ComputableInPolyTime Backbone.short R B :=
  unary_le' (length_list L) (const 2)

private theorem board_poly : ComputableInPolyTime board C C :=
  filterWithInput (id' (encIn := C)) (short_poly.comp (snd C R))

private theorem wide_poly : ComputableInPolyTime wide C C :=
  filterWithInput (id' (encIn := C)) (bool_not.comp (short_poly.comp (snd C R)))

private theorem setup_poly : ComputableInPolyTime setup C S := by
  let boardTable := (GuardImplicationTable.build_poly.comp board_poly).snd'
  exact (boardTable.prod wide_poly).prod GuardImplicationTable.vertices_poly

private theorem reach_poly :
    ComputableInPolyTime (fun p : Rows × (Literal Nat × Literal Nat) => reach p.1 p.2.1 p.2.2)
      (encPair D (encPair L L)) B := GuardImplicationTable.path_poly

private theorem clash_poly : ComputableInPolyTime clash Key B := by
  let key := snd D L
  exact reach_poly.comp ((fst D L).prod (key.prod (flip_poly.comp key)))

private theorem test_poly (signed : Bool) :
    ComputableInPolyTime (fun p : Test × Literal Nat =>
      reach p.1.1.1 p.1.1.2 (if signed then p.2 else flip p.2)) (encPair T L) B := by
  let seed := (fst T L).fst'
  let word := snd T L
  cases signed
  · exact reach_poly.comp (seed.fst'.prod (seed.snd'.prod (flip_poly.comp word)))
  · exact reach_poly.comp (seed.fst'.prod (seed.snd'.prod word))

private theorem touch_poly : ComputableInPolyTime touch T B :=
  anyWithInput (snd Key R) (bool_or' (test_poly true) (test_poly false))

private theorem hit_poly : ComputableInPolyTime hit T B :=
  anyWithInput (snd Key R) (test_poly true)

private theorem falsified_poly : ComputableInPolyTime falsified T B := by
  let global := clash_poly.comp ((fst T L).fst'.fst'.prod (snd T L))
  exact allWithInput (snd Key R) (bool_or' (test_poly false) global)

private theorem safe_poly : ComputableInPolyTime safe P B := by
  let seed := (fst H L).fst'.prod (snd H L)
  let job := (seed.comp (fst P R)).prod (snd P R)
  let covers := bool_or' (bool_not.comp (touch_poly.comp job)) (hit_poly.comp job)
  exact bool_and' (bool_not.comp (clash_poly.comp seed)) (allWithInput (fst H L).snd' covers)

private theorem blocked_poly : ComputableInPolyTime blocked P B := by
  let seed := (fst H L).fst'.prod (snd H L)
  let job := (seed.comp (fst P R)).prod (snd P R)
  exact bool_or' (clash_poly.comp seed)
    (anyWithInput (fst H L).snd' (falsified_poly.comp job))

private theorem accepted_poly : ComputableInPolyTime accepted S R :=
  filterWithInput (snd H R) (safe_poly.comp ((fst S L).fst'.prod (snd S L)))

private theorem paint_poly : ComputableInPolyTime paint PaintCode V := by
  let src := fst PaintCode L
  let lit := snd PaintCode L
  have classify : ComputableInPolyTime (fun p : Paint × Literal Nat => reach p.1.1.1 p.1.2 p.2)
      (encPair PaintCode L) B := reach_poly.comp (src.fst'.fst'.prod (src.snd'.prod lit))
  have live := filterWithInput (test := fun (q : Paint) (l : Literal Nat) => reach q.1.1 q.2 l)
    (fst (encPair D R) L).snd' classify
  exact (ComputableInPolyTime.map (fst N B)).comp live

theorem domains_poly : ComputableInPolyTime domains S V := by
  let src := fst S L
  let classify := paint_poly.comp ((src.fst'.fst'.prod src.snd').prod (snd S L))
  exact flatMapWithInput accepted_poly classify

theorem denials_poly : ComputableInPolyTime denials S C := by
  have failed := filterWithInput (test := fun (s : Setup) (p : Literal Nat) => blocked (s.1,p))
    (snd H R) (blocked_poly.comp ((fst S L).fst'.prod (snd S L)))
  have unit : ComputableInPolyTime (fun p : Literal Nat => [flip p]) L R :=
    cons' flip_poly (const [])
  exact (ComputableInPolyTime.map unit).comp failed

private theorem reduce_with_poly : ComputableInPolyTime reduceWith (encPair E S) E := by
  let bank := fst E S
  let info := snd E S
  let ctx := encPair E V
  have wipe := UniformAutarky.erase_poly.comp ((snd ctx C).prod (fst ctx C).snd')
  have scan := mapWithInput
    (f := fun (p : Bank × List Nat) f => UniformAutarky.erase p.2 f) (fst E V) wipe
  let rem := scan.comp (bank.prod (domains_poly.comp info))
  have machine := cons' (denials_poly.comp info) rem
  refine machine.of_enc_eq ?_
  intro p
  unfold reduceWith
  rfl

theorem reduce_poly : ComputableInPolyTime reduce E E :=
  reduce_with_poly.comp (id'.prod (setup_poly.comp (flatten R)))

theorem run_bank_poly : ComputableInPolyTime runBank E (encOption B) := by
  let main := Backbone.run_bank_poly.comp reduce_poly
  let hasAnswer := (optionSome B).comp (snd E B)
  refine (optionElimWithInput (body := fun (_ : Bank) b => some b)
    main Backbone.run_bank_poly hasAnswer).of_enc_eq ?_
  intro b
  unfold runBank
  simp only [Function.comp_def]
  cases Backbone.runBank (reduce b) <;> rfl

theorem run_poly : ComputableInPolyTime run I (encOption B) := by
  let localSolve := run_bank_poly.comp (snd I E)
  refine (optionElimWithInput (body := fun (_ : Input) b => runBank b)
    Leaves.compile_poly (const none) localSolve).of_enc_eq ?_
  intro q
  unfold run
  cases Leaves.compile q <;> rfl

private def gate (x y z : Nat) : CNF Nat :=
  [[(x,false),(z,true)],[(y,false),(z,true)],[(x,true),(y,true),(z,false)]]

private def threeWires : Bank :=
  [gate 0 2 1,gate 4 6 5,[[(1,false),(5,false)]],[[(0,false),(4,false)]],[[(2,false),(6,false)]]]

theorem rescues_backbone_stall :
    Backbone.runBank threeWires = none ∧
    (reduce threeWires).flatten = [] ∧ runBank threeWires = some true := by
  decide +kernel

private def guarded (s : Bool) : Bank :=
  threeWires ++ [[[(0,s),(2,true),(1,true)]],[[(4,s),(6,true),(5,true)]]]

theorem guarded_controls :
    (reduce (guarded false)).flatten = [] ∧
    domains (setup (guarded true).flatten) = [] ∧
    [(1,true)] ∈ denials (setup (guarded true).flatten) ∧
    [(1,false)] ∈ denials (setup (guarded true).flatten) ∧
    runBank (guarded false) = some true ∧ runBank (guarded true) = some false := by
  decide +kernel

private def opposed : Bank :=
  [[[(0,false),(1,true)],[(1,false),(0,true)],[(0,true),(1,false),(2,true)]]]

theorem conflicting_autarkies :
    (0,true) ∈ accepted (setup opposed.flatten) ∧ (0,false) ∈ accepted (setup opposed.flatten) ∧
    1 ∈ paint (((setup opposed.flatten).1.1,(setup opposed.flatten).2),(0,true)) ∧
    1 ∈ paint (((setup opposed.flatten).1.1,(setup opposed.flatten).2),(0,false)) ∧
    (reduce opposed).flatten = [] := by
  decide +kernel

private def neutral : Bank :=
  [[[(0,true),(1,true),(2,true)],[(0,false),(1,false),(2,false)]]]

theorem neither_action :
    domains (setup neutral.flatten) = [] ∧ denials (setup neutral.flatten) = [] ∧
    (reduce neutral).flatten = neutral.flatten := by
  decide +kernel

private def remoteUnit : CNF Nat :=
  [[(0,false)],[(3,false),(1,false)],[(3,false),(2,false)],[(0,true),(1,true),(2,true)]]

theorem uses_remote_unit :
    reach (setup remoteUnit).1.1 (3,true) (0,false) = false ∧
    blocked ((setup remoteUnit).1,(3,true)) = true ∧
    [(3,false)] ∈ denials (setup remoteUnit) := by
  decide +kernel

private def packetCore : Input :=
  ([(((0,true),(1,true)),[]),(((2,true),(3,true)),[])],
    [[(1,false),(5,false)],[(0,false),(4,false)],[(2,false),(6,false)]])

theorem actual_control : Backbone.run packetCore = none ∧ run packetCore = some true := by
  decide +kernel

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.Cones
