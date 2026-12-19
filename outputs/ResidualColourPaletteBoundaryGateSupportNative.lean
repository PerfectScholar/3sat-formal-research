import ResidualColourPaletteBoundaryGateSupport
import ResidualColourPaletteBoundaryGateConesNative

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.Support

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open GuardImplicationTable (Oracle)
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay

set_option maxRecDepth 6500
set_option maxHeartbeats 1850000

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
private abbrev Q := encPair S L
private abbrev T := encPair S L

private theorem flip_poly : ComputableInPolyTime flip L L :=
  (fst N B).prod (bool_not.comp (snd N B))

private theorem compatible_poly : ComputableInPolyTime compatible (encPair O (encPair L L)) B := by
  let p := snd O (encPair L L)
  have pins := cons' p.fst' (cons' p.snd' (const []))
  exact bool_not.comp (UnitConsequences.rejects_poly.comp ((fst O (encPair L L)).prod pins))

theorem cache_poly : ComputableInPolyTime cache (encPair O R) D := by
  let ctx := encPair O R
  let row := encPair ctx L
  let src := fst row L
  let pair := src.snd'.prod (snd row L)
  have check : ComputableInPolyTime (fun p : ((Oracle × Clause Nat) × Literal Nat) × Literal Nat =>
      compatible (p.1.1.1,(p.1.2,p.2))) (encPair row L) B :=
    compatible_poly.comp (src.fst'.fst'.prod pair)
  have filterRow := filterWithInput
    (test := fun (p : (Oracle × Clause Nat) × Literal Nat) l => compatible (p.1.1,(p.2,l)))
    (fst ctx L).snd' check
  have scan := mapWithInput (f := fun (q : Oracle × Clause Nat) p =>
    (p,q.2.filter fun l => compatible (q.1,(p,l)))) (snd O R) ((snd ctx L).prod filterRow)
  exact scan.of_enc_eq (fun _ => rfl)

private theorem board_poly : ComputableInPolyTime Cones.board C C :=
  filterWithInput (id' (encIn := C)) (unary_le' ((length_list L).comp (snd C R)) (const 2))

private theorem wide_poly : ComputableInPolyTime Cones.wide C C :=
  filterWithInput (id' (encIn := C)) (bool_not.comp (unary_le' ((length_list L).comp (snd C R)) (const 2)))

theorem setup_poly : ComputableInPolyTime setup C S := by
  let alphabet := GuardImplicationTable.vertices_poly
  let binary := GuardImplicationTable.build_poly.comp board_poly
  have table := cache_poly.comp (binary.prod alphabet)
  exact (table.prod wide_poly).prod alphabet

theorem allowed_pair_poly :
    ComputableInPolyTime (fun p : Table × (Literal Nat × Literal Nat) => allowedPair p.1 p.2.1 p.2.2)
      (encPair D (encPair L L)) B := by
  let p := snd D (encPair L L)
  exact contains (GuardImplicationTable.read_poly.comp ((fst D (encPair L L)).prod p.fst')) p.snd'

theorem live_neighbors_poly : ComputableInPolyTime liveNeighbors T R := by
  let contacts := GuardImplicationTable.read_poly.comp ((fst S L).fst'.fst'.prod (snd S L))
  let job := encPair R R
  have keep : ComputableInPolyTime (fun p : Clause Nat × Clause Nat => p.2.filter p.1.contains) job R :=
    filterWithInput (snd R R) (contains (fst job L).fst' (snd job L))
  exact (keep.comp (contacts.prod (fst S L).snd')).of_enc_eq (fun _ => rfl)

private theorem supported_poly : ComputableInPolyTime supported T B := by
  let job := encPair R C
  let scan := encPair job R
  have row : ComputableInPolyTime (fun p : (Clause Nat × CNF Nat) × Clause Nat => p.2.any p.1.1.contains)
      scan B :=
    anyWithInput (snd job R) (contains (fst scan L).fst'.fst' (snd scan L))
  have check : ComputableInPolyTime (fun p : Clause Nat × CNF Nat => p.2.all (fun c => c.any p.1.contains))
      job B := allWithInput (snd R C) row
  exact (check.comp (live_neighbors_poly.prod (fst S L).fst'.snd')).of_enc_eq (fun _ => rfl)

private theorem step_poly : ComputableInPolyTime step S R :=
  filterWithInput (snd H R) supported_poly

private theorem initial_poly : ComputableInPolyTime initial Q R :=
  GuardImplicationTable.read_poly.comp ((fst S L).fst'.fst'.prod (snd S L))

theorem close_poly : ComputableInPolyTime close Q R := by
  let count := (length_list L).comp (fst S L).snd'
  let advance := step_poly.comp ((fst Q R).fst'.fst'.prod (snd Q R))
  have calculation := (iterateWith_spec id' count initial_poly advance
    (fun (p : Probe) _ s => (R s).length ≤ (R (initial p)).length)
    (fun _ => le_rfl)
    (fun p _ s _ h => (length_encList_sublist L (step_sublist (p.1.1,s))).trans h)
    initial_poly.polyBounded_length (fun _ _ _ _ h => h)).1
  exact calculation.of_enc_eq (fun _ => rfl)

private theorem starved_poly : ComputableInPolyTime starved (encPair R R) B := by
  let x := encPair R R
  exact bool_not.comp (anyWithInput (snd R R) (contains (fst x L).fst' (snd x L)))

theorem doomed_poly : ComputableInPolyTime doomed Q B := by
  let t := (fst S L).fst'.fst'
  let seed := snd S L
  let live := allowed_pair_poly.comp (t.prod (seed.prod seed))
  let jobInput := encPair H R
  let shared := ((fst S L).fst').prod close_poly
  let job := ((fst jobInput R).snd').prod (snd jobInput R)
  have checks : ComputableInPolyTime (fun p : Scope × Clause Nat =>
      p.1.2.any fun c => starved (p.2,c)) jobInput B :=
    anyWithInput (fst H R).snd' (starved_poly.comp job)
  have machine := live.ite (checks.comp shared) (const true)
  exact machine.of_enc_eq (fun _ => rfl)

theorem denials_poly : ComputableInPolyTime denials S C := by
  have take := filterWithInput (test := fun (s : Setup) (l : Literal Nat) => doomed (s,l))
    (snd H R) doomed_poly
  have unit : ComputableInPolyTime (fun l : Literal Nat => [flip l]) L R := cons' flip_poly (const [])
  exact (ComputableInPolyTime.map unit).comp take

theorem feedback_poly : ComputableInPolyTime feedback E E :=
  cons' (denials_poly.comp (setup_poly.comp (flatten R))) id'

theorem run_bank_poly : ComputableInPolyTime runBank E (encOption B) := by
  let main := Cones.run_bank_poly.comp feedback_poly
  refine (optionElimWithInput (body := fun (_ : Bank) b => some b)
    main Cones.run_bank_poly ((optionSome B).comp (snd E B))).of_enc_eq ?_
  intro b
  unfold runBank
  simp only [Function.comp_def]
  cases Cones.runBank (feedback b) <;> rfl

theorem run_poly : ComputableInPolyTime run I (encOption B) := by
  have lift (solve : Bank → Option Bool) (certificate : ComputableInPolyTime solve E (encOption B)) :
      ComputableInPolyTime (fun q : Input => (Leaves.compile q).bind solve) I (encOption B) := by
    let finish := certificate.comp (snd I E)
    have machine := optionElimWithInput (body := fun (_ : Input) b => solve b)
      Leaves.compile_poly (const (encOut := encOption B) none) finish
    exact machine.of_enc_eq (fun q => by cases Leaves.compile q <;> rfl)
  exact (lift runBank run_bank_poly).of_enc_eq (fun _ => rfl)

private def seed : Literal Nat := (0,true)
private def pairBoard : CNF Nat := [[(0,false),(1,false)],[(0,false),(2,false)]]
private def rowA : Clause Nat := [(1,true),(2,true),(3,true)]
private def rowB : Clause Nat := [(1,true),(3,false),(4,true)]
private def rowC (s : Bool) : Clause Nat := [(2,true),(3,false),(4,s)]
private def chain (s : Bool) : CNF Nat := pairBoard ++ [rowA,rowB,rowC s]

private def pairModel (x y : Bool) (v : Nat) : Bool :=
  if v = 0 then true else if v = 3 then x else if v = 4 then y else false

theorem all_two_row_tests_live :
    CNF.Satisfiable (pairBoard ++ [[seed],rowA,rowB]) ∧
    CNF.Satisfiable (pairBoard ++ [[seed],rowA,rowC false]) ∧
    CNF.Satisfiable (pairBoard ++ [[seed],rowB,rowC false]) :=
  ⟨⟨pairModel true true,by decide +kernel⟩,
   ⟨pairModel true false,by decide +kernel⟩,
   ⟨pairModel false false,by decide +kernel⟩⟩

private def firstSweep (s : Bool) : Clause Nat :=
  let p := setup (chain s)
  step (p.1,initial (p,seed))

theorem first_sweep_live :
    Cones.blocked ((Cones.setup (chain false)).1,seed) = false ∧
    (3,false) ∉ firstSweep false ∧ (4,true) ∈ firstSweep false ∧ (4,false) ∈ firstSweep false ∧
    ((setup (chain false)).1.2).any (fun c => starved (firstSweep false,c)) = false := by
  decide +kernel

theorem joint_controls :
    doomed (setup (chain false),seed) = true ∧
    doomed (setup (chain true),seed) = false := by
  decide +kernel

theorem learns_joint_unit :
    [flip seed] ∈ denials (setup (chain false)) ∧
    [flip seed] ∉ denials (setup (chain true)) := by
  refine ⟨List.mem_map.mpr ⟨seed,List.mem_filter.mpr ⟨?_,joint_controls.1⟩,rfl⟩,?_⟩
  · decide +kernel
  · intro h
    have good : (chain true).eval (pairModel true true) = true := by decide +kernel
    have all := denials_model good
    have sat := (CNF.eval_eq_true_iff ..).mp all _ h
    have no : Clause.eval (pairModel true true) [flip seed] = false := by decide +kernel
    rw [no] at sat
    cases sat

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.Support
