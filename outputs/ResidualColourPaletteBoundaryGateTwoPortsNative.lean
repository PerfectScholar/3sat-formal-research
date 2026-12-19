import ResidualColourPaletteBoundaryGateTwoPorts
import ResidualColourPaletteBoundaryGateLeavesNative

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.TwoPorts

open Cslib.Logic.PL Cslib.Complexity
open Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin.Cofactor.HornBlock
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.BinaryFrameMonomials.SharedProjection (clauseCheck clauseCheck_poly)
open CanonicalResidual.ClosedComponentSqueeze (assignments_poly)
open CanonicalResidual.SameScopeTrim (value value_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open Interface (Names Word)

set_option maxRecDepth 6500
set_option maxHeartbeats 1550000

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev P := encPair (encPair L L) R
private abbrev I := encPair (encList P) C
private abbrev E := encList C
private abbrev S := encPair E C
private abbrev V := encList N
private abbrev W := encList B
private abbrev J := encPair C V
private abbrev Tag := encPair C (encPair R V)
private abbrev O := GuardImplicationTable.encOracle
private abbrev JobInput := CNF Nat × State
private abbrev Job := encPair C S

private theorem narrow_poly : ComputableInPolyTime narrow (encList R) B := by
  unfold narrow
  exact allWithInput (test := fun (_ : CNF Nat) (c : Clause Nat) => decide (c.length ≤ 2)) id'
    (unary_le' ((length_list L).comp (snd (encList R) R)) (const 2))

private theorem flip_poly : ComputableInPolyTime flip L L := by unfold flip; fun_prop

private theorem pin_rows_poly : ComputableInPolyTime CanonicalResidual.CNFPinHall.pinRows R C := by
  have unit : ComputableInPolyTime (fun p : Literal Nat => [p]) L R := by fun_prop
  exact ComputableInPolyTime.map unit

private theorem prepare_report_poly : ComputableInPolyTime prepareReport J Tag := by
  let checks := Orientation.checks_poly.comp (fst C V)
  let names := snd C V
  let query := ((fst J N).fst').prod (snd J N)
  let lookup := TwoSAT.computableInPolyTime_assignment.comp query
  have paint := mapWithInput (f := fun (p : Query) x => (x,TwoSAT.assignment p.1 x)) (snd C V)
    ((snd J N).prod lookup)
  have tags := paint.comp (checks.prod names)
  exact (Orientation.oriented_poly.comp (fst C V)).prod (tags.prod names)

private theorem signed_pins_poly :
    ComputableInPolyTime (fun p : Tagged × Word => signedPins p.1 p.2) (encPair Tag W) R := by
  let D := encPair Tag W
  let data := (snd C (encPair R V)).comp (fst Tag W)
  let tags := (fst R V).comp data
  let names := (snd R V).comp data
  let code := names.prod (snd Tag W)
  let row := snd D L
  let x := (fst N B).comp row
  let sign := (snd N B).comp row
  let bit := value_poly.comp ((code.comp (fst D L)).prod x)
  have out := x.prod (sign.ite (bool_not.comp bit) bit)
  exact mapWithInput
    (f := fun (p : Tagged × Word) l => (l.1,SignedPropagationSubstitution.signedValue (value p.1.2.2 p.2 l.1) l.2))
    tags out

private theorem rejected_poly :
    ComputableInPolyTime (fun p : Tagged × Word => rejected p.1 p.2) (encPair Tag W) B := by
  let f := (fst C (encPair R V)).comp (fst Tag W)
  let body := listAppend' f (pin_rows_poly.comp signed_pins_poly)
  exact bool_not.comp (HornSAT.computableInPolyTime_solve.comp body)

private theorem pins_poly :
    ComputableInPolyTime (fun p : Names × Word => Interface.pins p.1 p.2) (encPair V W) R := by
  let v := snd (encPair V W) N
  exact mapWithInput (f := fun (p : Names × Word) x => (x,value p.1 p.2 x)) (fst V W)
    (v.prod value_poly)

private theorem table_poly : ComputableInPolyTime table Tag C := by
  let ns := (snd R V).comp (snd C (encPair R V))
  have words := (assignments_poly 2).comp ns
  have dead := filterWithInput (test := rejected) words rejected_poly
  let read := pins_poly.comp ((ns.comp (fst Tag W)).prod (snd Tag W))
  have clause := (ComputableInPolyTime.map flip_poly).comp read
  exact mapWithInput (f := fun (p : Tagged) (w : Word) => Interface.deny (Interface.pins p.2.2 w)) dead clause

theorem report_poly : ComputableInPolyTime report J (encOption C) := by
  let fits := unary_le' ((length_list N).comp (snd C V)) (const 2)
  let good := TwoSAT.computableInPolyTime_solve.comp (Orientation.checks_poly.comp (fst C V))
  have known := (optionSome C).comp (table_poly.comp prepare_report_poly)
  refine (fits.ite (good.ite known (const none)) (const none)).of_enc_eq ?_
  intro q
  simp [report,Function.comp_def]

private theorem erase_poly :
    ComputableInPolyTime (fun p : Bank × CNF Nat => p.1.erase p.2) (encPair E C) E := by
  let input := encPair E C
  let idx := encPair C encUnary
  let job := fst input idx
  let hit := snd input idx
  have indices := (zipIdx C).comp (fst E C)
  have found := findWithInput (test := fun (p : Bank × CNF Nat) q => q.1 == p.2)
    indices (beq hit.fst' job.snd')
  have rest := listAppend' (listTakeWithInput job.fst' hit.snd')
    (listDropWithInput job.fst' (unary_add' hit.snd' (const 1)))
  refine (optionElimWithInput (body := fun p q => p.1.take q.2 ++ p.1.drop (q.2+1))
    found (fst E C) rest).of_enc_eq ?_
  intro p
  simp only [Function.comp_def]
  rw [List.erase_eq_eraseIdx,List.idxOf?,List.findIdx?_eq_fst_find?_zipIdx]
  cases p.1.zipIdx.find? (fun q => q.1 == p.2) with
  | none => rfl
  | some loc => simp only [Option.elim_some,Option.map_some,List.eraseIdx_eq_take_drop_succ]

private theorem ports_poly : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => ports p.1 p.2) (encPair C C) V := by
  let names := CNF.computableInPolyTime_distinctVars N
  let both := (names.comp (fst C C)).prod (names.comp (snd C C))
  let q := fst (encPair V V) N
  let x := snd (encPair V V) N
  have result := filterWithInput (test := fun (p : Names × Names) v => p.2.contains v)
    (fst V V) (contains q.snd' x)
  exact result.comp both

private theorem complement_poly : ComputableInPolyTime Horn.complement R B :=
  anyWithInput (test := fun (r : Clause Nat) l => r.contains (flip l)) id'
    (contains (fst R L) (flip_poly.comp (snd R L)))

private theorem compact_rows_poly :
    ComputableInPolyTime
      (fun p : CNF Nat × (Names × GuardImplicationTable.Oracle) => p.1.filter fun c =>
        (c.all fun l => p.2.1.contains l.1) && (!Horn.complement c && clauseCheck p.2.2 c))
      (encPair C (encPair V O)) C := by
  let D := encPair C (encPair V O)
  let input := fst D R
  let row := snd D R
  let vars := ((snd C (encPair V O)).comp input).fst'
  let oracle := ((snd C (encPair V O)).comp input).snd'
  let l := snd (encPair D R) L
  have cover := allWithInput (test := fun (p : (CNF Nat × (Names × GuardImplicationTable.Oracle)) × Clause Nat) l =>
    p.1.2.1.contains l.1) row (contains (vars.comp (fst (encPair D R) L)) l.fst')
  have clean := bool_not.comp (complement_poly.comp row)
  have fact := clauseCheck_poly.comp (oracle.prod row)
  exact filterWithInput (fst C (encPair V O)) (bool_and' cover (bool_and' clean fact))

private theorem compact_poly :
    ComputableInPolyTime (fun p : CNF Nat × State => compact p.1 p.2) Job S := by
  let d := snd C S
  let core := (fst E C).comp d
  let store := (snd E C).comp d
  let live := ports_poly.comp (store.prod ((flatten R).comp core))
  let data := live.prod (GuardImplicationTable.build_poly.comp store)
  have ready := (fst C S).prod data
  have filtered := compact_rows_poly.comp ready
  have program := core.prod filtered
  refine program.of_enc_eq ?_
  intro p
  unfold compact scope active ports
  rfl

private theorem attempt_poly :
    ComputableInPolyTime (fun p : JobInput × CNF Nat => attempt p.1.1 p.1.2 p.2)
      (encPair Job C) (encOption S) := by
  let Q := encPair Job C
  let job := fst Job C
  let s := (snd C S).comp job
  let f := snd Job C
  let store := (snd E C).comp s
  let kept := erase_poly.comp (((fst E C).comp s).prod f)
  let external := listAppend' ((flatten R).comp kept) store
  let query := f.prod (ports_poly.comp (f.prod external))
  let ctx := fst Q C
  let message := snd Q C
  let root := (fst C S).comp (job.comp ctx)
  let next := (kept.comp ctx).prod (listAppend' (store.comp ctx) message)
  have result := compact_poly.comp (root.prod next)
  exact optionMapWithInput
    (f := fun (p : JobInput × CNF Nat) g =>
      compact p.1.1 (p.1.2.1.erase p.2,p.1.2.2 ++ g)) (report_poly.comp query) result

private theorem step_poly :
    ComputableInPolyTime (fun p : JobInput => step p.1 p.2) Job S := by
  have choose := findSome_poly (encA := C) (encC := Job) (encO := S)
    (offer := fun (p : JobInput) f => attempt p.1 p.2 f) ((fst E C).comp (snd C S)) attempt_poly
  exact optionGetDWithInput choose (snd C S)

theorem step_size (c : CNF Nat) (s : State) :
    (S (step c s)).length ≤ (S s).length + (C c).length := by
  unfold step
  cases found : s.1.findSome? (attempt c s) with
  | none => exact Nat.le_add_right _ _
  | some t =>
    obtain ⟨f,_,hit⟩ := List.exists_of_findSome?_eq_some found
    obtain ⟨core,messages⟩ := attempt_shape hit
    have fewer : (E t.1).length ≤ (E s.1).length := by
      rw [core]
      exact length_encList_sublist C List.erase_sublist
    have limit : (C t.2).length ≤ (C c).length := length_encList_sublist R messages
    simp only [Option.getD_some,S,length_encPair]
    omega

private theorem start_poly : ComputableInPolyTime start E S := by
  have yes := filter narrow_poly
  have no := filter (bool_not.comp narrow_poly)
  exact no.prod ((flatten R).comp yes)

private theorem catalog_poly : ComputableInPolyTime catalog E C :=
  GuardPrivate.catalog_poly.comp ((CNF.computableInPolyTime_distinctVars N).comp (flatten R))

theorem peel_poly : ComputableInPolyTime peel E S := by
  let Q := encPair C E
  let saved := fst C E
  let input := snd C E
  have base := compact_poly.comp (saved.prod (start_poly.comp input))
  have body := iterateWith_of_bounded_growth (step := fun c s => step c s)
    saved ((length_list C).comp input) base step_poly saved.polyBounded_length (fun p s => step_size p.1 s)
  let setup := catalog_poly.prod (id' (encIn := E))
  have program := body.comp setup
  refine program.of_enc_eq ?_
  intro b
  unfold peel
  rfl

private theorem formula_poly : ComputableInPolyTime formula S C :=
  listAppend' ((flatten R).comp (fst E C)) (snd E C)

private theorem terminal_poly : ComputableInPolyTime terminal S (encOption B) := by
  let definite := TwoSAT.computableInPolyTime_solve.comp (snd E C)
  have fast := (optionSome B).comp TwoSAT.computableInPolyTime_solve
  have fallback := (narrow_poly.ite fast Orientation.decideHorn_poly).comp formula_poly
  exact definite.ite fallback (const (some false))

theorem solve_bank_poly : ComputableInPolyTime solveBank E (encOption B) :=
  terminal_poly.comp peel_poly

theorem run_poly : ComputableInPolyTime run I (encOption B) := by
  have finish := solve_bank_poly.comp (snd I E)
  refine (optionElimWithInput (body := fun (_ : Input) b => solveBank b)
    Leaves.compile_poly (const none) finish).of_enc_eq ?_
  intro q
  unfold run
  cases Leaves.compile q <;> rfl

private def outputGate (x y z : Nat) : CNF Nat :=
  [[(x,false),(z,true)],[(y,false),(z,true)],[(x,true),(y,true),(z,false)]]

private def twoWires : Bank :=
  [outputGate 0 2 1,outputGate 4 6 5,[[(1,false),(5,false)]],[[(0,true),(4,true)]]]

theorem paired_controls :
    Leaves.solveBank twoWires = none ∧ solveBank twoWires = some true ∧
      solveBank (twoWires ++ [[[(0,true)]],[[(4,true)]]]) = some false := by
  decide +kernel

private def threeWires : Bank := twoWires ++ [[[(2,true),(6,true)]]]

theorem core_control : (peel threeWires).1.length = 2 ∧ solveBank threeWires = none := by
  decide +kernel

private def packetCore : Input :=
  ([(((0,true),(1,true)),[]),(((2,true),(3,true)),[])],
    [[(1,false),(5,false)],[(0,true),(4,true)],[(2,true),(10,true)],[(6,true),(12,true)]])

theorem actual_control : run packetCore = some true := by
  decide +kernel

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.TwoPorts
