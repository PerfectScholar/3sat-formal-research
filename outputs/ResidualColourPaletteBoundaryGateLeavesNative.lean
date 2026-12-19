import ResidualColourPaletteBoundaryGateLeaves
import ResidualColourPaletteBoundaryGateHornNative

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.Leaves

open Cslib.Logic.PL Cslib.Complexity
open Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin.Cofactor.HornBlock
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open Interface (Names Region)

set_option maxRecDepth 6500
set_option maxHeartbeats 1550000

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev P := encPair (encPair L L) R
private abbrev I := encPair (encList P) C
private abbrev V := encList N
private abbrev W := encPair B B
private abbrev E := encList C
private abbrev S := encPair E R
private abbrev O := encOption S
private abbrev Ticket := encOption R
private abbrev Response := encOption Ticket

private theorem pin_rows_poly :
    ComputableInPolyTime CanonicalResidual.CNFPinHall.pinRows R C := by
  have unit : ComputableInPolyTime (fun p : Literal Nat => [p]) L R := by fun_prop
  exact ComputableInPolyTime.map unit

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

private theorem shared_poly :
    ComputableInPolyTime (fun p : CNF Nat × Bank => shared p.1 p.2) (encPair C E) V := by
  let names := CNF.computableInPolyTime_distinctVars N
  let other := names.comp ((flatten R).comp (snd C E))
  let packed := (names.comp (fst C E)).prod other
  let q := fst (encPair V V) N
  let item := snd (encPair V V) N
  have scan := filterWithInput (test := fun (p : Names × Names) x => p.2.contains x)
    (fst V V) (contains q.snd' item)
  exact scan.comp packed

private theorem local_formula_poly :
    ComputableInPolyTime (fun p : CNF Nat × Clause Nat => localFormula p.1 p.2) (encPair C R) C := by
  let q := fst (encPair C R) L
  let l := snd (encPair C R) L
  let names := (CNF.computableInPolyTime_distinctVars N).comp q.fst'
  have scan := filterWithInput (test := fun (p : CNF Nat × Clause Nat) l => p.1.distinctVars.contains l.1)
    (snd C R) (contains names l.fst')
  exact listAppend' (fst C R) (pin_rows_poly.comp scan)

private theorem ordinal_poly : ComputableInPolyTime ordinal (encPair C V) N :=
  (headD 0).comp (snd C V)

private theorem word_poly : ComputableInPolyTime word (encPair C (encPair N B)) B := by
  let source := fst C (encPair N B)
  let side := snd C (encPair N B)
  let unit := cons' side (const [])
  exact HornSAT.computableInPolyTime_solve.comp (listAppend' source (cons' unit (const [])))

private theorem values_poly : ComputableInPolyTime values (encPair C V) W := by
  let base := Orientation.oriented_poly.comp (fst C V)
  let c := Orientation.checks_poly.comp (fst C V)
  let flag := TwoSAT.computableInPolyTime_assignment.comp (c.prod ordinal_poly)
  let stage := base.prod (ordinal_poly.prod flag)
  let lo := word_poly
  let hi := word_poly.comp ((fst C (encPair N B)).prod
    ((snd C (encPair N B)).fst'.prod (bool_not.comp (snd C (encPair N B)).snd')))
  have nilCase := ((id' (encIn := B)).prod id').comp (HornSAT.computableInPolyTime_solve.comp base)
  exact ((listIsEmpty' N).comp (snd C V)).ite nilCase ((lo.prod hi).comp stage)

private theorem deliver_poly : ComputableInPolyTime deliver (encPair N W) Ticket := by
  let p := fst N W
  let lo := (snd N W).fst'
  let hi := (snd N W).snd'
  let empty := const (encIn := encPair N W) (encOut := Ticket) (some [])
  let fixed (b : Bool) := (optionSome R).comp (cons' (p.prod (const (encOut := B) b)) (const []))
  refine (lo.ite (hi.ite empty (fixed false)) (hi.ite (fixed true) (const none))).of_enc_eq ?_
  rintro ⟨x,⟨a,b⟩⟩
  cases a <;> cases b <;> rfl

private theorem report_poly : ComputableInPolyTime report (encPair C V) Response := by
  let width := unary_le' ((length_list N).comp (snd C V)) (const 1)
  let accepted := TwoSAT.computableInPolyTime_solve.comp (Orientation.checks_poly.comp (fst C V))
  have outcome := (optionSome Ticket).comp (deliver_poly.comp (ordinal_poly.prod values_poly))
  refine (width.ite (accepted.ite outcome (const none)) (const none)).of_enc_eq ?_
  intro q
  simp [report,Function.comp_def]

private theorem attempt_poly :
    ComputableInPolyTime (fun p : State × CNF Nat => attempt p.1 p.2) (encPair S C) (encOption O) := by
  let arg := encPair S C
  let before := fst S C
  let f := snd S C
  let rest := erase_poly.comp (before.fst'.prod f)
  let problem := local_formula_poly.comp (f.prod before.snd')
  let vars := shared_poly.comp (f.prod rest)
  let choice := report_poly.comp (problem.prod vars)
  let J := encPair arg Ticket
  let base := fst arg Ticket
  let reply := snd arg Ticket
  let ctx := fst J R
  let unit := snd J R
  let prior := before.snd'.comp (base.comp ctx)
  let left := rest.comp (base.comp ctx)
  have recorded := left.prod (listAppend' unit prior)
  have commit := optionMapWithInput
    (f := fun (p : (State × CNF Nat) × Profile) u => (p.1.1.1.erase p.1.2,u ++ p.1.1.2)) reply recorded
  exact optionMapWithInput
    (f := fun (p : State × CNF Nat) ticket =>
      ticket.map (fun u => (p.1.1.erase p.2,u ++ p.1.2))) choice commit

private theorem next_poly :
    ComputableInPolyTime (fun s : State => (s.1.findSome? (attempt s)).getD (some s)) S O := by
  have choose := findSome_poly (encA := C) (encC := S) (encO := O)
    (offer := attempt) (fst E R) attempt_poly
  exact optionGetDWithInput choose (optionSome S)

private theorem step_poly : ComputableInPolyTime step O O := by
  refine (optionElimWithInput (body := fun (_ : Out) s => (s.1.findSome? (attempt s)).getD (some s))
    id' (const none) (next_poly.comp (snd O S))).of_enc_eq ?_
  intro z
  cases z <;> rfl

private theorem message_size {f : CNF Nat} {message : Clause Nat}
    (bound : message = [] ∨ ∃ x ∈ f.vars, ∃ b,message = [(x,b)]) :
    (R message).length ≤ 2*(C f).length+1 := by
  rcases bound with rfl | ⟨x,hx,b,rfl⟩
  · simp
  · obtain ⟨c,hc,d,hl⟩ := CNF.mem_vars.mp hx
    have inside : (L (x,d)).length ≤ (R c).length := length_le_encList_of_mem L hl
    have row : (R c).length ≤ (C f).length := length_le_encList_of_mem R hc
    have sign : (L (x,b)).length = (L (x,d)).length := by
      simp only [L,length_encPair,encBool_apply,List.length_cons,List.length_nil]
    have item : (L (x,b)).length ≤ (C f).length := by
      rw [sign]
      exact inside.trans row
    simpa only [R,length_encList,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,Nat.add_zero]
      using Nat.add_le_add_right (Nat.mul_le_mul_left 2 item) 1

theorem step_size (o : Out) : (O (step o)).length ≤ (O o).length := by
  rcases o with _ | s
  · rfl
  cases h : s.1.findSome? (attempt s) with
  | none => simp [step,h]
  | some out =>
    have stepEq : step (some s) = out := by simp [step,h]
    rw [stepEq]
    cases out with
    | none => simp [O]
    | some t =>
      obtain ⟨f,hf,found⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨rem,message,units,shape⟩ := attempt_shape found
      have balance : (E s.1).length = (2*(C f).length+1) + (E (s.1.erase f)).length := by
        simp only [E,length_encList]
        exact ((List.perm_cons_erase hf).map (fun g => 2*(C g).length+1)).sum_eq
      have added : (R (message++s.2)).length = (R message).length+(R s.2).length := by
        simp only [R,length_encList,List.map_append,List.sum_append]
      have bound := message_size shape
      simp only [O,encOption_some,List.length_cons,S,length_encPair,rem,units,balance,added]
      omega

theorem peel_poly : ComputableInPolyTime peel E O := by
  have start := (optionSome S).comp ((id' (encIn := E)).prod (const (encOut := R) []))
  have update : ComputableInPolyTime (fun p : Bank × Out => step p.2) (encPair E O) O :=
    step_poly.comp (snd E O)
  exact iterateWith_of_bounded_growth (step := fun (_ : Bank) o => step o)
    id' (length_list C) start update (PolyBounded.const 0) (fun _ o => by simpa using step_size o)

private theorem formula_poly : ComputableInPolyTime formula S C :=
  listAppend' ((flatten R).comp (fst E R)) (pin_rows_poly.comp (snd E R))

private theorem terminal_poly : ComputableInPolyTime terminal C (encOption B) := by
  have small : ComputableInPolyTime narrow (encList R) B := by
    unfold narrow
    exact allWithInput (test := fun (_ : CNF Nat) (c : Clause Nat) => decide (c.length ≤ 2)) id'
      (unary_le' ((length_list L).comp (snd (encList R) R)) (const 2))
  exact small.ite ((optionSome B).comp TwoSAT.computableInPolyTime_solve) Orientation.decideHorn_poly

theorem solve_bank_poly : ComputableInPolyTime solveBank E (encOption B) := by
  have finish := terminal_poly.comp (formula_poly.comp (snd E S))
  exact optionElimWithInput (body := fun (_ : Bank) s => terminal (formula s)) peel_poly (const (some false)) finish

private abbrev Is := encList V
private abbrev Prep := encPair I (encPair C Is)
private abbrev RegionEnc := encPair I V
private abbrev Replies := encList (encOption C)

private theorem collect_poly : ComputableInPolyTime collect Prep (encOption E) := by
  let shell := (fst C Is).comp (snd I (encPair C Is))
  let cached := shell.prod ((ComputableInPolyTime.map Horn.summarize_poly).comp Interface.regions_poly)
  let Q := encPair C Replies
  let saved := snd C Replies
  have all := allWithInput (test := fun (_ : CNF Nat × List (Option (CNF Nat))) c => c.isSome)
    saved (optionIsSome (snd Q (encOption C)))
  have singleton : ComputableInPolyTime (fun c : Clause Nat => [c]) R C := by fun_prop
  have bridge := (ComputableInPolyTime.map singleton).comp (fst C Replies)
  have unwrap := optionGetDWithInput (id' (encIn := encOption C)) (const (encOut := C) [])
  have factors := (ComputableInPolyTime.map unwrap).comp saved
  have emit := (optionSome E).comp (listAppend' bridge factors)
  exact (all.ite emit (const none)).comp cached

theorem compile_poly : ComputableInPolyTime compile I (encOption E) :=
  collect_poly.comp Interface.prepare_poly

theorem run_poly : ComputableInPolyTime run I (encOption B) := by
  have decide := solve_bank_poly.comp (snd I E)
  refine (optionElimWithInput (body := fun (_ : Input) b => solveBank b)
    compile_poly (const none) decide).of_enc_eq ?_
  intro q
  unfold run
  cases compile q <;> rfl

private def packetPair : List HeadBudget.Packet :=
  [(((0,true),(1,true)),[]),(((2,true),(3,true)),[])]

private def oppositeCoupling : Input :=
  (packetPair,[[(0,true),(8,true)],[(2,true),(10,true)],[(4,true),(12,true)],[(6,true),(14,true)],
    [(Native.left 0,false),(Native.left 1,false)]])

theorem recovered_control : run oppositeCoupling = some true := by
  decide +kernel

private def outputGate (x y z : Nat) : CNF Nat :=
  [[(x,false),(z,true)],[(y,false),(z,true)],[(x,true),(y,true),(z,false)]]

private def oneWire (b : Bool) : Bank :=
  [outputGate 0 2 1,outputGate 4 6 5,[[(1,false),(5,false)]],[[(0,b)]],[[(4,true)]]]

theorem propagated_control :
    solveBank (oneWire false) = some true ∧ solveBank (oneWire true) = some false := by
  decide +kernel

private def twoWires : Bank :=
  [outputGate 0 2 1,outputGate 4 6 5,[[(1,false),(5,false)]],[[(0,true),(4,true)]]]

theorem core_control : solveBank twoWires = none ∧ (peel twoWires).any (fun t => t.1.length == 4) = true := by
  decide +kernel

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.Leaves
