import ResidualWideRelativeSharedPivot
import ResidualProbeSharedSeedPairCoverEliminateBlockOrderNative

namespace CanonicalResidual.WideRelativeCompletion.SharedPivot

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineAbsorption (State)
open Entry (assemble assemble_poly)
open Entry.Exterior (Batch collect collect_poly)
open Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev W := encList B
private abbrev Ws := encList W
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev Rs := encList R
private abbrev Rep := encPair Ns (encPair Rs Rs)
private abbrev Reps := encList Rep
private abbrev C := encCNF
private abbrev T := encPair C Reps
private abbrev G := XORSAT.encoding
private abbrev M := encPair G C
private abbrev PairEncoding := encPair M M
private abbrev O := encOption M
private abbrev OP := encOption PairEncoding
private abbrev Answer := encOption B

set_option maxHeartbeats 1700000

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem read_phase_poly : ComputableInPolyTime (fun q : Literal Nat × Entry.Exterior.Report => readPhase q.1 q.2)
    (encPair L Rep) Rep := by
  let Q := encPair L Rep
  let literal := fst L Rep
  let row := snd Q R
  let report := snd L Rep
  let seen := report.snd'.fst'
  let key := (fst Q R).fst'
  have feasible := filterWithInput (test := fun (q : Literal Nat × Entry.Exterior.Report) p => p.contains q.1)
    seen (contains row key)
  let QA := encPair Q Rs
  have accept := filterWithInput (test := fun (q : (Literal Nat × Entry.Exterior.Report) × List (Clause Nat)) p =>
    q.1.2.2.2.contains p) (snd Q Rs) (contains (fst QA R).fst'.snd'.snd'.snd' (snd QA R))
  let found := accept.comp (id'.prod feasible)
  let cleanName := bool_not.comp (decide_eq' (snd Q N) (fst Q N).fst'.fst')
  let names := filterWithInput (test := fun (q : Literal Nat × Entry.Exterior.Report) v =>
    !(Decidable.decide (v = q.1.1)))
    report.fst' cleanName
  have clean : ComputableInPolyTime (fun q : Literal Nat × Clause Nat => Condition.keep [q.1.1] q.2)
      (encPair L R) R := by
    let QK := encPair L R
    let head := (fst QK L).fst'.fst'
    let name := (snd QK L).fst'
    have keep := filterWithInput (test := fun (q : Literal Nat × Clause Nat) (p : Literal Nat) =>
      !(Decidable.decide (p.1 = q.1.1))) (snd L R) (bool_not.comp (decide_eq' name head))
    exact keep.of_enc_eq (fun q => by simp [Condition.keep])
  have cleanAll : ComputableInPolyTime (fun q : Literal Nat × List (Clause Nat) =>
      q.2.map (Condition.keep [q.1.1])) (encPair L Rs) Rs := by
    exact mapWithInput (f := fun (q : Literal Nat × List (Clause Nat)) => Condition.keep [q.1.1]) (snd L Rs)
      (clean.comp ((fst (encPair L Rs) R).fst'.prod (snd (encPair L Rs) R)))
  exact (names.prod ((cleanAll.comp (literal.prod feasible)).prod (cleanAll.comp (literal.prod found)))).of_enc_eq
    (fun q => by simp [readPhase])

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem phase_poly (b : Bool) : ComputableInPolyTime (fun q : Batch × Nat => phase q.1 q.2 b)
    (encPair T N) T := by
  let Q := encPair T N
  let bit : ComputableInPolyTime (fun q : Batch × Nat => (q.2,b)) Q L :=
    (snd T N).prod (const (encOut := B) b)
  let one : ComputableInPolyTime (fun q : Batch × Nat => [(q.2,b)]) (encPair T N) R :=
    cons' bit (const (encOut := R) [])
  let input := fst T N
  let reports := input.snd'
  let check := contains (snd Q Rep).fst' (fst Q Rep).snd'
  let local_ := allWithInput (test := fun (q : Batch × Nat) (r : Entry.Exterior.Report) => r.1.contains q.2)
    reports check
  let names := (SemanticSupport.FloodClosure.restrictList_poly).comp (input.fst'.prod one)
  let summary := mapWithInput (f := fun (q : Batch × Nat) r => readPhase (q.2,b) r)
    reports (read_phase_poly.comp ((bit.comp (fst Q Rep)).prod (snd Q Rep)))
  let fallback := Condition.restrict_poly.comp (input.prod one)
  exact local_.ite (names.prod summary) fallback

theorem names_poly : ComputableInPolyTime names T Ns := by
  have inside : ComputableInPolyTime (fun q : Batch => q.2.flatMap Prod.fst) T Ns :=
    flatMapWithInput (f := fun (_ : Batch) (r : Entry.Exterior.Report) => r.1)
      (snd C Reps) (snd T Rep).fst'
  exact (AutarkyProfile.dedup_poly N).comp
    (listAppend' ((CNF.computableInPolyTime_vars N).comp (fst C Reps)) inside)

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem forPivot_poly : ComputableInPolyTime (fun q : Batch × Nat => forPivot q.1 q.2)
    (encPair T N) OP := by
  let F := encPair T N
  let X := encPair F M
  have left : ComputableInPolyTime (fun q : Batch × Nat => assemble (phase q.1 q.2 false)) F O :=
    assemble_poly.comp (phase_poly false)
  have right : ComputableInPolyTime (fun q : Batch × Nat => assemble (phase q.1 q.2 true)) F O :=
    assemble_poly.comp (phase_poly true)
  have join : ComputableInPolyTime (fun q : ((Batch × Nat) × State) × State => some (q.1.2,q.2))
      (encPair X M) OP :=
    (optionSome PairEncoding).comp ((fst X M).snd'.prod (snd X M))
  have upper : ComputableInPolyTime (fun x : (Batch × Nat) × State =>
      (assemble (phase x.1.1 x.1.2 true)).map (fun s => (x.2,s))) X OP :=
    (optionElimWithInput (body := fun (x : (Batch × Nat) × State) (s : State) => some (x.2,s))
      (right.comp (fst F M)) (const (encOut := OP) none) join).of_enc_eq
      (fun x => by simp only [Function.comp_apply]; cases assemble (phase x.1.1 x.1.2 true) <;> rfl)
  exact (optionElimWithInput (body := fun (q : Batch × Nat) (s : State) =>
      (assemble (phase q.1 q.2 true)).map (fun t => (s,t)))
    left (const (encOut := OP) none) upper).of_enc_eq
    (fun q => by unfold forPivot; cases assemble (phase q.1 q.2 false) <;> rfl)

theorem pick_poly : ComputableInPolyTime pick T OP :=
  findSome_poly names_poly forPivot_poly

private theorem combine_poly :
    ComputableInPolyTime (fun q : Option Bool × Option Bool => BinaryLookahead.combine q.1 q.2)
      (encPair Answer Answer) Answer := by
  let a := fst Answer Answer
  let b := snd Answer Answer
  let yes := bool_or.comp ((beq a (const (some true))).prod (beq b (const (some true))))
  let both := bool_and' (optionIsSome a) (optionIsSome b)
  exact yes.ite (const (some true)) (both.ite (const (some false)) (const none))

theorem solve_tiny_poly : ComputableInPolyTime solveTiny M Answer := by
  have named : ComputableInPolyTime summaryNames M Ns :=
    (AutarkyProfile.dedup_poly N).comp (listAppend'
      ((CNF.computableInPolyTime_vars N).comp (snd G C))
      (PhaseJoin.AffineRows.labels_poly.comp (fst G C)))
  let prepared := (id' (encIn := M)).prod named
  let Q := encPair M Ns
  let ns := snd M Ns
  let probe := check_poly.comp ((fst Q W).fst'.prod ((fst Q W).snd'.prod (snd Q W)))
  let test := anyWithInput (test := fun (p : State × List Nat) w => check p.1 p.2 w)
    ((ClosedComponentSqueeze.assignments_poly 6).comp ns) probe
  let fits := unary_le' ((length_list N).comp ns) (const (encOut := encUnary) 6)
  exact ((fits.ite ((optionSome B).comp test) (const (encOut := Answer) none)).comp prepared).of_enc_eq
    (fun _ => by simp only [solveTiny,Function.comp_apply,decide_eq_true_eq])

theorem solve_branch_poly (rankCap : Nat) : ComputableInPolyTime (solveBranch rankCap) M Answer :=
  BinaryTorsoPath.Mixed.orElse_poly solve_tiny_poly
    (BinaryTorsoPath.Mixed.orElse_poly
      (Narrow.narrow_answer_poly.of_enc_eq (fun s => congrArg Answer (solve_narrow_eq s)))
      (Entry.MixedSolver.attempt_poly rankCap))

theorem fromPair_poly (rankCap : Nat) : ComputableInPolyTime (fromPair rankCap) PairEncoding Answer :=
  combine_poly.comp
    (((solve_branch_poly rankCap).comp (fst M M)).prod
      ((solve_branch_poly rankCap).comp (snd M M)))

theorem decide_poly (rankCap : Nat) : ComputableInPolyTime (decide rankCap) T Answer := by
  have direct : ComputableInPolyTime (fun b : Batch =>
      (assemble b).bind (solveBranch rankCap)) T Answer :=
    (optionElimWithInput (body := fun (_ : Batch) s => solveBranch rankCap s)
      assemble_poly (const (encOut := Answer) none)
      ((solve_branch_poly rankCap).comp (snd T M))).of_enc_eq
      (fun b => by cases assemble b <;> rfl)
  have split : ComputableInPolyTime (fun b : Batch => (pick b).bind (fromPair rankCap)) T Answer :=
    (optionElimWithInput (body := fun (_ : Batch) p => fromPair rankCap p)
      pick_poly (const (encOut := Answer) none) ((fromPair_poly rankCap).comp (snd T PairEncoding))).of_enc_eq
      (fun b => by cases pick b <;> rfl)
  exact BinaryTorsoPath.Mixed.orElse_poly direct split

theorem attempt_poly (rankCap phaseCap : Nat) :
    ComputableInPolyTime (attempt rankCap phaseCap) M Answer :=
  (optionElimWithInput (body := fun (_ : State) b => decide rankCap b)
    (collect_poly rankCap phaseCap) (const (encOut := Answer) none)
    ((decide_poly rankCap).comp (snd M T))).of_enc_eq
    (fun s => by unfold attempt; cases collect rankCap phaseCap s <;> rfl)

end CanonicalResidual.WideRelativeCompletion.SharedPivot
