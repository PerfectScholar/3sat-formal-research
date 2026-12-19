import ResidualBorrowedCoverMatchingRegionsSolver
import ResidualBorrowedCoverSupportedMatchingNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.SemanticSupport CanonicalResidual.OrientedLinkBatch
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso (regions_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open CanonicalResidual.ChainMatching (clash)

set_option maxRecDepth 19500
set_option maxHeartbeats 400000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev Y := encUnary
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev Ns := encList N
private abbrev E := encPair R R
private abbrev J := encPair N E
private abbrev Js := encList J
private abbrev M := encPair J Y
private abbrev Ms := encList M
private abbrev P := encPair M B
private abbrev ModeEnc := encList P
private abbrev Ph := encPair B B
private abbrev Rep := encPair R (encOption Js)
private abbrev Reps := encList Rep
private abbrev Tab := encPair Ns (encPair Ms Reps)
private abbrev Tabs := encList Tab
private abbrev Z := encPair Ns Js
private abbrev A := encPair Z Ms
private abbrev I := encPair F Ms
private abbrev W := encPair F Js
private abbrev Out := encOption (encOption Ns)

private theorem row_key_poly : ComputableInPolyTime rowKey N R :=
  cons' (id'.prod (const (encOut := B) true)) (const [])

private theorem row_no_poly : ComputableInPolyTime rowNo J N :=
  (headD (encA := L) (encL := R) (0,true)).fst'.comp (snd N E).fst'

private theorem link_poly : ComputableInPolyTime (fun p : Job × Job => regionLink p.1 p.2) (encPair J J) R := by
  let lit := row_no_poly.prod (const (encOut := B) true)
  exact cons' (lit.comp (fst J J)) (cons' (lit.comp (snd J J)) (const []))

private theorem links_poly :
    ComputableInPolyTime (fun p : List Job × Job =>
      (p.1.filter (fun b => rightKey p.2 == rightKey b)).map (regionLink p.2)) (encPair Js J) F := by
  let k := encPair Js J
  let args := fst k J
  let a := args.snd'
  let b := snd k J
  have edges := filterWithInput (test := fun (p : List Job × Job) b => rightKey p.2 == rightKey b)
    (fst Js J) (beq a.snd'.snd' b.snd'.snd')
  exact mapWithInput (f := fun (p : List Job × Job) b => regionLink p.2 b) edges (link_poly.comp (a.prod b))

private theorem scaffold_poly :
    ComputableInPolyTime (fun p : Names × List Job => scaffold p.1 p.2) Z F := by
  let links := (flatMapWithInput (f := fun (p : List Job) a =>
    (p.filter (fun b => rightKey a == rightKey b)).map (regionLink a)) id' links_poly).comp (snd Ns Js)
  exact listAppend' ((map row_key_poly).comp (fst Ns Js)) links

theorem parts_poly :
    ComputableInPolyTime (fun p : Names × List Job => parts p.1 p.2) Z (encList Ns) :=
  regions_poly.comp scaffold_poly

private theorem on_part_poly :
    ComputableInPolyTime (fun p : Names × Job => onPart p.1 p.2) (encPair Ns J) B :=
  contains (fst Ns J) (row_no_poly.comp (snd Ns J))

theorem local_jobs_poly :
    ComputableInPolyTime (fun p : Names × List Job => localJobs p.1 p.2) (encPair Ns Js) Js :=
  filterWithInput (test := fun (p : Names × List Job) j => onPart p.1 j)
    (snd Ns Js) (on_part_poly.comp ((fst (encPair Ns Js) J).fst'.prod (snd (encPair Ns Js) J)))

theorem local_marks_poly :
    ComputableInPolyTime (fun p : Names × Marks => localMarks p.1 p.2) (encPair Ns Ms) Ms :=
  filterWithInput (test := fun (p : Names × Marks) (m : Mark) => onPart p.1 m.1)
    (snd Ns Ms) (on_part_poly.comp ((fst (encPair Ns Ms) M).fst'.prod (snd (encPair Ns Ms) M).fst'))

theorem local_left_poly :
    ComputableInPolyTime (fun p : Names × Names => localLeft p.1 p.2) (encPair Ns Ns) F := by
  let k := encPair Ns Ns
  let remain := filterWithInput (test := fun (p : Names × Names) i => p.2.contains i)
    (fst Ns Ns) (contains (fst k N).snd' (snd k N))
  exact (map row_key_poly).comp remain

private theorem clash_poly :
    ComputableInPolyTime (fun p : Rows × (Nat × Nat) => clash p.1 p.2.1 p.2.2) (encPair F (encPair N N)) B := by
  let table := fst F (encPair N N)
  let fields := snd F (encPair N N)
  let a := fields.fst'.prod (const (encOut := B) false)
  let b := fields.snd'.prod (const (encOut := B) false)
  exact bool_or' (contains table (cons' a (cons' b (const [])))) (contains table (cons' b (cons' a (const []))))

theorem disagrees_poly :
    ComputableInPolyTime (fun p : (Rows × Job) × Job => disagrees p.1.1 p.1.2 p.2)
      (encPair (encPair F J) J) B := by
  let left := fst (encPair F J) J
  let a := left.snd'
  let b := snd (encPair F J) J
  let diffL := bool_not.comp (beq a.snd'.fst' b.snd'.fst')
  let diffR := bool_not.comp (beq a.snd'.snd' b.snd'.snd')
  exact bool_and' (bool_and' diffL diffR) (clash_poly.comp (left.fst'.prod (a.fst'.prod b.fst')))

private theorem watch_poly :
    ComputableInPolyTime (fun p : (Rows × List Job) × Job =>
      p.1.2.any (fun b => disagrees p.1.1 p.2 b || disagrees p.1.1 b p.2)) (encPair W J) B := by
  let k := encPair W J
  let root := fst k J
  let a := root.snd'
  let b := snd k J
  let t := root.fst'.fst'
  let forward := disagrees_poly.comp ((t.prod a).prod b)
  let reverse := disagrees_poly.comp ((t.prod b).prod a)
  exact anyWithInput (test := fun (p : (Rows × List Job) × Job) b =>
    disagrees p.1.1 p.2 b || disagrees p.1.1 b p.2) (fst W J).snd' (bool_or' forward reverse)

theorem observed_poly :
    ComputableInPolyTime (fun p : Rows × List Job => observed p.1 p.2) W Ms :=
  (zipIdx J).comp ((AutarkyProfile.dedup_poly J).comp
    (filterWithInput (snd F Js) watch_poly))

attribute [local irreducible] disagrees in
private theorem global_block_poly :
    ComputableInPolyTime (fun p : (Rows × Marks) × Mark =>
      (p.1.2.filter (fun b => disagrees p.1.1 p.2.1 b.1)).map (pairDenial p.2)) (encPair I M) F := by
  let k := encPair I M
  let frame := fst k M
  let a := frame.snd'
  let b := snd k M
  let test := disagrees_poly.comp ((frame.fst'.fst'.prod a.fst').prod b.fst')
  have kept := filterWithInput (test := fun (p : (Rows × Marks) × Mark) (b : Mark) => disagrees p.1.1 p.2.1 b.1)
    (fst I M).snd' test
  let lit := (unary_to_binary.comp (snd J Y)).prod (const (encOut := B) false)
  have emit : ComputableInPolyTime (fun p : ((Rows × Marks) × Mark) × Mark => pairDenial p.1.2 p.2)
      (encPair k M) R := cons' (lit.comp a) (cons' (lit.comp b) (const []))
  exact mapWithInput (f := fun (p : (Rows × Marks) × Mark) b => pairDenial p.2 b) kept emit

theorem global_clauses_poly :
    ComputableInPolyTime (fun p : Rows × Marks => globalClauses p.1 p.2) I F :=
  flatMapWithInput (snd F Ms) global_block_poly

private theorem restrict_job_poly :
    ComputableInPolyTime (fun p : (Mark × Bool) × Job => restrictJob p.1 p.2) (encPair P J) B := by
  let h := fst P J
  let a := h.fst'.fst'
  let b := snd P J
  let same := beq a b
  let apart := bool_not.comp (beq a.snd'.fst' b.snd'.fst')
  exact h.snd'.ite (bool_or' apart same) (bool_not.comp same)

theorem restrict_jobs_poly :
    ComputableInPolyTime (fun p : List Job × Mode => restrictJobs p.1 p.2) (encPair Js ModeEnc) Js := by
  let k := encPair Js ModeEnc
  let h := encPair k J
  let data := fst h P
  have every := allWithInput (test := fun (p : (List Job × Mode) × Job) pin => restrictJob pin p.2)
    (fst k J).snd' (restrict_job_poly.comp ((snd h P).prod data.snd'))
  exact filterWithInput (test := fun (p : List Job × Mode) j => p.2.all (fun pin => restrictJob pin j))
    (fst Js ModeEnc) every

theorem denies_poly : ComputableInPolyTime denies ModeEnc R :=
  map ((unary_to_binary.comp (fst M B).snd').prod (bool_not.comp (snd M B)))

private theorem phase_mask_poly :
    ComputableInPolyTime (fun p : Marks × (Bool × Bool) => phaseMask p.1 p.2) (encPair Ms Ph) ModeEnc := by
  let H := encPair Ms Ph
  let item := encPair M Y
  let data := (fst H item).snd'
  let mark := snd H item
  let sign := (beq mark.snd' (const 0)).ite data.fst' data.snd'
  exact mapWithInput (f := fun (p : Marks × (Bool × Bool)) v => (v.1,if v.2 == 0 then p.2.1 else p.2.2))
    ((zipIdx M).comp (fst Ms Ph)) (mark.fst'.prod sign)

private abbrev ReplyIn := (Nat × List Job) × Marks
private abbrev EncReply := encPair (encPair Y Js) Ms

attribute [local irreducible] maximum restrictJobs phaseMask in
private theorem reply_poly :
    ComputableInPolyTime (fun p : ReplyIn × (Bool × Bool) => reply p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair EncReply Ph) Rep := by
  let h := fst EncReply Ph
  let mode := phase_mask_poly.comp (h.snd'.prod (snd EncReply Ph))
  let picked := maximum_poly.comp (restrict_jobs_poly.comp (h.fst'.snd'.prod mode))
  let payload := encPair Y ModeEnc
  let cache := (h.fst'.fst'.prod mode).prod picked
  let saved := snd payload Js
  let shared := fst payload Js
  let keep := (beq ((length_list J).comp saved) shared.fst').ite ((optionSome Js).comp saved) (const none)
  exact ((denies_poly.comp shared.snd').prod keep).comp cache

attribute [local irreducible] localMarks localLeft localJobs reply in
private theorem one_board_poly :
    ComputableInPolyTime (fun p : (Names × List Job × Marks) × Names => oneBoard p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair Ns (encPair Js Ms)) Ns) Tab := by
  let input := encPair Ns (encPair Js Ms)
  let data := fst input Ns
  let ns := snd input Ns
  let ms := local_marks_poly.comp (ns.prod data.snd'.snd')
  let quota := (length_list R).comp (local_left_poly.comp (data.fst'.prod ns))
  let js := local_jobs_poly.comp (ns.prod data.snd'.fst')
  let launch := (quota.prod js).prod ms
  let prepared := encPair (encPair Y Js) Ms
  have trial := mapWithInput (f := fun (p : ReplyIn) b => reply p.1.1 p.1.2 p.2 b)
    (const (encIn := prepared) (encOut := encList Ph) phases) reply_poly
  exact ns.prod (ms.prod (trial.comp launch))

private theorem boards_poly :
    ComputableInPolyTime (fun p : Names × List Job × Marks => boards p.1 p.2.1 p.2.2)
      (encPair Ns (encPair Js Ms)) Tabs := by
  let many := parts_poly.comp ((fst Ns (encPair Js Ms)).prod (snd Ns (encPair Js Ms)).fst')
  exact mapWithInput (f := fun (p : Names × List Job × Marks) ns => oneBoard p.1 p.2.1 p.2.2 ns) many one_board_poly

private theorem reject_rows_poly : ComputableInPolyTime rejectRows Tab F := by
  let h := (snd Ns (encPair Ms Reps)).snd'
  have fails : ComputableInPolyTime (fun p : Board × Reply => p.2.2.isNone)
      (encPair Tab Rep) B := by
    apply (bool_not.comp ((optionIsSome (snd R (encOption Js))).comp (snd Tab Rep))).of_enc_eq
    intro p
    change B p.2.2.isNone = B (!p.2.2.isSome)
    cases p.2.2 <;> rfl
  exact (map (fst R (encOption Js))).comp (filterWithInput h fails)

private abbrev Work := Rows × Marks × List Board
private abbrev WorkEnc := encPair F (encPair Ms Tabs)

private theorem compiled_poly :
    ComputableInPolyTime (fun p : Work => compiled p.1 p.2.1 p.2.2) WorkEnc F := by
  let args := (fst F (encPair Ms Tabs)).prod (snd F (encPair Ms Tabs)).fst'
  let blocks := (flatten R).comp ((map reject_rows_poly).comp (snd F (encPair Ms Tabs)).snd')
  exact listAppend' (global_clauses_poly.comp args) blocks

private theorem evaluated_row_poly :
    ComputableInPolyTime (fun p : Rows × Clause' => p.2.eval (TwoSAT.assignment p.1)) (encPair F R) B := by
  let h := encPair F R
  let data := fst h L
  let lit := snd h L
  let value := TwoSAT.computableInPolyTime_assignment.comp (data.fst'.prod lit.fst')
  exact anyWithInput (test := fun (p : Rows × Clause') l => Literal.eval (TwoSAT.assignment p.1) l)
    (snd F R) (beq value lit.snd')

private theorem read_board_poly :
    ComputableInPolyTime (fun p : Rows × Board => readBoard (TwoSAT.assignment p.1) p.2) (encPair F Tab) Js := by
  let k := encPair F Tab
  let data := fst k Rep
  let r := snd k Rep
  let tested := evaluated_row_poly.comp (data.fst'.prod r.fst')
  let select := tested.ite (const none) r.snd'
  let replies := (snd F Tab).snd'.snd'
  have read := findSome_poly (offer := fun (p : Rows × Board) (t : Reply) =>
    if Clause.eval (TwoSAT.assignment p.1) t.1 then none else t.2) replies select
  exact optionGetDWithInput read (const [])

attribute [local irreducible] readBoard TwoSAT.assignment in
private theorem recovered_poly :
    ComputableInPolyTime (fun p : Rows × List Board => recovered p.1 p.2) (encPair F Tabs) Ns := by
  let data := fst (encPair F Tabs) Tab
  let tab := snd (encPair F Tabs) Tab
  have read : ComputableInPolyTime (fun p : (Rows × List Board) × Board => readBoard (TwoSAT.assignment p.1.1) p.2)
      (encPair (encPair F Tabs) Tab) Js := read_board_poly.comp (data.fst'.prod tab)
  have picked := flatMapWithInput (f := fun (p : Rows × List Board) b => readBoard (TwoSAT.assignment p.1) b)
    (snd F Tabs) read
  exact (map (fst N E)).comp picked

private theorem fits_width_poly : ComputableInPolyTime fitsWidth Tabs B := by
  let read := ((length_list M).comp (snd Ns (encPair Ms Reps)).fst').comp (snd Tabs Tab)
  exact allWithInput (test := fun (_ : List Board) b => decide (b.2.1.length ≤ 2))
    id' (unary_le' read (const 2))

attribute [local irreducible] compiled recovered fitsWidth TwoSAT.solve in
private theorem solve_board_poly :
    ComputableInPolyTime (fun p : Work => solveBoard p.1 p.2.1 p.2.2) WorkEnc Out := by
  let aux := snd F (encPair Ms Tabs)
  let build := compiled_poly.prod aux.snd'
  let finish := (optionSome (encOption Ns)).comp ((optionSome Ns).comp recovered_poly)
  let lookup := (TwoSAT.computableInPolyTime_solve.comp (fst F Tabs)).ite finish (const (some none))
  exact (fits_width_poly.comp aux.snd').ite (lookup.comp build) (const none)

private theorem positive_poly : ComputableInPolyTime positiveRow R B :=
  allWithInput (test := fun (_ : Clause') (l : Literal Nat) => l.2) id' (snd R L).snd'

theorem legal_poly : ComputableInPolyTime (fun f : Rows => f.all legalRow) F B :=
  allWithInput (test := fun (_ : Rows) r => legalRow r) id'
    ((bool_or' positive_poly ChainMatching.Resources.negativePair_poly).comp (snd F R))

theorem inventory_poly : ComputableInPolyTime (fun f : Rows => List.range (domains f).length) F Ns := by
  let size := (length_list (encPair R Y)).comp ((zipIdx R).comp (filter positive_poly))
  exact ((map unary_to_binary).comp (unary_range' size)).of_enc_eq (fun _ => by simp [domains,groups,Function.comp_def])

attribute [local irreducible] boards catalogue observed in
private theorem prepare_poly : ComputableInPolyTime prepare F (encPair Ms Tabs) := by
  have raw : ComputableInPolyTime (fun f : Rows => (f,List.range (domains f).length,catalogue f))
      F (encPair F Z) := id'.prod (inventory_poly.prod catalogue_poly)
  let input := snd F Z
  let table := ChainMatching.Resources.collisionTable_poly.comp (fst F Z)
  let observe := observed_poly.comp (table.prod input.snd')
  let toBoards := (fst Z Ms).fst'.prod ((fst Z Ms).snd'.prod (snd Z Ms))
  exact ((snd Z Ms).prod (boards_poly.comp toBoards)).comp ((input.prod observe).comp raw)

attribute [local irreducible] prepare solveBoard in
theorem solve_regions_poly : ComputableInPolyTime solveRegions F Out :=
  legal_poly.ite (solve_board_poly.comp (ChainMatching.Resources.collisionTable_poly.prod prepare_poly)) (const none)

#print axioms parts_poly
#print axioms observed_poly
#print axioms solve_regions_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions
