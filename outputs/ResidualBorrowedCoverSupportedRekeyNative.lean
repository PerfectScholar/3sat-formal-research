import ResidualBorrowedCoverSupportedRekeySolver

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.SemanticSupport CanonicalResidual.OrientedLinkBatch
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Batch
  (lookup lookup_poly aliases_poly)

set_option maxRecDepth 19500
set_option maxHeartbeats 600000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev Y := encUnary
private abbrev B := encBool
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev Points := encPair R R
private abbrev J := encPair N Points
private abbrev Js := encList J
private abbrev I := encPair J N
private abbrev Is := encList I
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev P := encPair I I
private abbrev Ps := encList P
private abbrev Reply := encPair E B
private abbrev Replies := encList Reply
private abbrev Ns := encList N
private abbrev C := encPair F Y
private abbrev RequestEnc := encPair C Js
private abbrev Ready := encPair (encPair Y Js) (encPair Replies Es)
private abbrev VerdictEnc := encOption (encOption Ns)

private theorem enumerate_poly : ComputableInPolyTime (fun js : List Job => js.zipIdx) Js Is := by
  let item := (fst J Y).prod (unary_to_binary.comp (snd J Y))
  apply ((map item).comp (zipIdx J)).of_enc_eq
  intro js
  simp only [Function.comp_apply, List.map_id_fun']
  rfl

theorem pairs_poly : ComputableInPolyTime pairs Is Ps := by
  let arg := fst (encPair Is I) I
  let a := arg.snd'
  let b := snd (encPair Is I) I
  let near := filterWithInput (test := fun (q : List Indexed × Indexed) (b : Indexed) => decide (q.2.2 < b.2))
    (fst Is I) (binary_lt' a.snd' b.snd')
  let ordered := mapWithInput (f := fun (q : List Indexed × Indexed) (b : Indexed) => (q.2,b))
    near (a.prod b)
  exact flatMapWithInput (f := fun (xs : List Indexed) a =>
    (xs.filter fun b => decide (a.2 < b.2)).map (fun b => (a,b))) id' ordered

private theorem pin_poly :
    ComputableInPolyTime (fun p : List Job × Pins => pin p.1 p.2) (encPair Js (encPair Points Points)) Js := by
  let A := encPair Js (encPair Points Points)
  let pins := (fst A J).snd'
  let j := (snd A J).snd'
  let first := bool_or' (bne j.fst' pins.fst'.fst') (beq j.snd' pins.fst'.snd')
  let second := bool_or' (bne j.fst' pins.snd'.fst') (beq j.snd' pins.snd'.snd')
  exact filterWithInput (test := fun (p : List Job × Pins) (job : Job) => honors p.2.1 job && honors p.2.2 job)
    (fst Js (encPair Points Points)) (bool_and' first second)

private theorem support_poly :
    ComputableInPolyTime (fun p : (Nat × List Job) × Pins => coSupports p.1.1 p.1.2 p.2)
      (encPair (encPair Y Js) (encPair Points Points)) B := by
  let args := fst (encPair Y Js) (encPair Points Points)
  let pinned := pin_poly.comp (args.snd'.prod (snd (encPair Y Js) (encPair Points Points)))
  exact beq ((length_list J).comp (maximum_poly.comp pinned)) args.fst'

attribute [local irreducible] blocked coSupports in
private theorem kind_poly :
    ComputableInPolyTime (fun p : Request × Pair => kind p.1.1.1 p.1.1.2 p.1.2 p.2.1.1 p.2.2.1)
      (encPair RequestEnc P) (encOption B) := by
  let src := fst RequestEnc P
  let a := (snd RequestEnc P).fst'.fst'
  let b := (snd RequestEnc P).snd'.fst'
  let pins := a.snd'.prod b.snd'
  let feasible := support_poly.comp ((src.fst'.snd'.prod src.snd').prod pins)
  let deny := blocked_poly.comp ((src.fst'.fst'.prod a).prod b)
  let no := const (encIn := encPair RequestEnc P) (encOut := encOption B) none
  let classified := feasible.ite ((optionSome B).comp deny) no
  let old := (beq a.snd'.snd' b.snd'.snd').ite (const (some true)) classified
  exact (beq a.snd'.fst' b.snd'.fst').ite no old

attribute [local irreducible] kind in
theorem classify_poly :
    ComputableInPolyTime (fun p : Request × Pair => classify p.1 p.2)
      (encPair RequestEnc P) (encOption Reply) := by
  let item := (fst (encPair RequestEnc P) B).snd'
  let fields := item.fst'.snd'.prod item.snd'.snd'
  exact optionMapWithInput
    (f := fun (p : Request × Pair) (flag : Bool) => ((p.2.1.2,p.2.2.2),flag)) kind_poly
    (fields.prod (snd (encPair RequestEnc P) B))

private theorem option_list_poly : ComputableInPolyTime (Option.toList : Option Record → List Record)
    (encOption Reply) Replies := by
  let code := optionElimWithInput (body := fun (_ : Option Record) x => [x])
    (id' (encIn := encOption Reply)) (const [])
    (cons' (snd (encOption Reply) Reply) (const []))
  exact code.of_enc_eq (fun x => by cases x <;> rfl)

attribute [local irreducible] pairs classify in
theorem cached_poly : ComputableInPolyTime cached RequestEnc Replies := by
  let candidates := pairs_poly.comp (enumerate_poly.comp (snd C Js))
  let code := flatMapWithInput (f := fun (q : Request) (p : Pair) => (classify q p).toList)
    candidates (option_list_poly.comp classify_poly)
  have same (q : Request) (xs : List Pair) :
      xs.flatMap (fun p => (classify q p).toList) = xs.filterMap (classify q) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => cases option : classify q x <;> simp [option,ih]
  exact code.of_enc_eq (fun q => congrArg Replies (same q _).symm)

private theorem joined_poly : ComputableInPolyTime joined Replies Es :=
  (map (fst E B)).comp (filter (snd E B))

theorem checked_poly :
    ComputableInPolyTime (fun p : Edges × List Record => checked p.1 p.2) (encPair Es Replies) B := by
  let tbl := (fst (encPair Es Replies) Reply).fst'
  let record := snd (encPair Es Replies) Reply
  let first := lookup_poly.comp (tbl.prod record.fst'.fst')
  let other := lookup_poly.comp (tbl.prod record.fst'.snd')
  exact allWithInput (test := fun (p : Edges × List Record) (r : Record) =>
    r.2 || (lookup p.1 r.1.1 != lookup p.1 r.1.2)) (snd Es Replies)
    (bool_or' record.snd' (bne first other))

attribute [local irreducible] lookup in
theorem recolored_poly :
    ComputableInPolyTime (fun p : Edges × List Indexed => recolored p.1 p.2) (encPair Es Is) Js := by
  let tbl := (fst (encPair Es Is) I).fst'
  let old := snd (encPair Es Is) I
  let number := lookup_poly.comp (tbl.prod old.snd')
  let key := cons' (number.prod (const (encOut := B) true)) (const (encOut := R) [])
  let job := old.fst'.fst'.prod (old.fst'.snd'.fst'.prod key)
  exact mapWithInput (f := fun (p : Edges × List Indexed) (x : Indexed) =>
    rename (lookup p.1) x) (snd Es Is) job

attribute [local irreducible] checked recolored maximum in
private theorem decide_board_poly :
    ComputableInPolyTime
      (fun p : (Nat × List Job) × (List Record × Edges) => decideBoard p.1.1 p.1.2 p.2.1 p.2.2)
      Ready VerdictEnc := by
  let front := fst (encPair Y Js) (encPair Replies Es)
  let back := snd (encPair Y Js) (encPair Replies Es)
  let guard := checked_poly.comp (back.snd'.prod back.fst')
  let candidates := recolored_poly.comp (back.snd'.prod (enumerate_poly.comp front.snd'))
  let picked := front.fst'.prod (maximum_poly.comp candidates)
  let size := (length_list J).comp (snd Y Js)
  let read := (map (fst N Points)).comp (snd Y Js)
  let sat := (optionSome (encOption Ns)).comp ((optionSome Ns).comp read)
  let finish := (beq size (fst Y Js)).ite sat (const (some none))
  exact guard.ite (finish.comp picked) (const none)

attribute [local irreducible] cached joined decideBoard in
theorem run_poly : ComputableInPolyTime run RequestEnc VerdictEnc := by
  let head := fst C Js
  let live := snd C Js
  let records := id' (encIn := Replies)
  let shared := records.prod (aliases_poly.comp joined_poly)
  let staged := (head.snd'.prod live).prod cached_poly
  let start := (fst (encPair Y Js) Replies).prod (shared.comp (snd (encPair Y Js) Replies))
  exact decide_board_poly.comp (start.comp staged)

private theorem count_poly : ComputableInPolyTime (fun f : Rows => (domains f).length) F Y :=
  ((length_list N).comp inventory_poly).of_enc_eq (fun _ => by simp)

attribute [local irreducible] run close catalogue in
theorem solve_poly : ComputableInPolyTime solve F VerdictEnc := by
  let args := ChainMatching.Resources.collisionTable_poly.prod count_poly
  let prepared := args.prod catalogue_poly
  let runOn := run_poly.comp ((fst C Js).prod close_poly)
  exact legal_poly.ite (runOn.comp prepared) (const none)

#print axioms pairs_poly
#print axioms classify_poly
#print axioms cached_poly
#print axioms run_poly
#print axioms solve_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport
