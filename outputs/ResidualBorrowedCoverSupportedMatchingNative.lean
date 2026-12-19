import ResidualBorrowedCoverSupportedMatchingSolver

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.SemanticSupport CanonicalResidual.ProjectionWidth
open CanonicalResidual.OrientedLinkBatch
open CanonicalResidual.ChainMatching (clash)

set_option maxRecDepth 19000
set_option maxHeartbeats 900000

private abbrev N := encNat
private abbrev Y := encUnary
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev V := encPair Y L
private abbrev Vs := encList V
private abbrev T := encPair V V
private abbrev Ts := encList T
private abbrev Ds := encList (encPair R Y)
private abbrev E := encPair R R
private abbrev P := encPair E E
private abbrev Ps := encList P
private abbrev J := encPair N E
private abbrev Js := encList J
private abbrev Ns := encList N
private abbrev Q := encPair F Js
private abbrev PairInput := (Rows × List Job) × Job
private abbrev C := encPair Q J
private abbrev D := encPair F (encPair Y Js)
private abbrev EncVerdict := encOption (encOption Ns)

private theorem positive_poly : ComputableInPolyTime positiveRow R B :=
  allWithInput (test := fun (_ : Clause') (l : Literal Nat) => l.2)
    (id' (encIn := R)) (snd R L).snd'

private theorem legal_poly : ComputableInPolyTime (fun f : Rows => f.all legalRow) F B :=
  allWithInput (test := fun (_ : Rows) r => legalRow r) id'
    ((bool_or' positive_poly ChainMatching.Resources.negativePair_poly).comp (snd F R))

private theorem domains_poly : ComputableInPolyTime domains F Ds :=
  (zipIdx R).comp (filter positive_poly)

private theorem relation_poly :
    ComputableInPolyTime (fun p : Rows × List ChoicePair.Choice => ChoicePair.initialRelation p.1 p.2)
      (encPair F Vs) Ts := by
  let A := encPair F Vs
  let H := encPair A V
  let fields := fst H V
  let a := fields.snd'
  let b := snd H V
  have pair := ChoicePath.compatible_poly.comp (fields.fst'.fst'.prod (a.snd'.prod b.snd'))
  have candidates := filterWithInput (test := fun (p : (Rows × List ChoicePair.Choice) × ChoicePair.Choice)
      (b : ChoicePair.Choice) => ChoicePath.compatible p.1.1 p.2.2 b.2) (fst A V).snd' pair
  have edges := mapWithInput (f := fun (p : (Rows × List ChoicePair.Choice) × ChoicePair.Choice) b => (p.2,b))
    candidates (a.prod b)
  exact flatMapWithInput (snd F Vs) edges

private theorem source_poly : ComputableInPolyTime source F (encPair Ds Ts) :=
  domains_poly.prod (relation_poly.comp (ChainMatching.Resources.collisionTable_poly.prod
    (ChoicePair.options_poly.comp domains_poly)))

private theorem job_poly : ComputableInPolyTime job T J := by
  let color := snd V V
  let first := fst V V
  let tag := (unary_to_binary.comp color.fst').prod (const (encOut := B) true)
  let colorKey := cons' tag (cons' color.snd' (const []))
  let tag := (unary_to_binary.comp first.fst').prod (const (encOut := B) true)
  let rowKey := cons' tag (const [])
  exact first.snd'.fst'.prod (rowKey.prod colorKey)

attribute [local irreducible] source job in
theorem catalogue_poly : ComputableInPolyTime catalogue F Js :=
  (map job_poly).comp (ChoicePair.MatchingRelaxation.tags_poly.comp source_poly)

theorem maximum_poly : ComputableInPolyTime maximum Js Js :=
  Matching.pick_poly.comp Matching.board_poly

private theorem honors_poly :
    ComputableInPolyTime (fun p : Endpoints × Job => honors p.1 p.2) (encPair E J) B := by
  let p := fst E J
  let j := (snd E J).snd'
  exact bool_or' (bool_not.comp (beq j.fst' p.fst')) (beq j.snd' p.snd')

private theorem pin_poly :
    ComputableInPolyTime (fun p : List Job × Pins => pin p.1 p.2) (encPair Js P) Js := by
  let A := encPair Js P
  let pins := (fst A J).snd'
  let j := snd A J
  let checks := bool_and' (honors_poly.comp (pins.fst'.prod j)) (honors_poly.comp (pins.snd'.prod j))
  exact filterWithInput (test := fun (p : List Job × Pins) j => honors p.2.1 j && honors p.2.2 j)
    (fst Js P) checks

private theorem supports_poly :
    ComputableInPolyTime (fun p : (Nat × List Job) × Pins => coSupports p.1.1 p.1.2 p.2)
      (encPair (encPair Y Js) P) B := by
  let inp := fst (encPair Y Js) P
  let args := inp.snd'.prod (snd (encPair Y Js) P)
  let size := (length_list J).comp (maximum_poly.comp (pin_poly.comp args))
  exact beq size inp.fst'

private theorem clash_poly :
    ComputableInPolyTime (fun p : Rows × (Nat × Nat) => clash p.1 p.2.1 p.2.2)
      (encPair F (encPair N N)) B := by
  let table := fst F (encPair N N)
  let xy := snd F (encPair N N)
  let a := xy.fst'.prod (const (encOut := B) false)
  let b := xy.snd'.prod (const (encOut := B) false)
  exact bool_or' (contains table (cons' a (cons' b (const [])))) (contains table (cons' b (cons' a (const []))))

attribute [local irreducible] clash in
private theorem one_forbidden_poly :
    ComputableInPolyTime (fun p : PairInput =>
      (p.1.2.filter (fun b => ((leftKey p.2 != leftKey b) && (rightKey p.2 != rightKey b)) && clash p.1.1 p.2.1 b.1)).map
        (fun b => (p.2.2,b.2))) C Ps := by
  let data := fst C J
  let b := snd C J
  let a := data.snd'
  let differentRows := bool_not.comp (beq a.snd'.fst' b.snd'.fst')
  let differentResources := bool_not.comp (beq a.snd'.snd' b.snd'.snd')
  let different := bool_and' differentRows differentResources
  let blocked := clash_poly.comp (data.fst'.fst'.prod (a.fst'.prod b.fst'))
  have kept : ComputableInPolyTime (fun p : PairInput =>
      p.1.2.filter (fun b => ((leftKey p.2 != leftKey b) && (rightKey p.2 != rightKey b)) && clash p.1.1 p.2.1 b.1)) C Js :=
    filterWithInput
      (test := fun (p : PairInput) b => ((leftKey p.2 != leftKey b) && (rightKey p.2 != rightKey b)) && clash p.1.1 p.2.1 b.1)
      (fst Q J).snd' (bool_and' different blocked)
  have emit : ComputableInPolyTime (fun p : PairInput × Job => (p.1.2.2,p.2.2)) (encPair C J) P :=
    a.snd'.prod b.snd'
  exact mapWithInput (f := fun (p : PairInput) b => (p.2.2,b.2)) kept emit

theorem forbidden_pins_poly :
    ComputableInPolyTime (fun p : Rows × List Job => forbiddenPins p.1 p.2) Q Ps :=
  (AutarkyProfile.dedup_poly P).comp (flatMapWithInput (snd F Js) one_forbidden_poly)

attribute [local irreducible] coSupports forbiddenPins in
theorem certified_poly :
    ComputableInPolyTime (fun p : Rows × (Nat × List Job) => certified p.1 p.2.1 p.2.2) D B := by
  let inner := encPair Y Js
  let list := forbidden_pins_poly.comp ((fst F inner).prod (snd F inner).snd')
  let read := (fst D P).snd'.prod (snd D P)
  exact allWithInput (test := fun (p : Rows × (Nat × List Job)) z => !coSupports p.2.1 p.2.2 z)
    list (bool_not.comp (supports_poly.comp read))

private abbrev FinishInput := Rows × (Nat × (List Job × List Job))
private abbrev EncFinish := encPair F (encPair Y (encPair Js Js))

attribute [local irreducible] certified in
private theorem finish_poly :
    ComputableInPolyTime (fun p : FinishInput => finish p.1 p.2.1 p.2.2.1 p.2.2.2) EncFinish EncVerdict := by
  let tail := snd F (encPair Y (encPair Js Js))
  let full := beq ((length_list J).comp tail.snd'.snd') tail.fst'
  let table := ChainMatching.Resources.collisionTable_poly.comp (fst F (encPair Y (encPair Js Js)))
  let safe := certified_poly.comp (table.prod (tail.fst'.prod tail.snd'.fst'))
  let model := (map (fst N E)).comp tail.snd'.snd'
  let found := (optionSome (encOption Ns)).comp ((optionSome Ns).comp model)
  exact full.ite (safe.ite found (const none)) (const (some none))

attribute [local irreducible] finish catalogue maximum in
theorem solve_poly : ComputableInPolyTime solve F EncVerdict := by
  let join := (fst F Js).prod
    (((length_list (encPair R Y)).comp (domains_poly.comp (fst F Js))).prod
      ((snd F Js).prod (maximum_poly.comp (snd F Js))))
  exact legal_poly.ite (finish_poly.comp (join.comp (id'.prod catalogue_poly))) (const none)

#print axioms catalogue_poly
#print axioms forbidden_pins_poly
#print axioms certified_poly
#print axioms solve_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching
