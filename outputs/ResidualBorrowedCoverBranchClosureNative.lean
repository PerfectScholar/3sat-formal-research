import ResidualBorrowedCoverBranchClosureSolver

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.SemanticSupport CanonicalResidual.OrientedLinkBatch
open CanonicalResidual.ChainMatching (clash)

set_option maxRecDepth 19500
set_option maxHeartbeats 650000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev Y := encUnary
private abbrev B := encBool
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev E := encPair R R
private abbrev J := encPair N E
private abbrev Js := encList J
private abbrev P := encPair N N
private abbrev Ps := encList P
private abbrev Ns := encList N
private abbrev C := encPair F Y
private abbrev Req := encPair C Js
private abbrev Par := encPair Req Ps
private abbrev Stage := encPair Par Ps
private abbrev Out := encOption (encOption Ns)

private theorem clash_poly :
    ComputableInPolyTime (fun p : Rows × NamePair => clash p.1 p.2.1 p.2.2) (encPair F P) B := by
  let table := fst F P
  let pair := snd F P
  let a := pair.fst'.prod (const (encOut := B) false)
  let b := pair.snd'.prod (const (encOut := B) false)
  exact bool_or' (contains table (cons' a (cons' b (const [])))) (contains table (cons' b (cons' a (const []))))

private theorem deny_poly : ComputableInPolyTime deny P R :=
  let a := (fst N N).prod (const (encOut := B) false)
  let b := (snd N N).prod (const (encOut := B) false)
  cons' a (cons' b (const []))

private theorem by_name_poly : ComputableInPolyTime (fun p : List Job × Nat => byName p.1 p.2)
    (encPair Js N) Js := by
  let q := fst (encPair Js N) J
  let job := snd (encPair Js N) J
  exact filterWithInput (test := fun (p : List Job × Nat) (a : Job) => a.1 == p.2)
    (fst Js N) (beq job.fst' q.snd')

attribute [local irreducible] refutes in
private theorem realization_poly :
    ComputableInPolyTime (fun p : Request × (Job × Job) => refutesRealization p.1 p.2.1 p.2.2)
      (encPair Req (encPair J J)) B := by
  let jobs := snd Req (encPair J J)
  let a := jobs.fst'.snd'
  let b := jobs.snd'.snd'
  let distinct := bool_and' (bne a.fst' b.fst') (bne a.snd' b.snd')
  exact distinct.ite refutes_poly (const true)

attribute [local irreducible] byName refutesRealization in
theorem learnable_poly :
    ComputableInPolyTime (fun p : Request × NamePair => learnable p.1 p.2)
      (encPair Req P) B := by
  let q := fst Req P
  let p := snd Req P
  let first := by_name_poly.comp (q.snd'.prod p.fst')
  let second := by_name_poly.comp (q.snd'.prod p.snd')
  let saved := encPair Req (encPair Js Js)
  let info := fst (encPair saved J) J
  let right := snd (encPair saved J) J
  let argument := info.fst'.fst'.prod (info.snd'.prod right)
  let inner := allWithInput
    (test := fun (c : (Request × (List Job × List Job)) × Job) j => refutesRealization c.1.1 c.2 j)
    (fst saved J).snd'.snd' (realization_poly.comp argument)
  let both := allWithInput (test := fun (c : Request × (List Job × List Job)) a =>
    c.2.2.all (refutesRealization c.1 a)) (snd Req (encPair Js Js)).fst' inner
  exact both.comp (q.prod (first.prod second))

attribute [local irreducible] clash in
private theorem seed_list_poly :
    ComputableInPolyTime (fun p : Rows × List Nat =>
      p.2.flatMap fun a => (p.2.filter fun b => decide (a < b) && !clash p.1 a b).map (fun b => (a,b)))
      (encPair F Ns) Ps := by
  let data := encPair F Ns
  let arg := fst (encPair data N) N
  let v := arg.snd'
  let w := snd (encPair data N) N
  let deny := clash_poly.comp (arg.fst'.fst'.prod (v.prod w))
  let test := bool_and' (binary_lt' v w) (bool_not.comp deny)
  let pairs := filterWithInput (test := fun (p : (Rows × List Nat) × Nat) b =>
    decide (p.2 < b) && !clash p.1.1 p.2 b) (fst data N).snd' test
  let emit := mapWithInput (f := fun (p : (Rows × List Nat) × Nat) b => (p.2,b)) pairs (v.prod w)
  exact flatMapWithInput (f := fun (p : Rows × List Nat) a =>
    (p.2.filter fun b => decide (a < b) && !clash p.1 a b).map (fun b => (a,b))) (snd F Ns) emit

theorem seed_poly : ComputableInPolyTime seed Req Ps := by
  let args := fst C Js
  let live := snd C Js
  let names := (AutarkyProfile.dedup_poly N).comp ((map (fst N E)).comp live)
  exact seed_list_poly.comp (args.fst'.prod names)

private theorem learned_poly :
    ComputableInPolyTime (fun p : List NamePair × List NamePair => learned p.1 p.2)
      (encPair Ps Ps) Ps := by
  let p := fst (encPair Ps Ps) P
  let item := snd (encPair Ps Ps) P
  exact filterWithInput (test := fun (p : List NamePair × List NamePair) j => !p.2.contains j)
    (fst Ps Ps) (bool_not.comp (contains p.snd' item))

attribute [local irreducible] learned deny in
private theorem working_poly :
    ComputableInPolyTime (fun p : (Rows × List NamePair) × List NamePair => working p.1.1 p.1.2 p.2)
      (encPair (encPair F Ps) Ps) F := by
  let front := fst (encPair F Ps) Ps
  let pending := snd (encPair F Ps) Ps
  let extra := (map deny_poly).comp (learned_poly.comp (front.snd'.prod pending))
  exact listAppend' front.fst' extra

attribute [local irreducible] working learnable in
theorem advance_poly :
    ComputableInPolyTime (fun p : (Request × List NamePair) × List NamePair => advance p.1.1 p.1.2 p.2)
      Stage Ps := by
  let front := fst Par Ps
  let q := front.fst'
  let pending := snd Par Ps
  let table := working_poly.comp ((q.fst'.fst'.prod front.snd').prod pending)
  let station := encPair Req Ps
  let args := fst station P
  let p := snd station P
  let skip := bool_not.comp (learnable_poly.comp (args.fst'.prod p))
  let step := filterWithInput (test := fun (p : Request × List NamePair) k => !learnable p.1 k)
    (snd Req Ps) skip
  let input := ((table.prod q.fst'.snd').prod q.snd').prod pending
  exact step.comp input

attribute [local irreducible] advance in
theorem settle_poly :
    ComputableInPolyTime (fun p : Request × List NamePair => settle p.1 p.2) Par Ps := by
  let all := snd Req Ps
  exact iterateWith (par := id) (step := fun (p : Request × List NamePair) a => advance p.1 p.2 a)
    (id' (encIn := Par)) ((length_list P).comp all) all advance_poly all.polyBounded_length
    (fun p k _ => length_encList_sublist P (iterate_sublist p.1 p.2 k))

attribute [local irreducible] seed working settle in
theorem strengthened_poly : ComputableInPolyTime strengthened Req F := by
  let state := (id' (encIn := Req)).prod seed_poly
  let work := fst Req Ps
  let all := snd Req Ps
  let done := ((work.fst'.fst'.prod all).prod settle_poly)
  exact working_poly.comp (done.comp state)

attribute [local irreducible] strengthened runConditional close in
theorem finish_poly : ComputableInPolyTime finish Req Out := by
  let settings := fst C Js
  let live := snd C Js
  let data := ((strengthened_poly.prod settings.snd').prod live)
  let resume := run_conditional_poly.comp ((fst C Js).prod close_poly)
  exact resume.comp data

attribute [local irreducible] runConditional finish in
theorem run_learned_poly : ComputableInPolyTime runLearned Req Out := by
  let resume := optionElimWithInput (body := fun (_ : Request) a => some a)
    run_conditional_poly finish_poly ((optionSome (encOption Ns)).comp (snd Req (encOption Ns)))
  exact resume.of_enc_eq (fun q => by cases h : runConditional q <;> simp [runLearned,h])

private theorem count_poly : ComputableInPolyTime (fun f : Rows => (domains f).length) F Y :=
  ((length_list N).comp inventory_poly).of_enc_eq (fun _ => by simp)

attribute [local irreducible] runLearned close catalogue in
theorem solve_learned_poly : ComputableInPolyTime solveLearned F Out := by
  let args := ChainMatching.Resources.collisionTable_poly.prod count_poly
  let prepared := args.prod catalogue_poly
  let job := run_learned_poly.comp ((fst C Js).prod close_poly)
  exact legal_poly.ite (job.comp prepared) (const none)

#print axioms learnable_poly
#print axioms seed_poly
#print axioms settle_poly
#print axioms strengthened_poly
#print axioms finish_poly
#print axioms solve_learned_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs
