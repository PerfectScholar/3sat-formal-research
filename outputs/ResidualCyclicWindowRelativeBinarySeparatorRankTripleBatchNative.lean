import ResidualCyclicWindowRelativeBinarySeparatorRankTripleBatch

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.SeparatorRank.TripleBatch

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open FrameClosure (Small)
open TwoTerminal (Names)
open BinaryTorsoPath.Mixed (orElse_sound orElse_poly)
open AffineFrameConsequences (hull hull_poly)
open TernaryMixedRelation (Point points encPoint encTable)
open TwoTerminal.SignedIncidence.Components (discover_poly)
open BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents
  (localState local_state_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
local notation "cut_poly" => BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents.TriplePeel.cut_poly

attribute [local irreducible] ComputableInPolyTime
set_option maxHeartbeats 2100000
set_option maxRecDepth 15000

private abbrev G := XORSAT.encoding
private abbrev F := encCNF
private abbrev S := encPair G F
private abbrev N := encNat
private abbrev Ns := encList N
private abbrev B := encBool
private abbrev O := encOption B
private abbrev P := encPair N (encPair N N)
private abbrev Q := encPair S P
private abbrev Z := encPair encPoint O
private abbrev Zs := encList Z
private abbrev Votes := encPair encTable encTable
private abbrev D := encPair Ns Votes
private abbrev Ds := encList D
private abbrev A := encPair Ds S
private abbrev OA := encOption A
private abbrev W := encPair P Ds

private theorem cells_poly (v : Bool) :
    ComputableInPolyTime (cells · v) Zs encTable := by
  let yes := beq (snd Zs Z).snd' (const (encOut := O) (some v))
  let found := filterWithInput (test := fun (_ : Encoding.Reports) r => r.2 == some v) (id' (encIn := Zs)) yes
  exact (map (fst encPoint O)).comp found

private theorem observe_poly (cap : Nat) : ComputableInPolyTime (observe cap) Q Zs := by
  let status := (AffineRelativeBasis.solveRank_poly cap).comp Encoding.pinned_poly
  exact mapWithInput (f := fun (q : Request) b => (b,AffineRelativeBasis.solveRank cap (Encoding.pinned q.1 q.2 b)))
    (const (encOut := encTable) points) ((snd Q encPoint).prod status)

attribute [local irreducible] observe cells in
private theorem evidence_poly (cap : Nat) : ComputableInPolyTime (evidence cap) Q Votes :=
  ((cells_poly true).prod (cells_poly false)).comp (observe_poly cap)

attribute [local irreducible] evidence in
theorem reports_poly (cap : Nat) : ComputableInPolyTime (reports cap) Q Ds := by
  let q := fst Q Ns
  let ns := snd Q Ns
  let zones := discover_poly.comp (cut_poly)
  let localData := local_state_poly.comp (q.fst'.prod ns)
  let report := (evidence_poly cap).comp (localData.prod q.snd')
  exact mapWithInput (f := fun (q : Request) ns => (ns,evidence cap (localState q.1 ns,q.2)))
    zones (ns.prod report)

theorem completeGroup_poly : ComputableInPolyTime completeGroup D B := by
  let decision := (fst D encPoint).snd'
  let b := snd D encPoint
  let covered := bool_or' (contains decision.fst' b) (contains decision.snd' b)
  exact allWithInput (test := fun (g : Group) b => g.2.1.contains b || g.2.2.contains b)
    (const (encOut := encTable) points) covered

private theorem cell_poly : ComputableInPolyTime (fun q : List Group × Point => cell q.1 q.2)
    (encPair Ds encPoint) O := by
  let key := encPair Ds encPoint
  let groups := fst Ds encPoint
  let vote := (snd key D).snd'
  let point := (fst key D).snd'
  let rejected := anyWithInput (test := fun (q : List Group × Point) (g : Group) => g.2.2.contains q.2)
    groups (contains vote.snd' point)
  let accepted := allWithInput (test := fun (q : List Group × Point) (g : Group) => g.2.1.contains q.2)
    groups (contains vote.fst' point)
  exact rejected.ite (const (some false)) (accepted.ite (const (some true)) (const none))

attribute [local irreducible] cell in
theorem joined_poly : ComputableInPolyTime joined Ds Zs :=
  mapWithInput (f := fun (gs : List Group) b => (b,cell gs b)) (const (encOut := encTable) points)
    ((snd Ds encPoint).prod cell_poly)

attribute [local irreducible] joined Encoding.compile Encoding.complete Encoding.admitted in
theorem build_poly : ComputableInPolyTime (fun p : Ports × List Group => build p.1 p.2) W OA := by
  let gs := snd P Ds
  let report := joined_poly.comp gs
  let table := Encoding.admitted_poly.comp report
  let artifact := Encoding.compile_poly.comp ((fst P Ds).prod table)
  let tag := optionMapWithInput (f := fun (p : Ports × List Group) s => (p.2,s))
    artifact ((fst W S).snd'.prod (snd W S))
  exact ((listIsEmpty' D).comp gs).ite (const none)
    ((Encoding.complete_poly.comp report).ite tag (const none))

attribute [local irreducible] build completeGroup reports in
theorem prepare_poly (cap : Nat) : ComputableInPolyTime (prepare cap) Q OA := by
  let fromAll := build_poly
  let fromComplete := build_poly.comp ((fst P Ds).prod ((filter completeGroup_poly).comp (snd P Ds)))
  let keep := (optionSome A).comp (snd W A)
  have fallback := optionElimWithInput (body := fun (_ : Ports × List Group) a => some a)
    fromAll fromComplete keep
  have machine := fallback.comp ((snd S P).prod (reports_poly cap))
  apply machine.of_enc_eq
  intro q
  change OA ((build q.2 (reports cap q)).orElse (fun _ => build q.2 ((reports cap q).filter completeGroup))) =
    OA ((build q.2 (reports cap q)).elim (build q.2 ((reports cap q).filter completeGroup)) some)
  cases build q.2 (reports cap q) <;> rfl

theorem replace_poly :
    ComputableInPolyTime (fun p : State × Assembly => replace p.1 p.2) (encPair S A) S := by
  have erased_poly : ComputableInPolyTime erased Ds Ns := (flatten N).comp (map (fst Ns Votes))
  let a := snd S A
  let s := fst S A
  let trim := erased_poly.comp a.fst'
  let affine := restAffine_poly.comp (s.prod trim)
  let body := TwoTerminal.outsideRows_poly.comp (s.snd'.prod trim)
  exact (listAppend' affine a.snd'.fst').prod (listAppend' a.snd'.snd' body)

attribute [local irreducible] JointSaturation.run hull ComponentRank.solveParts in
theorem postBatch_poly (cap : Nat) : ComputableInPolyTime (JointSaturation.solveFixed cap) S O :=
  ((ComponentRank.solveParts_poly cap).comp ((id' (encIn := S)).prod (hull_poly.comp (snd G F)))).comp
    (JointSaturation.run_poly cap)

attribute [local irreducible] prepare replace JointSaturation.solveFixed in
private theorem tryPorts_poly (cap : Nat) : ComputableInPolyTime (tryPorts cap) Q O := by
  let state := replace_poly.comp ((fst Q A).fst'.prod (snd Q A))
  let verdict := (postBatch_poly cap).comp state
  have ready := optionElimWithInput (body := fun (q : Request) out => JointSaturation.solveFixed cap (replace q.1 out))
    (prepare_poly cap) (const none) verdict
  apply ready.of_enc_eq
  intro q
  unfold tryPorts
  cases prepare cap q <;> rfl

attribute [local irreducible] tryPorts candidates in
theorem tryTriples_poly (cap : Nat) : ComputableInPolyTime (tryTriples cap) S O :=
  findSome_poly (offer := fun (s : State) p => tryPorts cap (s,p))
    (Geometry.candidates_poly.comp candidates_poly) (tryPorts_poly cap)

def finishFixed (cap : Nat) (s : State) : Option Bool :=
  let t := JointSaturation.run cap s
  (ComponentRank.solveParts cap t (hull t.2)).orElse (fun _ => tryTriples cap t)

theorem finishFixed_exact {cap : Nat} {s : State} {b : Bool} (small : Small s.2)
    (out : finishFixed cap s = some b) : b = true ↔ Satisfiable s := by
  let t := JointSaturation.run cap s
  have width : Small t.2 := JointSaturation.run_width (cap := cap) small
  change (JointSaturation.solveFixed cap s).orElse (fun _ => tryTriples cap t) = some b at out
  exact orElse_sound (fun _ => JointSaturation.solveFixed_exact small)
    (fun _ h => (tryTriples_exact (s := t) width h).trans (JointSaturation.run_sat cap s)) out

theorem finishFixed_retains {cap : Nat} {s : State} {b : Bool}
    (old : JointSaturation.solveFixed cap s = some b) : finishFixed cap s = some b := by
  change (JointSaturation.solveFixed cap s).orElse (fun _ => tryTriples cap (JointSaturation.run cap s)) = some b
  rw [old]
  rfl

attribute [local irreducible] JointSaturation.run ComponentRank.solveParts tryTriples hull in
private theorem finishFixed_poly (cap : Nat) : ComputableInPolyTime (finishFixed cap) S O := by
  let decide := (ComponentRank.solveParts_poly cap).comp ((id' (encIn := S)).prod (hull_poly.comp (snd G F)))
  exact (orElse_poly decide (tryTriples_poly cap)).comp (JointSaturation.run_poly cap)

def decideResidual (cap : Nat) (s : State) : Option Bool :=
  let u := Saturation.run cap s
  ((ComponentRank.solveParts cap u (hull u.2)).orElse (fun _ => PairContraction.tryPairs cap u)).orElse
    (fun _ => finishFixed cap u)

theorem decideResidual_exact {cap : Nat} {s : State} {b : Bool} (small : Small s.2)
    (out : decideResidual cap s = some b) : b = true ↔ Satisfiable s := by
  let u := Saturation.run cap s
  have width : Small u.2 := Saturation.run_width (cap := cap) small
  change (PairContraction.decideResidual cap s).orElse (fun _ => finishFixed cap u) = some b at out
  exact orElse_sound (fun _ => PairContraction.decideResidual_exact small)
    (fun _ h => (finishFixed_exact (s := u) width h).trans (Saturation.run_sat cap s)) out

private theorem orElse_retains {head prior revised : Option Bool} {b : Bool}
    (holds : head.orElse (fun _ => prior) = some b)
    (retain : ∀ v,prior = some v → revised = some v) :
    head.orElse (fun _ => revised) = some b := by
  cases head with
  | none => exact retain b holds
  | some v => exact holds

theorem decideResidual_retains {cap : Nat} {s : State} {b : Bool}
    (old : JointSaturation.decideResidual cap s = some b) : decideResidual cap s = some b := by
  let u := Saturation.run cap s
  let earlier := PairContraction.decideResidual cap s
  change earlier.orElse (fun _ => JointSaturation.solveFixed cap u) = some b at old
  change earlier.orElse (fun _ => finishFixed cap u) = some b
  exact orElse_retains (head := earlier) (prior := JointSaturation.solveFixed cap u)
    (revised := finishFixed cap u) old (fun v h => finishFixed_retains (cap := cap) (s := u) (b := v) h)

attribute [local irreducible] Saturation.run ComponentRank.solveParts PairContraction.tryPairs finishFixed hull in
theorem decideResidual_poly (cap : Nat) : ComputableInPolyTime (decideResidual cap) S O := by
  let frame := (ComponentRank.solveParts_poly cap).comp ((id' (encIn := S)).prod (hull_poly.comp (snd G F)))
  let pairs := orElse_poly frame (PairContraction.tryPairs_poly cap)
  exact (orElse_poly pairs (finishFixed_poly cap)).comp (Saturation.run_poly cap)

def readClosed (cap : Nat) (s : State) : Option Bool :=
  let facts := hull s.2
  (SeparatorRank.decideGiven cap s facts).orElse (fun _ => decideResidual cap (ComponentRank.enriched s facts))

private theorem readClosed_exact {cap : Nat} {s : State} {b : Bool}
    (small : Small s.2) (scope : ∀ e ∈ s.1,e.vars ⊆ s.2.vars)
    (out : readClosed cap s = some b) : b = true ↔ Satisfiable s := by
  let facts := hull s.2
  let t := ComponentRank.enriched s facts
  change (SeparatorRank.decideGiven cap s facts).orElse (fun _ => decideResidual cap t) = some b at out
  have enrich : Satisfiable t ↔ Satisfiable s :=
    ComponentRank.enriched_sat (fun _ => AffineFrameConsequences.hull_holds small)
  exact orElse_sound (fun _ => SeparatorRank.decideGiven_exact small scope)
    (fun _ h => (decideResidual_exact (s := t) small h).trans enrich) out

attribute [local irreducible] SeparatorRank.decideGiven decideResidual hull in
private theorem readClosed_poly (cap : Nat) : ComputableInPolyTime (readClosed cap) S O := by
  let state := fst S G
  let facts := snd S G
  have enriched : ComputableInPolyTime (fun p : State × XORSAT.System => ComponentRank.enriched p.1 p.2)
      (encPair S G) S := by
    change ComputableInPolyTime (fun p : State × XORSAT.System => (p.1.1 ++ p.2,p.1.2)) (encPair S G) S
    exact (listAppend' state.fst' facts).prod state.snd'
  exact (orElse_poly (SeparatorRank.decideGiven_poly cap) ((decideResidual_poly cap).comp enriched)).comp
    (id'.prod (hull_poly.comp (snd G F)))

def solveMixed (cap : Nat) (s : State) : Option Bool :=
  if s.2.all AffineBinaryAbsorption.binary then readClosed cap (FrameClosure.closedState s) else none

theorem solveMixed_exact {cap : Nat} {s : State} {b : Bool} (out : solveMixed cap s = some b) :
    b = true ↔ Satisfiable s := by
  unfold solveMixed at out
  split at out
  · rename_i on
    have width : Small s.2 := fun r hr => of_decide_eq_true (List.all_eq_true.mp on r hr)
    exact (readClosed_exact (FrameClosure.closedState_width width)
      (FrameClosure.closedState_scope s) out).trans (FrameClosure.closedState_sat width)
  · contradiction

theorem solveMixed_retains {cap : Nat} {s : State} {b : Bool} (old : JointSaturation.solveMixed cap s = some b) :
    solveMixed cap s = some b := by
  unfold JointSaturation.solveMixed at old
  split at old
  · rename_i enabled
    unfold solveMixed
    rw [ite_eq_left enabled]
    let closed := FrameClosure.closedState s
    let facts := hull closed.2
    let t := ComponentRank.enriched closed facts
    let oldResult := SeparatorRank.decideGiven cap closed facts
    change oldResult.orElse (fun _ => JointSaturation.decideResidual cap t) = some b at old
    change oldResult.orElse (fun _ => decideResidual cap t) = some b
    exact orElse_retains (head := oldResult) (prior := JointSaturation.decideResidual cap t)
      (revised := decideResidual cap t) old (fun v h => decideResidual_retains (cap := cap) (s := t) (b := v) h)
  · contradiction

attribute [local irreducible] readClosed FrameClosure.closedState in
theorem solveMixed_poly (cap : Nat) : ComputableInPolyTime (solveMixed cap) S O :=
  ((computableInPolyTime_all_length_le 2).comp (snd G F)).ite
    ((readClosed_poly cap).comp FrameClosure.closedState_poly) (const none)

#print axioms prepare_poly
#print axioms tryTriples_poly
#print axioms solveMixed_exact
#print axioms solveMixed_retains
#print axioms solveMixed_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.SeparatorRank.TripleBatch
