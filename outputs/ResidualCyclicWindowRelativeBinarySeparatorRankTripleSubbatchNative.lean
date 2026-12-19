import ResidualCyclicWindowRelativeBinarySeparatorRankTripleSubbatch

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.SeparatorRank.TripleSubbatch

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open FrameClosure (Small)
open BinaryTorsoPath.Mixed (orElse_sound orElse_poly)
open AffineFrameConsequences (hull hull_poly)
open TernaryMixedRelation (Point encPoint encTable Table)
open TripleBatch (Group Ports Request Assembly build)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

attribute [local irreducible] ComputableInPolyTime
set_option maxRecDepth 15000
set_option maxHeartbeats 1500000

private abbrev G := XORSAT.encoding
private abbrev F := encCNF
private abbrev S := encPair G F
private abbrev N := encNat
private abbrev Ns := encList N
private abbrev B := encBool
private abbrev O := encOption B
private abbrev P := encPair N (encPair N N)
private abbrev Q := encPair S P
private abbrev V := encPair encTable encTable
private abbrev D := encPair Ns V
private abbrev Ds := encList D
private abbrev A := encPair Ds S
private abbrev OA := encOption A
private abbrev W := encPair P Ds
private abbrev U := encPair encTable D

private theorem fits_poly :
    ComputableInPolyTime (fun p : Table × Group => fits p.1 p.2) U B := by
  let point := snd U encPoint
  let vote := (fst U encPoint).snd'.snd'
  let allowed := contains vote.fst' point
  let forbidden := contains vote.snd' point
  exact allWithInput
    (test := fun (q : Table × Group) b => q.2.2.1.contains b && !(q.2.2.2.contains b))
    (fst encTable D) (bool_and' allowed (bool_not.comp forbidden))

attribute [local irreducible] fits in
theorem compatible_poly :
    ComputableInPolyTime (fun p : List Group × Table => compatible p.1 p.2) (encPair Ds encTable) Ds := by
  let key := encPair Ds encTable
  let one := fits_poly.comp ((fst key D).snd'.prod (snd key D))
  exact filterWithInput (test := fun (p : List Group × Table) g => fits p.2 g) (fst Ds encTable) one

attribute [local irreducible] compatible build in
private theorem candidate_poly :
    ComputableInPolyTime (fun x : (Ports × List Group) × Table => candidate x.1.1 x.1.2 x.2)
      (encPair W encTable) OA := by
  let outer := fst W encTable
  let selection := compatible_poly.comp (outer.snd'.prod (snd W encTable))
  exact TripleBatch.build_poly.comp (outer.fst'.prod selection)

private theorem score_poly : ComputableInPolyTime score OA encUnary := by
  have erased_poly : ComputableInPolyTime TripleBatch.erased Ds Ns := (flatten N).comp (map (fst Ns V))
  let size := (length_list N).comp (erased_poly.comp (snd OA A).fst')
  exact optionElimWithInput (body := fun (_ : Option Assembly) (out : Assembly) => (TripleBatch.erased out.1).length)
    id' (const 0) size

attribute [local irreducible] score in
private theorem prefer_poly :
    ComputableInPolyTime (fun p : Option Assembly × Option Assembly => prefer p.1 p.2) (encPair OA OA) OA := by
  let first := fst OA OA
  let second := snd OA OA
  let bigger := unary_lt' (score_poly.comp first) (score_poly.comp second)
  have choose := (bool_or' bigger (bool_not.comp (optionIsSome first))).ite second first
  exact choose.of_enc_eq (fun ⟨a,b⟩ => by cases a <;> rfl)

attribute [local irreducible] candidate prefer in
theorem best_poly :
    ComputableInPolyTime (fun p : Ports × List Group => best p.1 p.2) W OA := by
  let input := fst (encPair W OA) encTable
  let current := input.snd'
  let offer := candidate_poly.comp (input.fst'.prod (snd (encPair W OA) encTable))
  let move := prefer_poly.comp (current.prod offer)
  have pool := mapWithInput (f := fun (q : Ports × List Group) t => candidate q.1 q.2 t)
    (const (encOut := encList encTable) tables) candidate_poly
  exact foldlWith_of_bounded_growth (encIn := W) (encA := encTable)
    (step := fun (q : Ports × List Group) (acc : Option Assembly) (t : Table) =>
      prefer acc (candidate q.1 q.2 t))
    (id' (encIn := W)) (const (encOut := encList encTable) tables) (const (encOut := OA) none) move
    pool.polyBounded_length (by
      intro q acc t used
      have small := length_le_encList_of_mem OA
        (List.mem_map_of_mem (f := fun t => candidate q.1 q.2 t) used)
      unfold prefer
      split
      · exact small.trans (Nat.le_add_left _ _)
      · exact Nat.le_add_right _ _)

attribute [local irreducible] build TripleBatch.completeGroup in
theorem fromReports_poly :
    ComputableInPolyTime (fun p : Ports × List Group => fromReports p.1 p.2) W OA := by
  let fromComplete := TripleBatch.build_poly.comp
    ((fst P Ds).prod ((filter TripleBatch.completeGroup_poly).comp (snd P Ds)))
  let keep := (optionSome A).comp (snd W A)
  have ready := optionElimWithInput (body := fun (_ : Ports × List Group) a => some a)
    TripleBatch.build_poly fromComplete keep
  apply ready.of_enc_eq
  rintro ⟨p,gs⟩
  unfold fromReports
  cases build p gs <;> rfl

attribute [local irreducible] JointSaturation.solveFixed TripleBatch.replace in
theorem solveAssembly_poly (cap : Nat) :
    ComputableInPolyTime (fun p : State × Option Assembly => solveAssembly cap p.1 p.2) (encPair S OA) O := by
  let arg := fst (encPair S OA) A
  let data := snd (encPair S OA) A
  let replacement := TripleBatch.replace_poly.comp (arg.fst'.prod data)
  have ready := optionElimWithInput (body := fun (p : State × Option Assembly) a =>
    JointSaturation.solveFixed cap (TripleBatch.replace p.1 a))
    (snd S OA) (const none) ((TripleBatch.postBatch_poly cap).comp replacement)
  exact ready.of_enc_eq (fun ⟨s,a⟩ => by cases a <;> rfl)

attribute [local irreducible] TripleBatch.reports fromReports best solveAssembly in
theorem tryPorts_poly (cap : Nat) : ComputableInPolyTime (tryPorts cap) Q O := by
  let q := fst Q Ds
  let report := snd Q Ds
  let input := q.snd'.prod report
  let original := (solveAssembly_poly cap).comp (q.fst'.prod (fromReports_poly.comp input))
  let retry := (solveAssembly_poly cap).comp (q.fst'.prod (best_poly.comp input))
  exact (orElse_poly original retry).comp (id'.prod (TripleBatch.reports_poly cap))

attribute [local irreducible] tryPorts candidates in
theorem tryTriples_poly (cap : Nat) : ComputableInPolyTime (tryTriples cap) S O :=
  findSome_poly (offer := fun (s : State) p => tryPorts cap (s,p))
    (TripleBatch.Geometry.candidates_poly.comp candidates_poly) (tryPorts_poly cap)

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

private theorem orElse_retains {head prior revised : Option Bool} {b : Bool}
    (holds : head.orElse (fun _ => prior) = some b)
    (retain : ∀ v,prior = some v → revised = some v) :
    head.orElse (fun _ => revised) = some b := by
  cases head with
  | none => exact retain b holds
  | some v => exact holds

theorem finishFixed_retains {cap : Nat} {s : State} {b : Bool} (small : Small s.2)
    (old : TripleBatch.finishFixed cap s = some b) : finishFixed cap s = some b := by
  let t := JointSaturation.run cap s
  have width : Small t.2 := JointSaturation.run_width (cap := cap) small
  let earlier := JointSaturation.solveFixed cap s
  change earlier.orElse (fun _ => TripleBatch.tryTriples cap t) = some b at old
  change earlier.orElse (fun _ => tryTriples cap t) = some b
  exact orElse_retains (head := earlier) (prior := TripleBatch.tryTriples cap t)
    (revised := tryTriples cap t) old (fun v h => tryTriples_retains (cap := cap) (s := t) (b := v) width h)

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

theorem decideResidual_retains {cap : Nat} {s : State} {b : Bool} (small : Small s.2)
    (old : TripleBatch.decideResidual cap s = some b) : decideResidual cap s = some b := by
  let u := Saturation.run cap s
  let earlier := PairContraction.decideResidual cap s
  have width : Small u.2 := Saturation.run_width (cap := cap) small
  change earlier.orElse (fun _ => TripleBatch.finishFixed cap u) = some b at old
  change earlier.orElse (fun _ => finishFixed cap u) = some b
  exact orElse_retains (head := earlier) (prior := TripleBatch.finishFixed cap u)
    (revised := finishFixed cap u) old (fun v h => finishFixed_retains (cap := cap) (s := u) (b := v) width h)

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

theorem solveMixed_retains {cap : Nat} {s : State} {b : Bool} (old : TripleBatch.solveMixed cap s = some b) :
    solveMixed cap s = some b := by
  unfold TripleBatch.solveMixed at old
  split at old
  · rename_i enabled
    unfold solveMixed
    rw [ite_eq_left enabled]
    let closed := FrameClosure.closedState s
    let facts := hull closed.2
    let t := ComponentRank.enriched closed facts
    let oldResult := SeparatorRank.decideGiven cap closed facts
    have small : Small s.2 := fun r hr => of_decide_eq_true (List.all_eq_true.mp enabled r hr)
    have width : Small t.2 := FrameClosure.closedState_width small
    change oldResult.orElse (fun _ => TripleBatch.decideResidual cap t) = some b at old
    change oldResult.orElse (fun _ => decideResidual cap t) = some b
    exact orElse_retains (head := oldResult) (prior := TripleBatch.decideResidual cap t)
      (revised := decideResidual cap t) old (fun v h => decideResidual_retains (cap := cap) (s := t) (b := v) width h)
  · contradiction

attribute [local irreducible] readClosed FrameClosure.closedState in
theorem solveMixed_poly (cap : Nat) : ComputableInPolyTime (solveMixed cap) S O :=
  ((computableInPolyTime_all_length_le 2).comp (snd G F)).ite
    ((readClosed_poly cap).comp FrameClosure.closedState_poly) (const none)

#print axioms best_poly
#print axioms tryTriples_poly
#print axioms solveMixed_exact
#print axioms solveMixed_retains
#print axioms solveMixed_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.SeparatorRank.TripleSubbatch
