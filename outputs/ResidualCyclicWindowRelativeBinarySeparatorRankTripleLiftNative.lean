import ResidualCyclicWindowRelativeBinarySeparatorRankTripleLift
import ResidualCyclicWindowRelativeBinarySeparatorRankTripleSubbatchNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.SeparatorRank.TripleLift

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open FrameClosure (Small)
open TernaryMixedRelation (encPoint encTable)
open TripleBatch (Group Ports Request Assembly erased)
open BinaryTorsoPath.Mixed (orElse_poly orElse_sound)
open AffineFrameConsequences (hull hull_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

attribute [local irreducible] ComputableInPolyTime
set_option maxRecDepth 16000
set_option maxHeartbeats 3900000

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev S := encPair XORSAT.encoding encCNF
private abbrev O := encOption B
private abbrev P := encPair N (encPair N N)
private abbrev Q := encPair S P
private abbrev V := encPair encTable encTable
private abbrev D := encPair Ns V
private abbrev Ds := encList D
private abbrev C := Compiler.encNaming
private abbrev W := encPair P Ds
private abbrev A := encPair Ds S
private abbrev U := encPair Ds (encPair encUnary S)
private abbrev J := encOption U

theorem chooseNames_poly :
    ComputableInPolyTime (fun q : Ports × List Nat => chooseNames q.1 q.2)
      (encPair P Ns) (encOption C) := by
  let ns := snd P Ns
  let enough := unary_le' (const (encOut := encUnary) 3) ((length_list N).comp ns)
  let left := listGetDWithInput ns (const (encOut := encUnary) 0) 0
  let right := listGetDWithInput ns (const (encOut := encUnary) 1) 0
  let machine := enough.ite ((optionSome C).comp ((fst P Ns).prod (left.prod right))) (const none)
  exact machine.of_enc_eq (fun q => by simp [chooseNames])

attribute [local irreducible] TripleBatch.joined TripleBatch.Encoding.complete TripleBatch.Encoding.admitted
  chooseNames Compiler.compile in
theorem assemble_poly :
    ComputableInPolyTime (fun q : Ports × List Group => assemble q.1 q.2) W J := by
  let groups := snd P Ds
  let erased_poly : ComputableInPolyTime erased Ds Ns := (flatten N).comp (map (fst Ns V))
  let names := (AutarkyProfile.dedup_poly N).comp (erased_poly.comp groups)
  let report := TripleBatch.joined_poly.comp groups
  let admit := TripleBatch.Encoding.admitted_poly.comp report
  let pick := chooseNames_poly.comp ((fst P Ds).prod names)
  let ctx := fst W C
  let layout := (Compiler.compile_poly).comp ((snd W C).prod (admit.comp ctx))
  let prepared := optionMapWithInput
    (f := fun (q : Ports × List Group) w => (q.2,Compiler.compile w (TripleBatch.Encoding.admitted (TripleBatch.joined q.2))))
    pick (ctx.snd'.prod layout)
  exact (TripleBatch.Encoding.complete_poly.comp report).ite prepared (const none)

theorem runPrepared_poly (cap : Nat) :
    ComputableInPolyTime (fun q : State × Option Prepared =>
      q.2.bind fun p => JointSaturation.solveFixed cap (TripleBatch.replace q.1 (assembly p)))
      (encPair S J) O := by
  let ctx := fst (encPair S J) U
  let p := snd (encPair S J) U
  let assem : ComputableInPolyTime (fun d : (State × Option Prepared) × Prepared => assembly d.2)
      (encPair (encPair S J) U) A := p.fst'.prod p.snd'.snd'
  let replace := TripleBatch.replace_poly.comp (ctx.fst'.prod assem)
  let ready := optionElimWithInput (body := fun (q : State × Option Prepared) p =>
    JointSaturation.solveFixed cap (TripleBatch.replace q.1 (assembly p)))
    (snd S J) (const none) ((TripleBatch.postBatch_poly cap).comp replace)
  exact ready.of_enc_eq (fun ⟨s,a⟩ => by cases a <;> rfl)

attribute [local irreducible] TripleSubbatch.fromReports TripleSubbatch.best
  TripleSubbatch.solveAssembly assemble in
theorem tryFromReports_poly (cap : Nat) :
    ComputableInPolyTime (fun q : Request × List Group => tryFromReports cap q.1 q.2) (encPair Q Ds) O := by
  let q := fst Q Ds
  let report := snd Q Ds
  let input := q.snd'.prod report
  let original := (TripleSubbatch.solveAssembly_poly cap).comp (q.fst'.prod (TripleSubbatch.fromReports_poly.comp input))
  let retry := (TripleSubbatch.solveAssembly_poly cap).comp (q.fst'.prod (TripleSubbatch.best_poly.comp input))
  let lift := (runPrepared_poly cap).comp (q.fst'.prod (assemble_poly.comp input))
  exact orElse_poly original (orElse_poly retry lift)

attribute [local irreducible] TripleBatch.reports tryFromReports in
theorem tryPortsShared_poly (cap : Nat) : ComputableInPolyTime (tryPortsShared cap) Q O :=
  (tryFromReports_poly cap).comp (id'.prod (TripleBatch.reports_poly cap))

attribute [local irreducible] tryPortsShared candidates in
theorem tryTriplesShared_poly (cap : Nat) : ComputableInPolyTime (tryTriplesShared cap) S O :=
  findSome_poly (offer := fun (s : State) p => tryPortsShared cap (s,p))
    (TripleBatch.Geometry.candidates_poly.comp candidates_poly) (tryPortsShared_poly cap)

private theorem retains_orElse {a old new : Option Bool} {b : Bool}
    (out : a.orElse (fun _ => old) = some b) (retain : old = some b → new = some b) :
    a.orElse (fun _ => new) = some b := by
  cases a with
  | none => exact retain out
  | some c => exact out

def finishFixed (cap : Nat) (s : State) : Option Bool :=
  let t := JointSaturation.run cap s
  (ComponentRank.solveParts cap t (hull t.2)).orElse (fun _ => tryTriplesShared cap t)

private theorem finishFixed_exact {cap : Nat} {s : State} {b : Bool} (small : Small s.2)
    (out : finishFixed cap s = some b) : b = true ↔ Satisfiable s := by
  let t := JointSaturation.run cap s
  have width : Small t.2 := JointSaturation.run_width (cap := cap) small
  change (JointSaturation.solveFixed cap s).orElse (fun _ => tryTriplesShared cap t) = some b at out
  exact orElse_sound (fun _ => JointSaturation.solveFixed_exact small)
    (fun _ h => (tryTriplesShared_exact (s := t) width h).trans (JointSaturation.run_sat cap s)) out

private theorem finishFixed_retains {cap : Nat} {s : State} {b : Bool} (small : Small s.2)
    (old : TripleSubbatch.finishFixed cap s = some b) : finishFixed cap s = some b := by
  let t := JointSaturation.run cap s
  have width : Small t.2 := JointSaturation.run_width (cap := cap) small
  change (JointSaturation.solveFixed cap s).orElse (fun _ => TripleSubbatch.tryTriples cap t) = some b at old
  change (JointSaturation.solveFixed cap s).orElse (fun _ => tryTriplesShared cap t) = some b
  exact retains_orElse old (fun h => tryTriplesShared_retains (s := t) width h)

attribute [local irreducible] JointSaturation.run ComponentRank.solveParts tryTriplesShared hull in
private theorem finishFixed_poly (cap : Nat) : ComputableInPolyTime (finishFixed cap) S O := by
  let head := (ComponentRank.solveParts_poly cap).comp ((id' (encIn := S)).prod (hull_poly.comp (snd XORSAT.encoding encCNF)))
  exact (orElse_poly head (tryTriplesShared_poly cap)).comp (JointSaturation.run_poly cap)

def decideResidual (cap : Nat) (s : State) : Option Bool :=
  let u := Saturation.run cap s
  ((ComponentRank.solveParts cap u (hull u.2)).orElse (fun _ => PairContraction.tryPairs cap u)).orElse
    (fun _ => finishFixed cap u)

private theorem decideResidual_exact {cap : Nat} {s : State} {b : Bool} (small : Small s.2)
    (out : decideResidual cap s = some b) : b = true ↔ Satisfiable s := by
  let u := Saturation.run cap s
  have width : Small u.2 := Saturation.run_width (cap := cap) small
  change (PairContraction.decideResidual cap s).orElse (fun _ => finishFixed cap u) = some b at out
  exact orElse_sound (fun _ => PairContraction.decideResidual_exact small)
    (fun _ h => (finishFixed_exact (s := u) width h).trans (Saturation.run_sat cap s)) out

private theorem decideResidual_retains {cap : Nat} {s : State} {b : Bool} (small : Small s.2)
    (old : TripleSubbatch.decideResidual cap s = some b) : decideResidual cap s = some b := by
  let u := Saturation.run cap s
  have width : Small u.2 := Saturation.run_width (cap := cap) small
  change (PairContraction.decideResidual cap s).orElse (fun _ => TripleSubbatch.finishFixed cap u) = some b at old
  change (PairContraction.decideResidual cap s).orElse (fun _ => finishFixed cap u) = some b
  exact retains_orElse old (fun h => finishFixed_retains (s := u) width h)

attribute [local irreducible] Saturation.run ComponentRank.solveParts PairContraction.tryPairs finishFixed hull in
private theorem decideResidual_poly (cap : Nat) : ComputableInPolyTime (decideResidual cap) S O := by
  let head := (ComponentRank.solveParts_poly cap).comp ((id' (encIn := S)).prod (hull_poly.comp (snd XORSAT.encoding encCNF)))
  exact (orElse_poly (orElse_poly head (PairContraction.tryPairs_poly cap)) (finishFixed_poly cap)).comp
    (Saturation.run_poly cap)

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
  let g := XORSAT.encoding
  let state := fst S g
  let facts := snd S g
  have enriched : ComputableInPolyTime (fun p : State × XORSAT.System => ComponentRank.enriched p.1 p.2)
      (encPair S g) S := by
    change ComputableInPolyTime (fun p : State × XORSAT.System => (p.1.1 ++ p.2,p.1.2)) (encPair S g) S
    exact (listAppend' state.fst' facts).prod state.snd'
  exact (orElse_poly (SeparatorRank.decideGiven_poly cap) ((decideResidual_poly cap).comp enriched)).comp
    (id'.prod (hull_poly.comp (snd g encCNF)))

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

theorem solveMixed_retains {cap : Nat} {s : State} {b : Bool} (old : TripleSubbatch.solveMixed cap s = some b) :
    solveMixed cap s = some b := by
  unfold TripleSubbatch.solveMixed at old
  split at old
  · rename_i enabled
    unfold solveMixed
    rw [ite_eq_left enabled]
    let t := FrameClosure.closedState s
    let facts := hull t.2
    let enriched := ComponentRank.enriched t facts
    have small : Small s.2 := fun r hr => of_decide_eq_true (List.all_eq_true.mp enabled r hr)
    have width : Small t.2 := FrameClosure.closedState_width small
    change (SeparatorRank.decideGiven cap t facts).orElse (fun _ =>
      TripleSubbatch.decideResidual cap enriched) = some b at old
    change (SeparatorRank.decideGiven cap t facts).orElse (fun _ =>
      decideResidual cap enriched) = some b
    exact retains_orElse old (fun h => decideResidual_retains (s := enriched) width h)
  · contradiction

attribute [local irreducible] readClosed FrameClosure.closedState in
theorem solveMixed_poly (cap : Nat) : ComputableInPolyTime (solveMixed cap) S O :=
  ((computableInPolyTime_all_length_le 2).comp (snd XORSAT.encoding encCNF)).ite
    ((readClosed_poly cap).comp FrameClosure.closedState_poly) (const none)

#print axioms assemble_poly
#print axioms tryPortsShared_poly
#print axioms tryTriplesShared_poly
#print axioms solveMixed_exact
#print axioms solveMixed_retains
#print axioms solveMixed_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.SeparatorRank.TripleLift
