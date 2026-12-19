import ResidualCyclicWindowRelativeBinaryConditionalPeriodSolve
import ResidualProbeSharedSeedPairCoverEliminateBlockOrderNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineAbsorption (State)
open SeparatorRank (candidates candidates_poly)
open AffineTriangularPivots (pivots_poly)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.PinSummary.ExteriorScope

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev PairScope := encPair N N
private abbrev Bits := encPair B B
private abbrev TableCode := encPair Bits Bits
private abbrev E := encPair PairScope TableCode
private abbrev OracleCode := GuardImplicationTable.encOracle
private abbrev CacheCode := encPair OracleCode (encList E)
private abbrev F := encCNF
private abbrev G := XORSAT.encoding
private abbrev S := encPair G F
private abbrev O := encOption B

set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
attribute [local irreducible] ComputableInPolyTime

theorem clip_poly : ComputableInPolyTime
    (fun q : (GuardImplicationTable.Oracle × Phase) × (PairFrame.Scope × PairFrame.Table) =>
      clip q.1.1 q.1.2 q.2.1 q.2.2) (encPair (encPair OracleCode L) E) TableCode := by
  let job := fst (encPair OracleCode L) E
  let entry := snd (encPair OracleCode L) E
  let self := ProjectedPins.Shared.compatible_poly.comp (job.fst'.prod (job.snd'.prod job.snd'))
  let left (b : Bool) := ProjectedPins.Shared.compatible_poly.comp
    (job.fst'.prod (job.snd'.prod (entry.fst'.fst'.prod (const (encOut := B) b))))
  let right (b : Bool) := ProjectedPins.Shared.compatible_poly.comp
    (job.fst'.prod (job.snd'.prod (entry.fst'.snd'.prod (const (encOut := B) b))))
  let mask (a b : Bool) := bool_and' self (bool_and' (left a) (right b))
  let t := entry.snd'
  unfold clip
  exact ((bool_and' t.fst'.fst' (mask false false)).prod (bool_and' t.fst'.snd' (mask false true))).prod
    ((bool_and' t.snd'.fst' (mask true false)).prod (bool_and' t.snd'.snd' (mask true true)))

attribute [local irreducible] PairFrame.scopes PairFrame.table GuardImplicationTable.build in
theorem cache_poly : ComputableInPolyTime cache F CacheCode := by
  let c := encPair F OracleCode
  let frame := snd F OracleCode
  let scope := snd c PairScope
  let lookup := PairFrame.table_poly.comp ((fst c PairScope).snd'.prod scope)
  let entries := mapWithInput (f := fun (q : CNF Nat × GuardImplicationTable.Oracle) s =>
    (s,PairFrame.table q.2 s)) (PairFrame.scopes_poly.comp (fst F OracleCode)) (scope.prod lookup)
  unfold cache
  exact (frame.prod entries).comp (id'.prod GuardImplicationTable.build_poly)

attribute [local irreducible] PairFrame.rowsAt clip in
theorem directions_poly : ComputableInPolyTime (fun q : Cache × Phase => directions q.1 q.2)
    (encPair CacheCode L) G := by
  let c := encPair CacheCode L
  let job := fst c E
  let entry := snd c E
  let read := clip_poly.comp ((job.fst'.fst'.prod job.snd').prod entry)
  let rows : ComputableInPolyTime
      (fun q : (Cache × Phase) × (PairFrame.Scope × PairFrame.Table) =>
        PairFrame.rowsAt q.2.1 (clip q.1.1.1 q.1.2 q.2.1 q.2.2)) (encPair c E)
        (encList PhaseJoin.AffineRows.encEqn) :=
    PairFrame.rowsAt_poly.comp (entry.fst'.prod read)
  let allRows := flatMapWithInput
    (f := fun (q : Cache × Phase) e => PairFrame.rowsAt e.1 (clip q.1.1 q.2 e.1 e.2))
    (fst CacheCode L).snd' rows
  let pin := cons' (snd CacheCode L).fst' (const (encOut := encList N) [])
  let make : ComputableInPolyTime
      (fun p : List Nat × Bool => (⟨p.1,p.2⟩ : AffineEquation Nat))
      (encPair (encList N) B) PhaseJoin.AffineRows.encEqn := by fun_prop
  unfold directions
  exact cons' (make.comp (pin.prod (const (encOut := B) false))) allRows

attribute [local irreducible] directions candidates AffineTriangularPivots.pivots
  SemanticSection.Periods.Repair.relax SemanticSection.ground Grounding.rewrite in
theorem phaseState_poly : ComputableInPolyTime (fun q : State × (Cache × Phase) => phaseState q.1 q.2.1 q.2.2)
    (encPair S (encPair CacheCode L)) S := by
  let job := encPair CacheCode L
  let s := fst S (encPair G L)
  let task := snd S (encPair G L)
  let d := task.fst'
  let pin := cons' task.snd' (const (encOut := encList L) [])
  let rows := SemanticSection.Periods.Repair.relax_poly.comp (s.fst'.prod d)
  let fixed := Grounding.rewrite_poly.comp ((rows.prod s.snd').prod pin)
  let anchors := pivots_poly.comp (d.prod (candidates_poly.comp s))
  let process := SemanticSection.ground_poly.comp (fixed.prod anchors)
  unfold phaseState
  exact process.comp ((fst S job).prod ((directions_poly.comp (snd S job)).prod (snd S job).snd'))

attribute [local irreducible] ProjectedPins.Shared.compatible in
private theorem singleton_poly : ComputableInPolyTime
    (fun q : GuardImplicationTable.Oracle × Phase => ProjectedPins.Shared.check q.1 [q.2])
    (encPair OracleCode L) B := by
  let o := fst OracleCode L
  let p := snd OracleCode L
  let same := ProjectedPins.Shared.compatible_poly.comp (o.prod (p.prod p))
  exact (bool_and' (bool_not.comp o.fst') same).of_enc_eq
    (fun _ => by simp [Function.comp_apply,ProjectedPins.Shared.check])

attribute [local irreducible] phaseState SemanticSection.solveSection ProjectedPins.Shared.check in
theorem tryPhase_poly (cap : Nat) : ComputableInPolyTime
    (fun q : State × (Cache × Phase) => tryPhase cap q.1 q.2.1 q.2.2)
    (encPair S (encPair CacheCode L)) O := by
  let p := snd S (encPair CacheCode L)
  let live := singleton_poly.comp (p.fst'.fst'.prod p.snd')
  unfold tryPhase
  exact live.ite' ((SemanticSection.solveSection_poly cap).comp phaseState_poly) (const (some false))

private theorem join_poly : ComputableInPolyTime (fun q : Option Bool × Option Bool => join q.1 q.2)
    (encPair O O) O := by
  exact ComputableInPolyTime.of_finite _

attribute [local irreducible] tryPhase join in
theorem tryPivot_poly (cap : Nat) : ComputableInPolyTime
    (fun q : (State × Cache) × Nat => tryPivot cap q.1.1 q.1.2 q.2)
    (encPair (encPair S CacheCode) N) O := by
  let job := fst (encPair S CacheCode) N
  let pivot := snd (encPair S CacheCode) N
  let run (b : Bool) := (tryPhase_poly cap).comp (job.fst'.prod (job.snd'.prod
    (pivot.prod (const (encOut := B) b))))
  unfold tryPivot
  exact join_poly.comp ((run false).prod (run true))

attribute [local irreducible] candidates cache tryPivot in
theorem scan_poly (cap : Nat) : ComputableInPolyTime (scan cap) S O := by
  let run := CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks.findSome_poly
    (encA := N) (encC := encPair S CacheCode) (encO := B)
    (xs := fun q : State × Cache => candidates q.1)
    (offer := fun q v => tryPivot cap q.1 q.2 v)
    (candidates_poly.comp (fst S CacheCode)) (tryPivot_poly cap)
  unfold scan
  exact run.comp (id'.prod (cache_poly.comp (snd G F)))

attribute [local irreducible] scan in
theorem attempt_poly (cap : Nat) : ComputableInPolyTime (attempt cap) S O := by
  unfold attempt
  exact ((computableInPolyTime_all_length_le 2).comp (snd G F)).ite
    (scan_poly cap) (const none)

attribute [local irreducible] SemanticSection.solveMixed attempt in
theorem solveMixed_poly (cap : Nat) : ComputableInPolyTime (solveMixed cap) S O :=
  BinaryTorsoPath.Mixed.orElse_poly (SemanticSection.solveMixed_poly cap) (attempt_poly cap)

#print axioms cache_poly
#print axioms directions_poly
#print axioms phaseState_poly
#print axioms solveMixed_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod
