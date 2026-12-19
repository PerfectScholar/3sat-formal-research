import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensus
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankNetworkNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SourceBackdoor (Names)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.ProjectionWidth.RelativeBorder
open CanonicalResidual.SemanticSupport

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev Ns := encList N
private abbrev P := encList R
private abbrev Rep := encPair Ns (encPair P P)
private abbrev Reps := encList Rep
private abbrev BatchEnc := encPair C Reps
private abbrev O := encOption B
private abbrev S := encPair XORSAT.encoding C

set_option maxHeartbeats 1600000

private theorem condition_poly : ComputableInPolyTime (fun p : CNF Nat × Pins => condition p.1 p.2)
    (encPair C R) C := by
  have unit : ComputableInPolyTime (fun l : Literal Nat => [l]) L R := cons' id' (const [])
  exact listAppend' (fst C R) ((map unit).comp (snd C R))

private theorem common_poly : ComputableInPolyTime common P R := by
  let head := headD (encA := R) (encL := P) ([] : Pins)
  let input := fst (encPair P L) R
  let row := snd (encPair P L) R
  let body := allWithInput (test := fun (p : Phases × Literal Nat) r => r.contains p.2)
    (fst P L) (contains row input.snd')
  exact filterWithInput (test := fun (p : Phases) l => p.all fun r => r.contains l) head body

attribute [local irreducible] ComputableInPolyTime encPair encList in
private theorem report_forced_poly :
    ComputableInPolyTime (fun p : CNF Nat × Report => reportForced p.1 p.2) (encPair C Rep) R := by
  have each : ComputableInPolyTime
      (fun p : (CNF Nat × Report) × Pins => ForcedBatch.forced (condition p.1.1 p.2))
      (encPair (encPair C Rep) R) R :=
    ForcedBatch.forced_poly.comp (condition_poly.comp ((fst (encPair C Rep) R).fst'.prod (snd (encPair C Rep) R)))
  exact common_poly.comp (mapWithInput (f := fun (p : CNF Nat × Report) r => ForcedBatch.forced (condition p.1 r))
    (snd C Rep).snd'.snd' each)

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem learn_poly : ComputableInPolyTime learn BatchEnc R := by
  have base : ComputableInPolyTime (fun p : Batch => ForcedBatch.forced p.1) BatchEnc R :=
    ForcedBatch.forced_poly.comp (fst C Reps)
  have input : ComputableInPolyTime (fun p : Batch × Report => (p.1.1,p.2))
      (encPair BatchEnc Rep) (encPair C Rep) :=
    (fst BatchEnc Rep).fst'.prod (snd BatchEnc Rep)
  have each : ComputableInPolyTime (fun p : Batch × Report => reportForced p.1.1 p.2)
      (encPair BatchEnc Rep) R :=
    (report_forced_poly.comp input).of_enc_eq (fun _ => rfl)
  have rest : ComputableInPolyTime (fun p : Batch => p.2.flatMap (reportForced p.1)) BatchEnc R :=
    flatMapWithInput (f := fun (p : Batch) r => reportForced p.1 r) (snd C Reps) each
  exact (listAppend' base rest).of_enc_eq (fun _ => rfl)

private theorem keep_poly : ComputableInPolyTime (fun p : Names × Pins => keep p.1 p.2) (encPair Ns R) R := by
  let input := fst (encPair Ns R) L
  let atom := snd (encPair Ns R) L
  exact filterWithInput (test := fun (p : Names × Pins) l => !p.1.contains l.1) (snd Ns R)
    (bool_not.comp (contains input.fst' atom.fst'))

attribute [local irreducible] ComputableInPolyTime encPair encList in
private theorem trimmed_poly :
    ComputableInPolyTime (fun p : (CNF Nat × Names) × Report => trimmed p.1.1 p.1.2 p.2)
      (encPair (encPair C Ns) Rep) Rep := by
  let T := encPair (encPair C Ns) Rep
  let parents := fst (encPair C Ns) Rep
  let report := snd (encPair C Ns) Rep
  have names : ComputableInPolyTime (fun p : (CNF Nat × Names) × Report =>
      p.2.1.filter (fun v => !p.1.2.contains v)) T Ns :=
    filterWithInput (test := fun (p : (CNF Nat × Names) × Report) v => !p.1.2.contains v)
      report.fst' (bool_not.comp (contains (fst T N).fst'.snd' (snd T N)))
  have surviving : ComputableInPolyTime (fun p : (CNF Nat × Names) × Report =>
      p.2.2.1.filter (ProjectedPins.viable p.1.1)) T P :=
    filterWithInput (test := fun (p : (CNF Nat × Names) × Report) pins => ProjectedPins.viable p.1.1 pins)
      report.snd'.fst' (ProjectedPins.viable_poly.comp ((fst T R).fst'.fst'.prod (snd T R)))
  let prior := fst T P
  let alive := snd T P
  let ctx := encPair T P
  have yes : ComputableInPolyTime (fun p : ((CNF Nat × Names) × Report) × Phases =>
      p.2.filter (p.1.2.2.2.contains)) ctx P :=
    filterWithInput (test := fun (p : ((CNF Nat × Names) × Report) × Phases) r => p.1.2.2.2.contains r)
      alive (contains (fst ctx R).fst'.snd'.snd'.snd' (snd ctx R))
  have drop : ComputableInPolyTime (fun p : Names × Phases => p.2.map (keep p.1))
      (encPair Ns P) P :=
    mapWithInput (f := fun (p : Names × Phases) r => keep p.1 r) (snd Ns P)
      (keep_poly.comp ((fst (encPair Ns P) R).fst'.prod (snd (encPair Ns P) R)))
  let fixed := parents.snd'.comp prior
  have emit : ComputableInPolyTime (fun p : ((CNF Nat × Names) × Report) × Phases =>
      (p.1.2.1.filter (fun v => !p.1.1.2.contains v), p.2.map (keep p.1.1.2),
        (p.2.filter (p.1.2.2.2.contains)).map (keep p.1.1.2))) ctx Rep :=
    (names.comp prior).prod ((drop.comp (fixed.prod alive)).prod (drop.comp (fixed.prod yes)))
  exact emit.comp (id'.prod surviving)

theorem condition_polytime : ComputableInPolyTime (fun p : CNF Nat × Pins => condition p.1 p.2)
    (encPair C R) C := condition_poly

theorem trimmed_polytime : ComputableInPolyTime (fun p : (CNF Nat × Names) × Report => trimmed p.1.1 p.1.2 p.2)
    (encPair (encPair C Ns) Rep) Rep := trimmed_poly

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem restrict_poly : ComputableInPolyTime (fun p : Batch × Pins => restrict p.1 p.2)
    (encPair BatchEnc R) BatchEnc := by
  let A := encPair BatchEnc R
  let X := encPair C Ns
  let batch := fst BatchEnc R
  let exterior := batch.fst'
  let fixed := snd BatchEnc R
  let args := exterior.prod fixed
  have shared : ComputableInPolyTime (fun p : Batch × Pins => (condition p.1.1 p.2,p.2.map Prod.fst)) A X :=
    (condition_poly.comp args).prod ((map (fst N B)).comp fixed)
  let newBase := FloodClosure.restrictList_poly.comp args
  let pack := shared.prod batch.snd'
  have table : ComputableInPolyTime (fun p : (CNF Nat × Names) × List Report =>
      p.2.map (trimmed p.1.1 p.1.2)) (encPair X Reps) Reps :=
    mapWithInput (f := fun (p : (CNF Nat × Names) × List Report) r => trimmed p.1.1 p.1.2 r)
      (snd X Reps) (trimmed_poly.comp ((fst (encPair X Reps) Rep).fst'.prod (snd (encPair X Reps) Rep)))
  exact newBase.prod (table.comp pack)

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem compact_poly : ComputableInPolyTime compact BatchEnc BatchEnc := by
  let pins := snd BatchEnc R
  let bad := FloodClosure.collision_poly.comp pins
  let zero := (listIsEmpty' L).comp pins
  exact ((bad.ite (const ([[]],[])) (zero.ite (fst BatchEnc R) restrict_poly)).comp
    (id'.prod learn_poly)).of_enc_eq (fun _ => rfl)

theorem decide_poly (held width : Nat) : ComputableInPolyTime (decide held width) BatchEnc O :=
  (BinaryTorsoPath.Mixed.orElse_poly (Tables.decide_poly held width)
    ((Tables.decide_poly held width).comp compact_poly)).of_enc_eq (fun _ => rfl)

theorem attempt_poly (k cap held width : Nat) : ComputableInPolyTime (attempt k cap held width) S O := by
  refine (optionElimWithInput (body := fun (_ : Mixed) batch => decide held width batch)
    (Tables.collect_poly k cap) (const none) ((decide_poly held width).comp (snd S BatchEnc))).of_enc_eq ?_
  intro s
  unfold attempt
  cases collect k cap s <;> rfl

theorem solve_mixed_poly (k cap held width : Nat) : ComputableInPolyTime (solveMixed k cap held width) S O :=
  (BinaryTorsoPath.Mixed.orElse_poly (AffineRelativeBasis.solveRank_poly k)
    (attempt_poly k cap held width)).of_enc_eq (fun _ => rfl)

theorem solve_cnf_poly (k cap held width : Nat) : ComputableInPolyTime (solveCNF k cap held width) C O := by
  refine (optionElimWithInput (body := fun (_ : CNF Nat) s => solveMixed k cap held width s)
    Affine.compile_poly (const none) ((solve_mixed_poly k cap held width).comp (snd C S))).of_enc_eq ?_
  intro f
  unfold solveCNF
  cases Affine.compile f <;> rfl

theorem from_sat_poly (k phases held width cap oldCap : Nat) :
    ComputableInPolyTime (fromSAT k phases held width cap oldCap) C O :=
  (BinaryTorsoPath.Mixed.orElse_poly (Horn.from_sat_poly cap oldCap)
    (solve_cnf_poly k phases held width)).of_enc_eq (fun _ => rfl)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus

