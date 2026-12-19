import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffine
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextHornNative
import ResidualScopeAffineSamplesNative
import ResidualAffineRelativeBasisNative
import ResidualAffineClauseLearningNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SourceBackdoor (Names)
open ScopeAffineSamples (visible board board_poly)
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases.PairSearch
  (ternary_poly)

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev P := encList R
private abbrev C := encCNF
private abbrev Ns := encList N
private abbrev W := encList B
private abbrev T := encPair Ns (encList W)
private abbrev Ts := encList T
private abbrev G := XORSAT.encoding
private abbrev OT := encOption T
private abbrev O := encOption B
private abbrev J := encPair C (encPair C Ns)
private abbrev Reports := encList OT
private abbrev StateEnc := encPair G C
private abbrev OS := encOption StateEnc

set_option maxHeartbeats 1800000

private theorem visible_poly : ComputableInPolyTime visible N N :=
  binary_mul' (const 2) id'

theorem pin_visible_poly : ComputableInPolyTime pinVisible R G :=
  (map PhaseJoin.AffineClauseLearning.pin_poly).comp (map ((visible_poly.comp (fst N B)).prod (snd N B)))

theorem viable_poly : ComputableInPolyTime (fun p : XORSAT.System × Pins => viable p.1 p.2)
    (encPair G R) B := by
  let data := encList PhaseJoin.AffineRows.encEqn
  have append : ComputableInPolyTime (fun p : XORSAT.System × Pins => pinVisible p.2 ++ p.1)
      (encPair G R) G := listAppend' (pin_visible_poly.comp (snd data R)) (fst data R)
  exact XORSAT.computableInPolyTime_solve.comp append

theorem table_poly : ComputableInPolyTime (fun p : Names × Phases => encodeTable p.1 p.2) (encPair Ns P) T :=
  (fst Ns P).prod ((map (map (snd N B))).comp (snd Ns P))

theorem check_poly :
    ComputableInPolyTime (fun p : Names × Phases × Phases => check p.1 p.2.1 p.2.2)
    (encPair Ns (encPair P P)) OT := by
  let input := encPair Ns (encPair P P)
  let both := snd Ns (encPair P P)
  let table := table_poly.comp ((fst Ns (encPair P P)).prod both.snd')
  let singleton := cons' (id' (encIn := T)) (const (encOut := Ts) [])
  let generated := board_poly.comp (singleton.comp table)
  let negative := filterWithInput (test := fun (p : Names × Phases × Phases) pins => !p.2.2.contains pins)
    both.fst' (bool_not.comp (contains (fst input R).snd'.snd' (snd input R)))
  let prep := encPair (encPair T G) P
  let data := fst prep R
  let pins := snd prep R
  have ready : ComputableInPolyTime
      (fun p : (ScopeTable × XORSAT.System) × Phases => p.2.all fun pins => !viable p.1.2 pins)
      prep B :=
    allWithInput (test := fun (p : (ScopeTable × XORSAT.System) × Phases) pins => !viable p.1.2 pins)
      (snd (encPair T G) P) (bool_not.comp (viable_poly.comp (data.fst'.snd'.prod pins)))
  let send := (optionSome T).comp (fst (encPair T G) P).fst'
  exact ((ready.ite send (const none)).comp ((table.prod generated).prod negative)).of_enc_eq
    (fun _ => by simp only [check,Function.comp_apply])

theorem budget_poly : ComputableInPolyTime (fun p : CNF Nat × CNF Nat × Names => budget p.1 p.2.1)
    J encUnary := by
  let rows := length_list R
  let b := rows.comp (fst C (encPair C Ns))
  let localRows := rows.comp (snd C (encPair C Ns)).fst'
  exact unary_add' (unary_add' b localRows) (const 1)

attribute [local irreducible] read check

theorem inspect_poly :
    ComputableInPolyTime (fun p : CNF Nat × CNF Nat × Names => inspect p.1 p.2.1 p.2.2) J OT := by
  let table := encPair P P
  have packed : ComputableInPolyTime
      (fun p : (CNF Nat × CNF Nat × Names) × (Phases × Phases) => check p.1.2.2 p.2.1 p.2.2)
      (encPair J table) OT := check_poly.comp ((fst J table).snd'.snd'.prod (snd J table))
  refine (optionElimWithInput (body := fun (p : CNF Nat × CNF Nat × Names) (t : Phases × Phases) =>
    check p.2.2 t.1 t.2) (read_budget_poly budget_poly) (const none) packed).of_enc_eq ?_
  intro p
  unfold inspect
  cases read (budget p.1 p.2.1) p.1 p.2.1 p.2.2 <;> rfl

theorem packet_poly :
    ComputableInPolyTime (fun p : (CNF Nat × CNF Nat × Names) × Names =>
      packet p.1.1 p.1.2.1 p.1.2.2 p.2) (encPair J Ns) OT := by
  let data := fst J Ns
  let block := snd J Ns
  let rows := TwoTerminal.localRows_poly.comp (data.snd'.fst'.prod block)
  let ports := boundary_poly.comp (data.snd'.snd'.prod block)
  exact inspect_poly.comp (data.fst'.prod (rows.prod ports))

theorem build_poly :
    ComputableInPolyTime (fun p : CNF Nat × CNF Nat × Names => build p.1 p.2.1 p.2.2) J Reports := by
  let triples := (snd C (encPair C Ns)).fst'
  exact mapWithInput (f := fun (p : CNF Nat × CNF Nat × Names) block => packet p.1 p.2.1 p.2.2 block)
    (regions_poly.comp triples) packet_poly

private theorem single_poly : ComputableInPolyTime (Option.toList (α := ScopeTable)) OT Ts := by
  let item := snd OT T
  have one : ComputableInPolyTime (fun p : Option ScopeTable × ScopeTable => [p.2]) (encPair OT T) Ts :=
    cons' item (const [])
  exact (optionElimWithInput (body := fun (_ : Option ScopeTable) t => [t]) id' (const []) one).of_enc_eq
    (fun p => by cases p <;> rfl)

theorem finish_poly :
    ComputableInPolyTime (fun p : CNF Nat × List (Option ScopeTable) => finish p.1 p.2)
    (encPair C Reports) OS := by
  have keep : ComputableInPolyTime (fun rows : List (Option ScopeTable) => rows.filterMap id)
      Reports Ts := (flatMapWithInput (f := fun (_ : List (Option ScopeTable)) report => report.toList) id'
        (single_poly.comp (snd Reports OT))).of_enc_eq (fun _ => by rw [List.filterMap_eq_flatMap_toList]; rfl)
  let front := snd C Reports
  let rows := (board_poly.comp keep).comp front
  let base := (CNF.computableInPolyTime_relabel visible_poly).comp (fst C Reports)
  let gate := allWithInput (test := fun (_ : CNF Nat × List (Option ScopeTable)) report => report.isSome)
    front ((snd (encPair C Reports) OT).optionIsSome)
  exact (gate.ite ((optionSome StateEnc).comp (rows.prod base)) (const none)).of_enc_eq
    (fun _ => by simp only [finish,Function.comp_apply])

attribute [local irreducible] build finish binaryRows

theorem compile_poly : ComputableInPolyTime compile C OS := by
  let b := fst C C
  let t := snd C C
  let names := (CNF.computableInPolyTime_distinctVars encNat).comp b
  let collect := build_poly.comp (b.prod (t.prod names))
  let decide' := finish_poly.comp (b.prod collect)
  exact ((computableInPolyTime_all_length_le 3).ite
    (decide'.comp (binary_rows_poly.prod ternary_poly)) (const none)).of_enc_eq (fun _ => rfl)

attribute [local irreducible] compile AffineRelativeBasis.solveRank

theorem attempt_poly (rankCap : Nat) : ComputableInPolyTime (attempt rankCap) C O := by
  refine (optionElimWithInput (body := fun (_ : CNF Nat) s => AffineRelativeBasis.solveRank rankCap s)
    compile_poly (const none) ((AffineRelativeBasis.solveRank_poly rankCap).comp (snd C StateEnc))).of_enc_eq ?_
  intro f
  unfold attempt
  cases compile f <;> rfl

theorem from_sat_poly (rankCap cap oldCap : Nat) : ComputableInPolyTime (fromSAT rankCap cap oldCap) C O :=
  (BinaryTorsoPath.Mixed.orElse_poly (Horn.from_sat_poly cap oldCap) (attempt_poly rankCap)).of_enc_eq
    (fun _ => rfl)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine
