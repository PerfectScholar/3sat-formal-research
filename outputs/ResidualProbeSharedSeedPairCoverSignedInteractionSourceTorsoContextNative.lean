import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContext
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoNative
import ResidualScopeGuardPrivateNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SourceBackdoor (Names)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases.PairSearch
  (ternary_poly)

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev Ns := encList N
private abbrev P := encList R
private abbrev Table := encPair P P
private abbrev Cs := encList C
private abbrev OC := encOption C
private abbrev O := encOption B
private abbrev Reports := encList OC
private abbrev J := encPair C (encPair C Ns)

set_option maxHeartbeats 1800000

theorem row_yes_poly : ComputableInPolyTime (fun p : Pins × Clause Nat => rowYes p.1 p.2)
    (encPair R R) B := by
  let input := fst (encPair R R) L
  exact anyWithInput (test := fun (p : Pins × Clause Nat) l => p.1.contains l)
    (snd R R) (contains input.fst' (snd (encPair R R) L))

theorem accepts_poly : ComputableInPolyTime (fun p : CNF Nat × Pins => accepts p.1 p.2)
    (encPair C R) B := by
  let input := fst (encPair C R) R
  exact allWithInput (test := fun (p : CNF Nat × Pins) r => rowYes p.2 r)
    (fst C R) (row_yes_poly.comp (input.snd'.prod (snd (encPair C R) R)))

theorem select_poly : ComputableInPolyTime (fun p : Phases × List (CNF Nat) => select p.1 p.2)
    (encPair P Cs) P := by
  let input := fst (encPair P Cs) R
  exact filterWithInput (test := fun (p : Phases × List (CNF Nat)) pins => phaseYes p.2 pins)
    (fst P Cs) (phase_yes_poly.comp (input.snd'.prod (snd (encPair P Cs) R)))

theorem hull_poly : ComputableInPolyTime (fun p : Names × Phases => hull p.1 p.2)
    (encPair Ns P) C := by
  let query := encPair (encPair Ns P) R
  let input := fst (encPair Ns P) R
  have valid : ComputableInPolyTime (fun p : (Names × Phases) × Clause Nat => p.1.2.all (rowYes · p.2))
      query B := by
    let q := fst query R
    let pins := snd query R
    exact allWithInput (test := fun (p : (Names × Phases) × Clause Nat) pins => rowYes pins p.2)
      input.snd' (row_yes_poly.comp (pins.prod q.snd'))
  have catalog := CanonicalResidual.PinSummary.ExteriorScope.GuardPrivate.catalog_poly.comp (fst Ns P)
  exact filterWithInput (test := fun (p : Names × Phases) r => p.2.all (rowYes · r)) catalog valid

theorem summarize_poly :
    ComputableInPolyTime (fun p : Names × Phases × Phases => summarize p.1 p.2.1 p.2.2)
    (encPair Ns (encPair P P)) OC := by
  let data := encPair P P
  let packed := encPair data C
  let q := fst packed R
  let pins := snd packed R
  let accepted := accepts_poly.comp (q.snd'.prod pins)
  let positive := contains q.fst'.snd' pins
  have ready : ComputableInPolyTime
      (fun p : (Phases × Phases) × CNF Nat => p.1.1.all fun pins => !accepts p.2 pins || p.1.2.contains pins)
      packed B :=
    allWithInput (test := fun (p : (Phases × Phases) × CNF Nat) pins => !accepts p.2 pins || p.1.2.contains pins)
      (fst data C).fst' (bool_or' (bool_not.comp accepted) positive)
  let both := snd Ns data
  let hull' := hull_poly.comp ((fst Ns data).prod both.snd')
  let choose := ready.ite ((optionSome C).comp (snd data C)) (const none)
  exact (choose.comp (both.prod hull')).of_enc_eq (fun _ => by simp only [summarize,Function.comp_apply])

attribute [local irreducible] ProjectedPins.run select summarize SourceBackdoor.choose bodies interior

theorem read_budget_poly {cap : CNF Nat × CNF Nat × Names → Nat}
    (cap_poly : ComputableInPolyTime cap J encUnary) :
    ComputableInPolyTime (fun p : CNF Nat × CNF Nat × Names => read (cap p) p.1 p.2.1 p.2.2)
      J (encOption Table) := by
  let base := fst C (encPair C Ns)
  let site := snd C (encPair C Ns)
  let listed := ProjectedPins.run_poly.comp ((base.prod cap_poly).prod site.snd')
  let query := encPair J P
  let env := fst J P
  let phases := snd J P
  let localFormula := env.snd'.fst'
  let ports := env.snd'.snd'
  let input := fst query Ns
  let cover := snd query Ns
  let bank := bodies_poly.comp ((localFormula.comp input).prod (interior_poly.comp ((ports.comp input).prod cover)))
  let positive := select_poly.comp ((phases.comp input).prod bank)
  let table := (phases.comp input).prod positive
  have chosen : ComputableInPolyTime
      (fun p : (CNF Nat × CNF Nat × Names) × Phases =>
        (SourceBackdoor.choose p.1.2.1).map fun xs =>
          (p.2,select p.2 (bodies p.1.2.1 (interior p.1.2.2 xs)))) query (encOption Table) :=
    optionMapWithInput (SourceBackdoor.choose_poly.comp localFormula) table
  refine (optionElimWithInput (body := fun (p : CNF Nat × CNF Nat × Names) phases =>
    (SourceBackdoor.choose p.2.1).map fun xs =>
      (phases,select phases (bodies p.2.1 (interior p.2.2 xs))))
    listed (const none) chosen).of_enc_eq ?_
  intro p
  unfold read
  cases h : ProjectedPins.run (p.1,cap p) p.2.2 <;> simp only [Function.comp_apply,h,Option.bind_none,
    Option.bind_some,Option.elim_none,Option.elim_some]

theorem read_poly (cap : Nat) :
    ComputableInPolyTime (fun p : CNF Nat × CNF Nat × Names => read cap p.1 p.2.1 p.2.2)
      J (encOption Table) :=
  read_budget_poly (const cap)

attribute [local irreducible] read

theorem inspect_poly (cap : Nat) :
    ComputableInPolyTime (fun p : CNF Nat × CNF Nat × Names => inspect cap p.1 p.2.1 p.2.2) J OC := by
  let ports := (fst J Table).snd'.snd'
  have build : ComputableInPolyTime (fun p : (CNF Nat × CNF Nat × Names) × (Phases × Phases) =>
      summarize p.1.2.2 p.2.1 p.2.2) (encPair J Table) OC :=
    summarize_poly.comp (ports.prod (snd J Table))
  refine (optionElimWithInput (body := fun (p : CNF Nat × CNF Nat × Names) (table : Phases × Phases) =>
    summarize p.2.2 table.1 table.2) (read_poly cap) (const none)
    build).of_enc_eq ?_
  intro p
  unfold inspect
  cases read cap p.1 p.2.1 p.2.2 <;> rfl

theorem packet_poly (cap : Nat) :
    ComputableInPolyTime (fun p : (CNF Nat × CNF Nat × Names) × Names =>
      packet cap p.1.1 p.1.2.1 p.1.2.2 p.2) (encPair J Ns) OC := by
  let data := fst J Ns
  let block := snd J Ns
  let rows := TwoTerminal.localRows_poly.comp (data.snd'.fst'.prod block)
  let ports := boundary_poly.comp (data.snd'.snd'.prod block)
  exact (inspect_poly cap).comp (data.fst'.prod (rows.prod ports))

theorem build_poly (cap : Nat) :
    ComputableInPolyTime (fun p : CNF Nat × CNF Nat × Names => build cap p.1 p.2.1 p.2.2) J Reports := by
  let triples := (snd C (encPair C Ns)).fst'
  exact mapWithInput (f := fun (p : CNF Nat × CNF Nat × Names) block => packet cap p.1 p.2.1 p.2.2 block)
    (regions_poly.comp triples) (packet_poly cap)

theorem finish_poly : ComputableInPolyTime (fun p : CNF Nat × List (Option (CNF Nat)) => finish p.1 p.2)
    (encPair C Reports) OC := by
  let ok := allWithInput (test := fun (_ : CNF Nat × List (Option (CNF Nat))) report => report.isSome)
    (snd C Reports) ((snd (encPair C Reports) OC).optionIsSome)
  exact (ok.ite ((optionSome C).comp assemble_poly) (const none)).of_enc_eq
    (fun _ => by simp only [finish,Function.comp_apply])

attribute [local irreducible] build finish binaryRows

theorem compile_poly (cap : Nat) : ComputableInPolyTime (compile cap) C OC := by
  let b := fst C C
  let t := snd C C
  let names := (CNF.computableInPolyTime_distinctVars encNat).comp b
  let collect := (build_poly cap).comp (b.prod (t.prod names))
  let decide' := finish_poly.comp (b.prod collect)
  exact ((computableInPolyTime_all_length_le 3).ite
    (decide'.comp (binary_rows_poly.prod ternary_poly)) (const none)).of_enc_eq (fun _ => rfl)

attribute [local irreducible] compile TwoSAT.solve

theorem attempt_poly (cap : Nat) : ComputableInPolyTime (attempt cap) C O :=
  optionMapWithInput (f := fun (_ : CNF Nat) g => TwoSAT.solve g) (compile_poly cap)
    (TwoSAT.computableInPolyTime_solve.comp (snd C C))

theorem from_sat_poly (cap oldCap : Nat) : ComputableInPolyTime (fromSAT cap oldCap) C O :=
  (BinaryTorsoPath.Mixed.orElse_poly SourceTorso.attempt_poly
    (BinaryTorsoPath.Mixed.orElse_poly (attempt_poly cap) (SourceBackdoor.from_sat_poly oldCap))).of_enc_eq
      (fun _ => rfl)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context
