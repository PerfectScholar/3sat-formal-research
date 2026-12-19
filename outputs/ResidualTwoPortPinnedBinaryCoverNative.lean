import ResidualTwoPortPinnedBinaryCoverCut
import ResidualTwoTerminalPhaseNative

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.SharedForest.PhaseMerge.TwoPort.PinnedBinary

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BinaryTorsoPath.TwoCut (Bits Pins Query assignment)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination (narrow narrow_poly)

set_option maxRecDepth 19500
set_option maxHeartbeats 2600000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev F := encCNF
private abbrev R := BatchBinary.encRow
private abbrev K := encList N
private abbrev E := encPair N N
private abbrev Q := encPair F E
private abbrev M := encPair B B
private abbrev Ms := encList M
private abbrev O := encOption B
private abbrev J := encOption F
private abbrev D := encPair E (encPair F F)

private theorem short_row_poly : ComputableInPolyTime shortRow R F := by
  have unit : ComputableInPolyTime (fun r : Clause' => [r]) R F :=
    cons' (id' (encIn := R)) (const (encOut := F) [])
  have special : ComputableInPolyTime Peel.rowCode R F :=
    (Peel.code_poly.comp unit).of_enc_eq (fun r => by
    simp only [Function.comp_apply,Peel.code,List.flatMap_cons,List.flatMap_nil,List.append_nil])
  let small := unary_le' (length_list BatchBinary.encLit) (const (encOut := encUnary) 2)
  exact ite_decide small unit special

theorem short_poly : ComputableInPolyTime short F F :=
  flatMapWithInput (f := fun (_ : Rows) r => shortRow r) id' (short_row_poly.comp (snd F R))

private theorem names_poly : ComputableInPolyTime names E K :=
  cons' (fst N N) (cons' (snd N N) (const (encOut := K) []))

attribute [local irreducible] short names in
theorem prepared_poly : ComputableInPolyTime prepared Q D := by
  let split := (fst F E).prod (names_poly.comp (snd F E))
  let common := short_poly.comp (TwoTerminal.outsideRows_poly.comp split)
  let privateRows := TwoTerminal.localRows_poly.comp split
  exact (snd F E).prod (common.prod privateRows)

attribute [local irreducible] short in
theorem try_phase_poly :
    ComputableInPolyTime (fun p : Prepared × Bits => tryPhase p.1 p.2) (encPair D M) B := by
  let left := fst D M
  let bits := snd D M
  let read₁ := TwoTerminal.restrict_poly.comp (left.snd'.snd'.prod (left.fst'.fst'.prod bits.fst'))
  let read₂ := TwoTerminal.restrict_poly.comp (read₁.prod (left.fst'.snd'.prod bits.snd'))
  let data := listAppend' left.snd'.fst' (short_poly.comp read₂)
  exact TwoSAT.computableInPolyTime_solve.comp data

attribute [local irreducible] BinaryTorsoPath.TwoCut.guard in
theorem admitted_poly : ComputableInPolyTime admitted Q Ms := by
  let input := encPair E F
  let context := fst input M
  let bits := snd input M
  let p := fst (encPair input M) N
  let v := snd (encPair input M) N
  let read := (beq v p.fst'.fst'.fst').ite p.snd'.fst' p.snd'.snd'
  have test := CNF.computableInPolyTime_eval
    (σ := fun (p : (Pins × Rows) × Bits) v => assignment p.1.1 p.2 v) context.snd' read
  let filterBits := filterWithInput (test := fun (p : Pins × Rows) b => p.2.eval (assignment p.1 b))
    (const (encOut := Ms) TwoTerminal.bits) test
  exact filterBits.comp ((snd F E).prod BinaryTorsoPath.TwoCut.guard_poly)

attribute [local irreducible] prepared tryPhase in
private theorem supported_poly :
    ComputableInPolyTime (fun p : List Bits × Query => supported p.1 p.2) (encPair Ms Q) B := by
  let action := try_phase_poly.comp ((fst (encPair Ms D) M).snd'.prod (snd (encPair Ms D) M))
  let all := allWithInput (test := fun (p : List Bits × Prepared) b => tryPhase p.2 b) (fst Ms D) action
  exact all.comp ((fst Ms Q).prod (prepared_poly.comp (snd Ms Q)))

attribute [local irreducible] admitted supported BinaryTorsoPath.TwoCut.regions TwoTerminal.localRows in
theorem selected_poly : ComputableInPolyTime selected Q (encList K) := by
  let data := encPair Q Ms
  let query := (fst data K).fst'
  let arm := TwoTerminal.localRows_poly.comp (query.fst'.prod (snd data K))
  let check := supported_poly.comp ((fst data K).snd'.prod (arm.prod query.snd'))
  let picked := filterWithInput
    (test := fun (p : Query × List Bits) s => supported p.2 (TwoTerminal.localRows p.1.1 s,p.1.2))
    (BinaryTorsoPath.TwoCut.regions_poly.comp (fst Q Ms)) check
  exact picked.comp (id'.prod admitted_poly)

attribute [local irreducible] selected in
theorem cut_poly : ComputableInPolyTime cut Q F :=
  TwoTerminal.outsideRows_poly.comp ((fst F E).prod ((flatten N).comp selected_poly))

attribute [local irreducible] cut in
private theorem offer_poly :
    ComputableInPolyTime (fun p : Rows × Pins => offer p.1 p.2) Q J := by
  let raw := fst F F
  let rest := snd F F
  let len := length_list R
  let smaller := unary_lt' (len.comp rest) (len.comp raw)
  let progress := ite_decide smaller ((optionSome F).comp rest) (const (encOut := J) none)
  let seeds := snd F E
  exact ite_decide (decide_eq' seeds.fst' seeds.snd') (const (encOut := J) none)
    (progress.comp ((fst F E).prod cut_poly))

attribute [local irreducible] offer in
theorem best_poly : ComputableInPolyTime best F J :=
  findSome_poly (offer := offer) BinaryTorsoPath.TwoCut.candidates_poly offer_poly

attribute [local irreducible] best TwoPort.solve narrow in
theorem solve_poly : ComputableInPolyTime solve F O := by
  let run := TwoPort.solve_poly.comp (snd F F)
  let fallback := TwoPort.solve_poly.comp (fst F F)
  let returnBit := (optionSome B).comp (snd (encPair F F) B)
  have improved : ComputableInPolyTime
      (fun p : Rows × Rows => (TwoPort.solve p.2).orElse (fun _ => TwoPort.solve p.1))
      (encPair F F) O := (optionElimWithInput
        (body := fun (_ : Rows × Rows) b => some b) run fallback returnBit).of_enc_eq (fun p => by
    simp only [Function.comp_apply]
    cases TwoPort.solve p.2 <;> rfl)
  let choose := optionElimWithInput (body := fun (f g : Rows) => (TwoPort.solve g).orElse (fun _ => TwoPort.solve f))
    best_poly TwoPort.solve_poly improved
  exact narrow_poly.ite choose TwoPort.solve_poly

theorem P_eq_NP_if_exact_phase (d : Query × Bits → Bool)
    (poly : ComputableInPolyTime d (encPair Q M) B)
    (correct : ∀ (q : Query) (b : Bits), q.2.1 ≠ q.2.2 →
      (∀ r ∈ q.1,r.length ≤ 3) → (d (q,b) = true ↔ BinaryTorsoPath.TwoCut.admits q b))
    {I : Type} (enc : I ↪ List Bool) : P enc = NP enc := by
  let call (f : Rows) : Query × Bits :=
    ((TwoTerminal.PhaseHardness.compile f,TwoTerminal.PhaseHardness.ports),(false,true))
  have compileTime : ComputableInPolyTime call F (encPair Q M) :=
    (TwoTerminal.PhaseHardness.compile_poly.prod (const TwoTerminal.PhaseHardness.ports)).prod (const (false,true))
  apply CookLevin.SAT_npComplete.P_eq_NP_of_mem_P (enc := enc)
  refine mem_P.mpr ⟨d ∘ call,poly.comp compileTime,fun f => ?_⟩
  have pins : TwoTerminal.PhaseHardness.ports.1 ≠ TwoTerminal.PhaseHardness.ports.2 := by decide
  have same := correct (TwoTerminal.PhaseHardness.compile f,TwoTerminal.PhaseHardness.ports) (false,true)
    pins (TwoTerminal.PhaseHardness.compile_width f)
  have spec := (TwoTerminal.PhaseHardness.phase_on_compile f false true)
  change f.Satisfiable ↔ d (call f) = true
  rw [same]
  simpa only [BinaryTorsoPath.TwoCut.admits,Bool.false_eq_true,false_or] using spec.symm

#print axioms short_poly
#print axioms prepared_poly
#print axioms try_phase_poly
#print axioms selected_poly
#print axioms solve_poly
#print axioms P_eq_NP_if_exact_phase

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.SharedForest.PhaseMerge.TwoPort.PinnedBinary
