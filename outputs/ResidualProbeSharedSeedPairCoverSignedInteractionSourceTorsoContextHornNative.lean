import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextHorn
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextNative
import ResidualHornOrientationNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Horn

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SourceBackdoor (Names)
open PhaseJoin.Cofactor.HornBlock.Orientation
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases.PairSearch
  (ternary_poly)

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev P := encList R
private abbrev T := encPair P P
private abbrev Ns := encList N
private abbrev C := encCNF
private abbrev J := encPair C (encPair C Ns)
private abbrev OC := encOption C
private abbrev O := encOption B
private abbrev Reports := encList OC

set_option maxHeartbeats 1500000

theorem erase_poly : ComputableInPolyTime (fun p : Clause Nat × Lit => erase p.1 p.2) (encPair R L) R := by
  let kept := bool_not.comp (beq (snd (encPair R L) L) (fst (encPair R L) L).snd')
  exact filterWithInput (test := fun (p : Clause Nat × Lit) l => l != p.2)
    (fst R L) kept

theorem valid_poly : ComputableInPolyTime (fun p : Phases × Clause Nat => valid p.1 p.2) (encPair P R) B := by
  let input := fst (encPair P R) R
  let pins := snd (encPair P R) R
  exact allWithInput (test := fun (p : Phases × Clause Nat) pins => rowYes pins p.2)
    (fst P R) (row_yes_poly.comp (pins.prod input.snd'))

theorem shorten_poly : ComputableInPolyTime (fun p : (Phases × Clause Nat) × Lit => shorten p.1.1 p.1.2 p.2)
    (encPair (encPair P R) L) R := by
  let input := fst (encPair P R) L
  let l := snd (encPair P R) L
  let smaller := erase_poly.comp (input.snd'.prod l)
  let test := valid_poly.comp (input.fst'.prod smaller)
  exact (test.ite smaller input.snd').of_enc_eq
    (fun _ => by simp only [shorten,Function.comp_apply])

attribute [local irreducible] shorten

theorem shrink_poly : ComputableInPolyTime (fun p : Phases × Clause Nat => shrink p.1 p.2) (encPair P R) R := by
  let size (p : Phases × Clause Nat) := ((encPair P R) p).length
  refine (foldlWith (fst P R) (snd P R) (snd P R) shorten_poly
    (B := size) PolyBounded.self ?_).of_enc_eq (fun _ => rfl)
  intro p i _
  have shorter := fold_sublist p.1 (p.2.take i) p.2
  have bits : (R ((p.2.take i).foldl (shorten p.1) p.2)).length ≤ (R p.2).length := by
    simp only [R,length_encList]
    exact (shorter.map _).sum_le_sum (fun _ _ => Nat.zero_le _)
  exact bits.trans (length_le_encPair_right P R p)

private theorem deny_poly : ComputableInPolyTime deny R R :=
  map ((fst N B).prod (bool_not.comp (snd N B)))

attribute [local irreducible] shrink deny

theorem summarize_poly : ComputableInPolyTime (fun p : Phases × Phases => summarize p.1 p.2) T C := by
  let input := fst T R
  let pins := snd T R
  let kept := bool_not.comp (contains input.snd' pins)
  let negative := filterWithInput (test := fun (p : Phases × Phases) pins => !p.2.contains pins) (fst P P) kept
  let minimize := shrink_poly.comp (input.snd'.prod (deny_poly.comp pins))
  exact mapWithInput (f := fun (p : Phases × Phases) pins => shrink p.2 (deny pins)) negative minimize

theorem inspect_poly (cap : Nat) :
    ComputableInPolyTime (fun p : CNF Nat × CNF Nat × Names => inspect cap p.1 p.2.1 p.2.2) J OC := by
  have summary : ComputableInPolyTime (fun p : (CNF Nat × CNF Nat × Names) × (Phases × Phases) =>
    summarize p.2.1 p.2.2) (encPair J T) C := summarize_poly.comp (snd J T)
  exact optionMapWithInput
    (f := fun (_ : CNF Nat × CNF Nat × Names) (table : Phases × Phases) => summarize table.1 table.2)
    (read_poly cap) summary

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

attribute [local irreducible] build finish binaryRows

theorem compile_poly (cap : Nat) : ComputableInPolyTime (compile cap) C OC := by
  let b := fst C C
  let t := snd C C
  let names := (CNF.computableInPolyTime_distinctVars encNat).comp b
  let collect := (build_poly cap).comp (b.prod (t.prod names))
  let decide' := finish_poly.comp (b.prod collect)
  exact ((computableInPolyTime_all_length_le 3).ite
    (decide'.comp (binary_rows_poly.prod ternary_poly)) (const none)).of_enc_eq (fun _ => rfl)

attribute [local irreducible] compile decideHorn

theorem attempt_poly (cap : Nat) : ComputableInPolyTime (attempt cap) C O := by
  refine (optionElimWithInput (body := fun (_ : CNF Nat) g => decideHorn g)
    (compile_poly cap) (const none) (decideHorn_poly.comp (snd C C))).of_enc_eq ?_
  intro f
  unfold attempt
  cases compile cap f <;> rfl

theorem from_sat_poly (cap oldCap : Nat) : ComputableInPolyTime (fromSAT cap oldCap) C O :=
  (BinaryTorsoPath.Mixed.orElse_poly (Context.from_sat_poly cap oldCap) (attempt_poly cap)).of_enc_eq
    (fun _ => rfl)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Horn
