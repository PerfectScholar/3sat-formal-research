import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationSignatures
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SourceBackdoor (Names)
open SignedPropagationSubstitution (signedValue)

private abbrev N := encNat
private abbrev B := encBool
private abbrev C := encCNF
private abbrev Ns := encList N
private abbrev W := encList Ns
private abbrev Bits := encList B
private abbrev Rows := encList Bits
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev P := encList R
private abbrev Rep := encPair Ns (encPair P P)
private abbrev Reps := encList Rep
private abbrev E := encPair C Reps

set_option maxHeartbeats 1400000

private theorem stamp_poly : ComputableInPolyTime
    (fun p : Names × Names => stamp p.1 p.2.contains) (encPair Ns Ns) R := by
  let root := fst (encPair Ns Ns) N
  let name := snd (encPair Ns Ns) N
  exact mapWithInput (f := fun p x => (x,p.2.contains x)) (fst Ns Ns)
    (name.prod (contains root.snd' name))

attribute [local irreducible] ComputableInPolyTime encPair encList in
private theorem model_check_poly : ComputableInPolyTime (fun p : Batch × Names => checks p.1 p.2)
    (encPair E Ns) B := by
  let A := encPair E Ns
  let root := fst A N
  have exterior : ComputableInPolyTime (fun p : Batch × Names => p.1.1.eval p.2.contains) A B :=
    CNF.computableInPolyTime_eval (encV := N) (σ := fun p : Batch × Names => p.2.contains)
      (fst E Ns).fst' (contains root.snd' (snd A N))
  let input := fst A Rep
  let row := snd A Rep
  have stamped : ComputableInPolyTime
      (fun p : (Batch × Names) × Report => stamp p.2.1 p.1.2.contains) (encPair A Rep) R :=
    stamp_poly.comp (row.fst'.prod input.snd')
  have test : ComputableInPolyTime
      (fun p : (Batch × Names) × Report => p.2.2.2.contains (stamp p.2.1 p.1.2.contains)) (encPair A Rep) B :=
    contains row.snd'.snd' stamped
  have table : ComputableInPolyTime (fun p : Batch × Names =>
      p.1.2.all (fun r => r.2.2.contains (stamp r.1 p.2.contains))) A B :=
    allWithInput (test := fun (p : Batch × Names) r => r.2.2.contains (stamp r.1 p.2.contains))
      (fst E Ns).snd' test
  exact bool_and' exterior table

private theorem signature_poly :
    ComputableInPolyTime (fun p : List Names × Nat => signature p.1 p.2) (encPair W N) Bits := by
  have get : ComputableInPolyTime (fun p : (List Names × Nat) × Names => p.2.contains p.1.2)
      (encPair (encPair W N) Ns) B :=
    contains (snd (encPair W N) Ns) (fst (encPair W N) Ns).snd'
  exact mapWithInput (f := fun (p : List Names × Nat) a => a.contains p.2) (fst W N) get

private theorem normalized_poly : ComputableInPolyTime normalized Bits Bits := by
  let row := fst Bits B
  let value := snd Bits B
  let flip := (headD (encA := B) false).comp row
  have choose : ComputableInPolyTime (fun p : List Bool × Bool => signedValue p.2 (p.1.headD false))
      (encPair Bits B) B := flip.ite (bool_not.comp value) value
  exact mapWithInput (f := fun (row : List Bool) x => signedValue x (row.headD false)) id' choose

attribute [local irreducible] ComputableInPolyTime encPair encList in
private theorem signature_rows_poly : ComputableInPolyTime (fun p : Batch × List Names =>
    signatureRows p.1 p.2) (encPair E W) Rows := by
  let A := encPair E W
  let live := (AutarkyProfile.dedup_poly N).comp (Closure.names_poly.comp (fst E W))
  have args : ComputableInPolyTime (fun p : (Batch × List Names) × Nat => (p.1.2,p.2))
      (encPair A N) (encPair W N) := (fst A N).snd'.prod (snd A N)
  have row : ComputableInPolyTime (fun p : (Batch × List Names) × Nat => signature p.1.2 p.2)
      (encPair A N) Bits := signature_poly.comp args
  exact mapWithInput (f := fun (p : Batch × List Names) v => signature p.2 v) live row

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem checks_fixed_poly : ComputableInPolyTime (fun p : Batch × List Names => checksFixed p.1 p.2)
    (encPair E W) B := by
  let A := encPair E W
  let T := encPair A Rows
  let input := fst A Rows
  let rows := snd A Rows
  have model : ComputableInPolyTime (fun p : Batch × List Names => p.2.all (checks p.1)) A B :=
    allWithInput (test := fun (p : Batch × List Names) a => checks p.1 a) (snd E W)
      (model_check_poly.comp ((fst A Ns).fst'.prod (snd A Ns)))
  let row := snd T Bits
  let checksBoth := bool_and' (contains row (const (encOut := B) false))
    (contains row (const (encOut := B) true))
  have mixed : ComputableInPolyTime (fun p : (Batch × List Names) × List (List Bool) =>
      p.2.all (fun r => r.contains false && r.contains true)) T B :=
    allWithInput (test := fun (_ : (Batch × List Names) × List (List Bool)) r =>
      r.contains false && r.contains true) rows checksBoth
  let count := length_list Bits
  let distinct := ((count.comp (AutarkyProfile.dedup_poly Bits)).beq count).comp ((map normalized_poly).comp rows)
  let ready := (bool_and' (model.comp input) mixed).prod distinct
  exact ((bool_and' (fst B B) (snd B B)).comp (ready.comp (id'.prod signature_rows_poly))).of_enc_eq (fun _ => rfl)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation

