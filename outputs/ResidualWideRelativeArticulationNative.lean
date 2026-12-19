import ResidualWideRelativeArticulation
import ResidualProbeSharedSeedPairCoverEliminateBlockOrderNative

namespace CanonicalResidual.WideRelativeCompletion.Articulation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineAbsorption (State)
open Entry.Exterior (Batch collect collect_poly)
open SameScopeTrim (Names)
open Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso (regions regions_poly)

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev Nss := encList Ns
private abbrev R := BatchBinary.encRow
private abbrev Rs := encList R
private abbrev Rep := encPair Ns (encPair Rs Rs)
private abbrev Reps := encList Rep
private abbrev C := encCNF
private abbrev T := encPair C Reps
private abbrev G := XORSAT.encoding
private abbrev M := encPair G C
private abbrev D := encPair N Nss
private abbrev Ds := encList D
private abbrev O := encOption B
private abbrev Os := encList O

set_option maxHeartbeats 1600000

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem catalogue_for_poly : ComputableInPolyTime catalogueFor C Ds := by
  let Q := encPair C N
  let U := encPair encUnary Ds
  let each : ComputableInPolyTime (fun q : CNF Nat × Nat => (q.2,Cut.regions q)) Q D :=
    (snd C N).prod Cut.regions_poly
  let offers := mapWithInput (f := fun f v => (v,Cut.regions (f,v)))
    (CNF.computableInPolyTime_distinctVars N) each
  let original := (length_list Ns).comp regions_poly
  let many := (length_list Ns).comp (snd U D).snd'
  let test := unary_lt' (fst U D).fst' many
  let keep := filterWithInput (test := fun (q : Nat × List Proposal) (p : Proposal) =>
    Decidable.decide (q.1 < p.2.length))
    (snd encUnary Ds) test
  exact keep.comp (original.prod offers)

theorem catalogue_poly : ComputableInPolyTime catalogue T Ds :=
  catalogue_for_poly.comp Components.scaffold_poly

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem in_phase_poly (rankCap : Nat) (bit : Bool) : ComputableInPolyTime
    (fun q : Batch × Proposal => inPhase rankCap q.1 q.2 bit) (encPair T D) O := by
  let proposal := snd T D
  let phase := (SharedPivot.phase_poly bit).comp ((fst T D).prod proposal.fst')
  let layout := cons' (const (encOut := Ns) []) proposal.snd'
  exact (Components.solve_with_poly rankCap).comp (phase.prod layout)

theorem try_plan_poly (rankCap : Nat) :
    ComputableInPolyTime (fun q : Batch × Proposal => tryPlan rankCap q.1 q.2) (encPair T D) O :=
  Disjoin.either_poly.comp (cons' (in_phase_poly rankCap false)
    (cons' (in_phase_poly rankCap true) (const (encOut := Os) [])))

theorem scan_poly (rankCap : Nat) : ComputableInPolyTime (scan rankCap) T O :=
  findSome_poly catalogue_poly (try_plan_poly rankCap)

theorem decide_poly (rankCap : Nat) : ComputableInPolyTime (decide rankCap) T O :=
  BinaryTorsoPath.Mixed.orElse_poly (scan_poly rankCap) (Components.decide_poly rankCap)

theorem attempt_poly (rankCap phaseCap : Nat) : ComputableInPolyTime (attempt rankCap phaseCap) M O :=
  (optionElimWithInput (body := fun (_ : State) q => decide rankCap q)
    (collect_poly rankCap phaseCap) (const (encOut := O) none)
    ((decide_poly rankCap).comp (snd M T))).of_enc_eq
    (fun s => by unfold attempt; cases collect rankCap phaseCap s <;> rfl)

end CanonicalResidual.WideRelativeCompletion.Articulation
