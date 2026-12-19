import ResidualAffineSignalExteriorOneSignalAdvance
import ResidualAffineSignalExteriorParityClosureNative

namespace CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.OneSignal

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open FreeProjection (Formula)
open TwoTerminal (Names outsideRows_poly)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context (Phases)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank
  (sites_poly prepare replies positives prepare_poly replies_poly positives_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open ParityCut (PhaseInput InspectInput)

set_option maxRecDepth 7600
set_option maxHeartbeats 3500000

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev V := encList N
private abbrev G := XORSAT.encoding
private abbrev M := encPair G C
private abbrev OO := encOption M
private abbrev O := encOption B
private abbrev Ps := encList R
private abbrev Bank := encList Ps
private abbrev J := encPair V (encPair Ps Ps)
private abbrev I := encPair N J
private abbrev Z := encPair V Ps
private abbrev PhaseEnc := encPair N (encPair M (encPair V Ps))
private abbrev InspectEnc := encPair C (encPair N (encPair M V))
private abbrev Site := encPair M V
private abbrev PacketEnc := encPair V M

theorem both_poly : ComputableInPolyTime both (encPair N Ps) Ps := by
  let arg := fst (encPair N Ps) R
  let row := snd (encPair N Ps) R
  let run (b : Bool) := mapWithInput (f := fun (q : Nat × Phases) p => put q.1 b p)
    (snd N Ps) (cons' (arg.fst'.prod (const (encOut := B) b)) row)
  exact listAppend' (run false) (run true)

theorem extend_poly : ComputableInPolyTime extend (encPair N (encPair R Bank)) Bank := by
  let E := encPair N (encPair R Bank)
  let arg := fst E Ps
  let row := snd E Ps
  let run (b : Bool) := mapWithInput (f := fun (q : Nat × Pins × List Phases) ps => put q.1 b q.2.1 :: ps)
    (snd N (encPair R Bank)).snd' (cons' (cons' (arg.fst'.prod (const (encOut := B) b)) arg.snd'.fst') row)
  exact listAppend' (run false) (run true)

theorem witnesses_poly (cap : Nat) : ComputableInPolyTime (witnesses cap) (encPair N Ps) Bank := by
  let empty := listIsEmpty' R |>.comp (snd N Ps)
  let single := const (encIn := encPair N Ps) (encOut := Bank) ([[]] : List Phases)
  induction cap with
  | zero => exact empty.ite single (const [])
  | succ cap ih =>
    let ps := snd N Ps
    let head := (ComputableInPolyTime.headD (encA := R) (encL := Ps) []).comp ps
    let tail := ih.comp ((fst N Ps).prod ((listTail R).comp ps))
    exact empty.ite single (extend_poly.comp ((fst N Ps).prod (head.prod tail)))

private theorem rejected_poly : ComputableInPolyTime rejected (encPair Ps Ps) Ps := by
  let ctx := fst (encPair Ps Ps) R
  exact filterWithInput (test := fun (q : Phases × Phases) p => !q.2.contains p)
    (fst Ps Ps) (bool_not.comp (contains ctx.snd' (snd (encPair Ps Ps) R)))

private theorem trial_poly : ComputableInPolyTime (fun q : Trial × Phases => trial q.1 q.2) (encPair Z Ps) OO := by
  let task := fst Z Ps
  let chosen := snd Z Ps
  exact summarize_poly.comp (task.fst'.prod ((listAppend' chosen task.snd').prod chosen))

private def boundedTrial : Nat → Trial × List Phases → Option State
  | 0, _ => none
  | fuel+1, q => if q.2.isEmpty then none else
      (trial q.1 (q.2.headD [])).elim (boundedTrial fuel (q.1,q.2.tail)) some

private theorem boundedTrial_exact (fuel : Nat) (task : Trial) (bank : List Phases) (bound : bank.length ≤ fuel) :
    boundedTrial fuel (task,bank) = bank.findSome? (trial task) := by
  induction fuel generalizing bank with
  | zero => have empty := List.length_eq_zero_iff.mp (Nat.le_zero.mp bound); simp [empty,boundedTrial]
  | succ fuel ih =>
    cases bank with
    | nil => rfl
    | cons a rest =>
      have smaller : rest.length ≤ fuel := Nat.le_of_succ_le_succ bound
      cases found : trial task a <;> simp [boundedTrial,found,ih rest smaller]

private theorem boundedTrial_poly (fuel : Nat) : ComputableInPolyTime (boundedTrial fuel) (encPair Z Bank) OO := by
  induction fuel with
  | zero => exact const none
  | succ fuel ih =>
    let task := fst Z Bank
    let bank := snd Z Bank
    let empty := (listIsEmpty' Ps).comp bank
    let head := (ComputableInPolyTime.headD (encA := Ps) (encL := Bank) []).comp bank
    let first := trial_poly.comp (task.prod head)
    let rest := ih.comp (task.prod ((listTail Ps).comp bank))
    let branch := optionElimWithInput (body := fun (_ : Trial × List Phases) g => some g)
      first rest ((optionSome M).comp (snd (encPair Z Bank) M))
    exact (empty.ite (const none) branch).of_enc_eq (fun _ => rfl)

theorem search_poly (cap : Nat) : ComputableInPolyTime (search cap) I OO := by
  let h := fst N J
  let q := snd N J
  let task := (cons' h q.fst').prod (both_poly.comp (h.prod (rejected_poly.comp q.snd')))
  let ideas := (witnesses_poly cap).comp (h.prod q.snd'.snd')
  have prepared : ComputableInPolyTime (fun q : Input =>
      ((q.1 :: q.2.1,both (q.1,rejected q.2.2)),witnesses cap (q.1,q.2.2.2))) I (encPair Z Bank) :=
    task.prod ideas
  refine ((boundedTrial_poly (2 ^ cap)).comp prepared).of_enc_eq ?_
  intro q
  unfold search
  simp only [Function.comp_apply]
  rw [boundedTrial_exact _ _ _ (witnesses_count q.1 cap q.2.2.2)]

theorem summarizeWithSignal_poly : ComputableInPolyTime summarizeWithSignal I OO :=
  (optionElimWithInput (body := fun (_ : Input) g => some g)
    ParityCut.summarizeWithParity_poly (search_poly 7) ((optionSome M).comp (snd I M))).of_enc_eq
      (fun q => by cases found : ParityCut.summarizeWithParity q <;> simp [summarizeWithSignal,found])

theorem summarizeAnswered_poly (k : Nat) : ComputableInPolyTime (summarizeAnswered k) PhaseEnc OO := by
  let tail := snd N (encPair M (encPair V Ps))
  let answers := (replies_poly k).comp ((prepare_poly.comp (tail.fst'.prod tail.snd'.fst')).prod tail.snd'.snd')
  let all := allWithInput (test := fun (_ : PhaseInput) point => point.2.isSome)
    answers (optionIsSome (snd PhaseEnc (encPair R O)).snd')
  let arg := (fst N (encPair M (encPair V Ps))).prod (tail.snd'.fst'.prod (tail.snd'.snd'.prod (positives_poly.comp answers)))
  exact (all.ite (summarizeWithSignal_poly.comp arg) (const none)).of_enc_eq (fun _ => rfl)

theorem inspect_poly (k : Nat) : ComputableInPolyTime (inspect k) InspectEnc OO := by
  let tail := snd C (encPair N (encPair M V))
  let phases := ProjectedPins.run_poly.comp
    (((fst C (encPair N (encPair M V))).prod (const (encOut := encUnary) 7)).prod tail.snd'.snd')
  let ctx := (fst InspectEnc Ps).snd'
  let next := (summarizeAnswered_poly k).comp (ctx.fst'.prod (ctx.snd'.fst'.prod (ctx.snd'.snd'.prod (snd InspectEnc Ps))))
  exact (optionElimWithInput (body := fun (q : InspectInput) ps => summarizeAnswered k (q.2.1,q.2.2.1,q.2.2.2,ps))
    phases (const none) next).of_enc_eq (fun q => by
      cases h : ProjectedPins.run (q.1,7) q.2.2.2 <;> simp [inspect,Function.comp_apply,h])

private theorem offer_poly (k : Nat) :
    ComputableInPolyTime (fun q : State × Names => offer k q.1 q.2) Site (encOption PacketEnc) := by
  let b := snd M V
  let old := outsideRows_poly.comp ((fst M V).snd'.prod b)
  let head := (ComputableInPolyTime.headD (encA := N) (encL := V) 0).comp b
  let query := old.prod (head.prod (ExteriorPeel.local_poly.prod ExteriorPeel.ports_poly))
  let tested := (inspect_poly k).comp query
  let result := optionMapWithInput (f := fun (q : State × Names) g => (q.2,g))
    tested ((fst Site M).snd'.prod (snd Site M))
  let long := binary_le' (const (encOut := N) 2) (length_list_binary' b)
  exact (long.ite result (const none)).of_enc_eq
    (fun q => by by_cases h : 2 ≤ q.2.length <;> simp [offer,Function.comp_apply,h])

theorem select_poly (k : Nat) : ComputableInPolyTime (select k) M (encOption PacketEnc) :=
  (ExteriorPeel.fits_poly.comp (snd G C)).ite
    (findSome_poly (offer := offer k) (sites_poly.comp (fst G C)) (offer_poly k)) (const none)

theorem advance_poly (k : Nat) : ComputableInPolyTime (advance k) M OO :=
  optionMapWithInput (f := replaceMixed) (select_poly k) MixedSummary.replaceMixed_poly

theorem solveClosed_poly (k rank : Nat) : ComputableInPolyTime (solveClosed k rank) M O := by
  let next := (MixedSummary.finishMixed_poly k rank).comp (snd M M)
  let fallback := optionElimWithInput (body := fun (_ : State) t => finishMixed k rank t)
    (advance_poly k) (const none) next
  exact BinaryTorsoPath.Mixed.orElse_poly (ParityCut.Closure.solveClosed_poly k rank)
    (fallback.of_enc_eq (fun s => by cases advance k s <;> rfl))

theorem solve_poly (k rank : Nat) : ComputableInPolyTime (solve k rank) M O :=
  (ExteriorPeel.fits_poly.comp (snd G C)).ite ((solveClosed_poly k rank).comp (Relative.close_poly k)) (const none)

theorem solveSignals_poly (k rank : Nat) :
    ComputableInPolyTime (solveSignals k rank) (encCNFOver (encList encNat)) O :=
  (solve_poly k rank).comp compile_poly

end CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.OneSignal
