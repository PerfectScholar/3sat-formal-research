import ResidualAffineSignalExteriorMixed
import ResidualAffineSignalExteriorAffineHullNative
import ResidualColourSignedPairProjectionNative

namespace CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin TwoTerminal
open FreeProjection (Formula)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context
  (Phases hull_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank
  (sites_poly prepare replies positives prepare_poly replies_poly positives_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets
  (present_poly)
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents
  (localState)

set_option maxRecDepth 6600
set_option maxHeartbeats 1600000

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev V := encList N
private abbrev E := encAffineEquation N
private abbrev G := XORSAT.encoding
private abbrev M := encPair G C
private abbrev OO := encOption M
private abbrev X := encSum E R
private abbrev OptX := encOption X
private abbrev Choices := encList OptX
private abbrev Ps := encList R
private abbrev J := encPair V (encPair Ps Ps)
private abbrev K := encPair M V
private abbrev PacketEnc := encPair V M
private abbrev O := encOption B

private theorem affineTest_poly : ComputableInPolyTime affineTest (encPair R E) B := by
  let input := encPair R E
  let q := fst input N
  let vars := encAffineEquation_vars_polyTime N (snd R E)
  let weights := mapWithInput (f := fun (p : Pins × AffineEquation Nat) v => AffineHull.bit p.1 v)
    vars (AffineHull.bit_poly.comp (q.fst'.prod (snd input N)))
  let parity := ColourApexFold.SignedPairs.sum_bool_poly.comp weights
  let rhs := encAffineEquation_rhs_polyTime N (snd R E)
  exact beq parity rhs

private theorem choose_poly : ComputableInPolyTime choose (encPair M R) OptX := by
  let input := encPair M R
  let q := fst input E
  let e := snd input E
  let binary := veto_poly.comp ((fst M R).snd'.prod (snd M R))
  let other := findWithInput (test := fun (p : State × Pins) e => !affineTest (p.2,e))
    (fst M R).fst' (bool_not.comp (affineTest_poly.comp (q.snd'.prod e)))
  let aff := optionMapWithInput (f := fun (_ : State × Pins) e => Sum.inl e)
    other ((sumInl E R).comp (snd input E))
  let clause := (optionSome X).comp ((sumInr E R).comp (snd input R))
  exact (optionElimWithInput (body := fun (_ : State × Pins) r => some (Sum.inr r))
    binary aff clause).of_enc_eq (fun p => by
      cases h : veto (p.1.2,p.2) <;> simp only [choose,Function.comp_apply,h,Option.elim_none,Option.elim_some])

private theorem chooseAll_poly : ComputableInPolyTime chooseAll J Choices := by
  let both := encPair Ps Ps
  let tail := snd V both
  let input := fst both R
  let row := snd both R
  let rejectedTime := filterWithInput (test := fun (p : Phases × Phases) r => !p.2.contains r)
    (fst Ps Ps) (bool_not.comp (contains input.snd' row))
  let pool := (AffineHull.equations_poly.prod hull_poly).comp ((fst V both).prod tail.snd')
  let job := fst (encPair M Ps) R
  let pin := snd (encPair M Ps) R
  let result := mapWithInput (f := fun (q : State × Phases) p => choose (q.1,p))
    (snd M Ps) (choose_poly.comp (job.fst'.prod pin))
  exact result.comp (pool.prod (rejectedTime.comp tail))

private theorem pickAffine_poly : ComputableInPolyTime pickAffine OptX (encOption E) :=
  (optionElimWithInput (body := fun (_ : Option Choice) x => x.getLeft?) (id' (encIn := OptX))
    (const none) (sumGetLeft? (snd OptX X))).of_enc_eq (fun o => by rcases o with _ | (_ | _) <;> rfl)

private theorem pickClause_poly : ComputableInPolyTime pickClause OptX (encOption R) :=
  (optionElimWithInput (body := fun (_ : Option Choice) x => x.getRight?) (id' (encIn := OptX))
    (const none) (sumGetRight? (snd OptX X))).of_enc_eq (fun o => by rcases o with _ | (_ | _) <;> rfl)

private theorem pack_poly : ComputableInPolyTime pack Choices M := by
  have e : ComputableInPolyTime (fun xs => xs.filterMap pickAffine) Choices G :=
    ((present_poly E).comp (ComputableInPolyTime.map pickAffine_poly)).of_enc_eq
      (fun _ => by simp only [Function.comp_apply,List.filterMap_map,id_eq]; rfl)
  have r : ComputableInPolyTime (fun xs => xs.filterMap pickClause) Choices C :=
    ((present_poly R).comp (ComputableInPolyTime.map pickClause_poly)).of_enc_eq
      (fun _ => by simp only [Function.comp_apply,List.filterMap_map,id_eq]; rfl)
  exact e.prod r

theorem summarize_poly : ComputableInPolyTime summarize J OO := by
  let all := allWithInput (test := fun (_ : List (Option Choice)) p => p.isSome)
    (id' (encIn := Choices)) (optionIsSome (snd Choices OptX))
  exact (all.ite ((optionSome M).comp pack_poly) (const none)).comp chooseAll_poly

private theorem fromPhases_poly (k : Nat) :
    ComputableInPolyTime (fromPhases k) (encPair M (encPair V Ps)) OO := by
  let pair := encPair V Ps
  let q := fst M pair
  let tail := snd M pair
  let work := (prepare_poly.comp (q.prod tail.fst')).prod tail.snd'
  let answers := (replies_poly k).comp work
  let all := allWithInput (test := fun (_ : State × Names × Phases) r => r.2.isSome)
    answers (optionIsSome (snd (encPair M pair) (encPair R O)).snd')
  let results := positives_poly.comp answers
  let summary := summarize_poly.comp (tail.fst'.prod (tail.snd'.prod results))
  exact (all.ite summary (const none)).of_enc_eq (fun _ => rfl)

theorem inspect_poly (k : Nat) :
    ComputableInPolyTime (fun p : CNF Nat × State × Names => inspect k p.1 p.2.1 p.2.2)
      (encPair C K) OO := by
  let arg := fst C K
  let tail := snd C K
  let phases := ProjectedPins.run_poly.comp ((arg.prod (const (encOut := encUnary) 4)).prod tail.snd')
  let q := fst (encPair C K) Ps
  let ps := snd (encPair C K) Ps
  let solve := (fromPhases_poly k).comp (q.snd'.fst'.prod (q.snd'.snd'.prod ps))
  exact (optionElimWithInput (body := fun (p : CNF Nat × State × Names) rows =>
    fromPhases k (p.2.1,p.2.2,rows)) phases (const none) solve).of_enc_eq (fun p => by
    cases h : ProjectedPins.run (p.1,4) p.2.2 <;>
      simp only [inspect,Function.comp_apply,h,Option.bind_none,Option.bind_some,Option.elim_none,Option.elim_some])

private theorem offer_poly (k : Nat) :
    ComputableInPolyTime (fun p : State × Names => offer k p.1 p.2) K (encOption PacketEnc) := by
  let s := fst M V
  let area := snd M V
  let base := outsideRows_poly.comp (s.snd'.prod area)
  let localQ := ExteriorPeel.local_poly
  let report := (inspect_poly k).comp (base.prod (localQ.prod ExteriorPeel.ports_poly))
  let save := ((fst K M).snd'.prod (snd K M))
  let map := optionMapWithInput (f := fun (p : State × Names) g => (p.2,g)) report save
  let empty := (listIsEmpty' E).comp localQ.fst'
  exact (empty.ite (const none) map).of_enc_eq (fun _ => rfl)

theorem select_poly (k : Nat) : ComputableInPolyTime (select k) M (encOption PacketEnc) :=
  (ExteriorPeel.fits_poly.comp (snd G C)).ite
    (findSome_poly (offer := offer k) (sites_poly.comp (fst G C)) (offer_poly k)) (const none)

theorem replaceMixed_poly :
    ComputableInPolyTime (fun p : State × MixedPacket => replaceMixed p.1 p.2) (encPair M PacketEnc) M := by
  let packet := snd M PacketEnc
  let outside := ExteriorPeel.retire_poly.comp ((fst M PacketEnc).prod packet.fst')
  exact (listAppend' outside.fst' packet.snd'.fst').prod (listAppend' outside.snd' packet.snd'.snd')

theorem advance_poly (k : Nat) : ComputableInPolyTime (advance k) M OO :=
  optionMapWithInput (f := replaceMixed) (select_poly k) replaceMixed_poly

theorem finishMixed_poly (k rank : Nat) : ComputableInPolyTime (finishMixed k rank) M O :=
  BinaryTorsoPath.Mixed.orElse_poly (Relative.solve_poly k) (AffineRelativeBasis.solveRank_poly rank)

theorem solveClosed_poly (k rank : Nat) : ComputableInPolyTime (solveClosed k rank) M O := by
  let handled := ((finishMixed_poly k rank).comp (snd M M))
  let fallback := optionElimWithInput
    (body := fun (_ : State) t => finishMixed k rank t)
    (advance_poly k) (const none) handled
  exact BinaryTorsoPath.Mixed.orElse_poly ExteriorPeel.finish_poly
    (fallback.of_enc_eq (fun s => by cases advance k s <;> rfl))

theorem solve_poly (k rank : Nat) : ComputableInPolyTime (solve k rank) M O :=
  (ExteriorPeel.fits_poly.comp (snd G C)).ite ((solveClosed_poly k rank).comp (Relative.close_poly k)) (const none)

theorem solveSignals_poly (k rank : Nat) :
    ComputableInPolyTime (solveSignals k rank) (encCNFOver (encList encNat)) O :=
  (solve_poly k rank).comp compile_poly

end CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary
