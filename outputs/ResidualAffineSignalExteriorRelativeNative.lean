import ResidualAffineSignalExteriorRelative
import ResidualAffineSignalExteriorPeelNative

namespace CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (Names outsideRows_poly)
open FreeProjection (Formula)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context
  (Phases rowYes hull row_yes_poly hull_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank
  (sites_poly prepare replies positives prepare_poly replies_poly positives_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents (localState)
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets
  (present_poly)

set_option maxRecDepth 6200
set_option maxHeartbeats 2100000

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev V := encList N
private abbrev G := XORSAT.encoding
private abbrev E := encAffineEquation N
private abbrev M := encPair G C
private abbrev P := encPair V C
private abbrev K := encPair M V
private abbrev O := encOption B
private abbrev Ps := encList R
private abbrev J := encPair V (encPair Ps Ps)
private abbrev OptR := encOption R
private abbrev Choices := encList OptR
private abbrev OptC := encOption C

theorem veto_poly : ComputableInPolyTime veto (encPair C R) OptR := by
  let x := fst (encPair C R) R
  let r := snd (encPair C R) R
  exact findWithInput (test := fun (p : CNF Nat × Pins) r => !rowYes p.2 r)
    (fst C R) (bool_not.comp (row_yes_poly.comp (x.snd'.prod r)))

private theorem vetoes_poly : ComputableInPolyTime vetoes J Choices := by
  let data := encPair Ps Ps
  let q := fst data R
  let row := snd data R
  let rejected := filterWithInput (test := fun (p : Phases × Phases) row => !p.2.contains row)
    (fst Ps Ps) (bool_not.comp (contains q.snd' row))
  let positive := (snd V data).snd'
  let shared := hull_poly.comp ((fst V data).prod positive)
  let input := encPair C Ps
  let cur := fst input R
  let phase := snd input R
  let collect := mapWithInput (f := fun (p : CNF Nat × Phases) pins => veto (p.1,pins))
    (snd C Ps) (veto_poly.comp (cur.fst'.prod phase))
  exact collect.comp (shared.prod (rejected.comp (snd V data)))

theorem compact_poly : ComputableInPolyTime compact J OptC := by
  let all := allWithInput (test := fun (_ : List (Option (Clause Nat))) x => x.isSome)
    (id' (encIn := Choices)) (optionIsSome (snd Choices OptR))
  let result := (optionSome C).comp (present_poly R)
  exact (all.ite result (const none)).comp vetoes_poly

private theorem fromPhases_poly (k : Nat) :
    ComputableInPolyTime (fromPhases k) (encPair M (encPair V Ps)) OptC := by
  let answers := encList (encPair R O)
  let pair := encPair V Ps
  let localQ := fst M pair
  let info := snd M pair
  let saved := prepare_poly.comp (localQ.prod info.fst')
  let tested := (replies_poly k).comp (saved.prod info.snd')
  let all := allWithInput (test := fun (_ : State × Names × Phases) r => r.2.isSome)
    tested (optionIsSome (snd (encPair M pair) (encPair R O)).snd')
  let results := positives_poly.comp tested
  let summarize := compact_poly.comp (info.fst'.prod (info.snd'.prod results))
  exact (all.ite summarize (const none)).of_enc_eq (fun _ => rfl)

theorem inspect_poly (k : Nat) :
    ComputableInPolyTime (fun p : CNF Nat × State × Names => inspect k p.1 p.2.1 p.2.2)
      (encPair C K) OptC := by
  let input := encPair C K
  let base := fst C K
  let localQ := snd C K
  let phases := ProjectedPins.run_poly.comp ((base.prod (const (encOut := encUnary) 4)).prod localQ.snd')
  let saved := fst input Ps
  let rows := snd input Ps
  let finish := (fromPhases_poly k).comp (saved.snd'.fst'.prod (saved.snd'.snd'.prod rows))
  exact (optionElimWithInput (body := fun (p : CNF Nat × State × Names) ps => fromPhases k (p.2.1,p.2.2,ps))
    phases (const none) finish).of_enc_eq (fun p => by
    cases h : ProjectedPins.run (p.1,4) p.2.2 <;>
      simp only [inspect,Function.comp_apply,h,Option.bind_none,Option.bind_some,
        Option.elim_none,Option.elim_some])

private theorem offer_poly (k : Nat) :
    ComputableInPolyTime (fun p : State × Names => offer k p.1 p.2) K (encOption P) := by
  let ctx := fst M V
  let b := snd M V
  let localQ := local_poly
  let base := outsideRows_poly.comp (ctx.snd'.prod b)
  let result := (inspect_poly k).comp (base.prod (localQ.prod ports_poly))
  let kept := (optionSome P).comp ((fst K C).snd'.prod (snd K C))
  let report := optionElimWithInput (body := fun (p : State × Names) g => some (p.2,g))
    result (const none) kept
  let empty := (listIsEmpty' E).comp localQ.fst'
  exact (empty.ite (const none) report).of_enc_eq (fun p => by
    simp only [offer,Function.comp_apply]
    split
    · rfl
    · cases inspect k (TwoTerminal.outsideRows p.1.2 p.2) (localState p.1 p.2) (ports p.1 p.2) <;> rfl)

theorem select_poly (k : Nat) : ComputableInPolyTime (select k) M (encOption P) :=
  (fits_poly.comp (snd G C)).ite
    (findSome_poly (offer := offer k) (sites_poly.comp (fst G C)) (offer_poly k)) (const none)

theorem step_poly (k : Nat) : ComputableInPolyTime (step k) M M :=
  (optionElimWithInput (body := replace) (select_poly k) id' replace_poly).of_enc_eq
    (fun s => by unfold step; cases select k s <;> rfl)

theorem step_growth {k : Nat} {original s : State} (scope : s.2.vars ⊆ original.2.vars) :
    (M (step k s)).length ≤ (M s).length + growth original := by
  cases found : select k s with
  | none => simp [step,found]
  | some p =>
    have thin := select_thin found
    obtain ⟨b,_,g,rfl,_,hit⟩ := select_data found
    obtain ⟨count,shape⟩ := replacement_shape thin hit
    simpa only [step,found,Option.elim_some] using
      (replace_growth scope (count.trans (by decide : 4 ≤ 21)) shape)

theorem close_poly (k : Nat) : ComputableInPolyTime (close k) M M :=
  repeat_poly (step_poly k) (step_vars k) (fun _ _ => step_growth)

theorem solve_poly (k : Nat) : ComputableInPolyTime (solve k) M O :=
  (fits_poly.comp (snd G C)).ite (finish_poly.comp (close_poly k)) (const none)

theorem solveSignals_poly (k : Nat) :
    ComputableInPolyTime (solveSignals k) (encCNFOver (encList encNat)) O :=
  (solve_poly k).comp compile_poly

end CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative
