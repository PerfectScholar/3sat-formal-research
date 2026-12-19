import ResidualImplicationPairRepairNative
import ResidualPrivateLinkCoreRepair

namespace CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure.Witness.Repair.Batch

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxRecDepth 5000
set_option maxHeartbeats 950000

attribute [local irreducible] ComputableInPolyTime TwoSAT.solve checkPair Repair.probe Repair.run

def probePair (f g : CNF Nat) (c : Clause Nat) : Bool := checkPair f (Witness.clean (prepared f g c))

def finishPair (f g : CNF Nat) : Option Bool :=
  if !TwoSAT.solve g then some false
  else if (pool f).any (probePair f g) then some true else none

def runPair (f : CNF Nat) : Option Bool :=
  if probePair f [] [] then some true else finishPair f (close f)

theorem runPair_exact {f : CNF Nat} {b : Bool} (answer : runPair f = some b) : b = true ↔ f.Satisfiable := by
  cases hit : probePair f [] [] with
  | true =>
    have yes : true = b := by simpa [runPair,hit] using answer
    simp [← yes,checkPair_sound hit]
  | false =>
    have ending : finishPair f (close f) = some b := by simpa [runPair,hit] using answer
    cases live : TwoSAT.solve (close f) with
    | false =>
      have old : Repair.finish f (close f) = some b := by
        simpa [Repair.finish,finishPair,live] using ending
      exact Repair.finish_exact (rounds_width f _) (fun _ model => rounds_sound model _) old
    | true =>
      cases any : (pool f).any (probePair f (close f)) with
      | false => simp [finishPair,live,any] at ending
      | true =>
        obtain ⟨c,_,found⟩ := List.any_eq_true.mp any
        have yes : true = b := by simpa [finishPair,live,any] using ending
        simp [← yes,checkPair_sound found]

theorem runPair_extends {f : CNF Nat} {b : Bool} (old : Repair.run f = some b) : runPair f = some b := by
  cases hit : probePair f [] [] with
  | true => simp [runPair,hit,(Repair.run_exact old).mpr (checkPair_sound hit)]
  | false =>
    have earlier : Repair.probe f [] [] = false := Bool.eq_false_of_not_eq_true
      (fun yes => Bool.false_ne_true (hit.symm.trans
        (checkPair_extends (by simpa only [Repair.probe] using yes))))
    have ending : Repair.finish f (close f) = some b := by
      simpa only [Repair.run,earlier,Bool.false_eq_true,ite_false] using old
    cases live : TwoSAT.solve (close f) with
    | false => simpa [runPair,hit,finishPair,Repair.finish,live] using ending
    | true =>
      cases any : (pool f).any (Repair.probe f (close f)) with
      | false => simp [Repair.finish,live,any] at ending
      | true =>
        obtain ⟨c,used,found⟩ := List.any_eq_true.mp any
        have ready : Repair.check f (Witness.clean (prepared f (close f) c)) = true := by
          simpa only [Repair.probe] using found
        have gained : (pool f).any (probePair f (close f)) = true :=
          List.any_eq_true.mpr ⟨c,used,checkPair_extends ready⟩
        simpa [runPair,hit,finishPair,Repair.finish,live,any,gained] using ending

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev B := encBool
private abbrev O := encOption B
private abbrev P := encPair C C

attribute [local irreducible] Witness.clean prepared in
theorem probePair_poly : ComputableInPolyTime (fun x : (CNF Nat × CNF Nat) × Clause Nat => probePair x.1.1 x.1.2 x.2)
    (encPair P R) B :=
  checkPair_poly.comp ((fst P R).fst'.prod (Witness.clean_poly.comp prepared_poly))

attribute [local irreducible] probePair pool in
theorem finishPair_poly : ComputableInPolyTime (fun x : CNF Nat × CNF Nat => finishPair x.1 x.2) P O := by
  let found := anyWithInput (test := fun (x : CNF Nat × CNF Nat) r => probePair x.1 x.2 r)
    (pool_poly.comp (fst C C)) probePair_poly
  let blocked := bool_not.comp (TwoSAT.computableInPolyTime_solve.comp (snd C C))
  exact ite' blocked (const (some false)) (ite' found (const (some true)) (const none))

attribute [local irreducible] probePair close finishPair in
theorem runPair_poly : ComputableInPolyTime runPair C O := by
  let ready := probePair_poly.comp ((id'.prod (const ([] : CNF Nat))).prod (const ([] : Clause Nat)))
  exact ite' ready (const (some true)) (finishPair_poly.comp (id'.prod close_poly))

end CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure.Witness.Repair.Batch

namespace CanonicalResidual.PrivateLinkComponents.Projection.Saturation.Core.Recovered.BatchRepair

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PinSummary.ExteriorScope
open PinSummary.ExteriorScope.GuardMiddleCut
open SharedBinaryProbeClosure.Witness.Repair.Batch (runPair runPair_exact runPair_extends runPair_poly)

set_option maxHeartbeats 950000
set_option maxRecDepth 5000
attribute [local irreducible] ComputableInPolyTime Recovered.recover runPair Saturation.run

private abbrev C := encCNF
private abbrev B := encBool
private abbrev O := encOption B

def recovered (cap : Nat) (f : CNF Nat) : Option Bool := (Recovered.recover cap f).bind runPair

theorem recovered_sourceImage (f : CNF Nat) : recovered 0 (sourceImage f) = runPair (Barrier.source f) := by
  simp only [recovered,Recovered.recover_sourceImage,Option.bind_some]

def run (f : CNF Nat) : Option Bool := (recovered 0 f).orElse (fun _ => Saturation.run f)

theorem run_exact {f : CNF Nat} {b : Bool} (hit : run f = some b) : b = true ↔ f.Satisfiable := by
  cases h : Recovered.recover 0 f with
  | none => exact Saturation.run_exact (by simpa [run,recovered,h] using hit)
  | some g =>
    cases pair : runPair g with
    | none => exact Saturation.run_exact (by simpa [run,recovered,h,pair] using hit)
    | some value =>
      have result : runPair g = some b := by simpa [run,recovered,h,pair] using hit
      exact (runPair_exact result).trans (Recovered.recover_sound h).symm

theorem run_extends {f : CNF Nat} {b : Bool} (old : Recovered.Repair.run f = some b) : run f = some b := by
  cases h : Recovered.recover 0 f with
  | none => simpa [run,recovered,Recovered.Repair.run,Recovered.Repair.runRecovered,h] using old
  | some g =>
    cases base : SharedBinaryProbeClosure.Witness.Repair.run g with
    | some value =>
      simp [run,recovered,h,runPair_extends base]
      simpa [Recovered.Repair.run,Recovered.Repair.runRecovered,h,base] using old
    | none =>
      cases pair : runPair g with
      | none => simpa [run,recovered,Recovered.Repair.run,Recovered.Repair.runRecovered,h,base,pair] using old
      | some value =>
        have current : run f = some value := by simp [run,recovered,h,pair]
        have agree := Bool.eq_iff_iff.mpr ((run_exact current).trans (Recovered.Repair.run_exact old).symm)
        exact current.trans (congrArg some agree)

theorem recovered_poly (cap : Nat) : ComputableInPolyTime (recovered cap) C O := by
  let result := optionElimWithInput (body := fun (_ : CNF Nat) g => runPair g)
    (Recovered.recover_poly cap) (const (none : Option Bool)) (runPair_poly.comp (snd C C))
  exact result.of_enc_eq (fun f => by cases h : Recovered.recover cap f <;> simp [recovered,h])

attribute [local irreducible] recovered in
theorem run_poly : ComputableInPolyTime run C O := by
  let result := optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    (recovered_poly 0) Saturation.run_poly ((optionSome B).comp (snd C B))
  exact result.of_enc_eq (fun f => by cases h : recovered 0 f <;> simp [run,h])

end CanonicalResidual.PrivateLinkComponents.Projection.Saturation.Core.Recovered.BatchRepair
