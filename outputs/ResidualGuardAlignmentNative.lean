import ResidualGuardCanonical
import ResidualSignedIncidenceNative

/-! Charge orientation discovery, all four trials, certification and residual preparation. -/
namespace CanonicalResidual.GuardAlignment

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SignedIncidence

private abbrev encNames := encList encNat
private abbrev encRow := BatchBinary.encRow
private abbrev encConfig := encPair encCNF encNames

private theorem missing_poly : ComputableInPolyTime missing encCNF encNames := by
  have seen := (CNF.computableInPolyTime_vars encNat).comp crossRows_poly
  exact filterWith (bool_not.comp UniformAutarky.member_poly) seen
    (CNF.computableInPolyTime_distinctVars encNat)

theorem choices_poly : ComputableInPolyTime choices encCNF (encList encNames) := by
  have prefixNames := listTakeWithInput missing_poly (const 2)
  have singleton : ComputableInPolyTime (fun v : Nat => [v]) encNat encNames := cons' id' (const [])
  have singletons := (map singleton).comp prefixNames
  exact cons' (const []) (listAppend' singletons (cons' prefixNames (const [])))

theorem positiveNames_poly : ComputableInPolyTime positiveNames encCNF encNames := by
  have each : ComputableInPolyTime (fun r : Clause Nat => (r.filter Prod.snd).map Prod.fst) encRow encNames :=
    (map (fst encNat encBool)).comp (filter (snd encNat encBool))
  have input : ComputableInPolyTime (fun f : CNF Nat => f) encCNF (encList encRow) := id'
  exact flatMapWithInput (f := fun (_ : CNF Nat) r => (r.filter Prod.snd).map Prod.fst) input
    (each.comp (snd encCNF encRow))

theorem certified_poly : ComputableInPolyTime certified encCNF encNames :=
  GuardDiscovery.safe_poly.ite GuardDiscovery.marked_poly (const [])

private theorem trial_poly :
    ComputableInPolyTime (fun p : CNF Nat × List Nat => trial p.1 p.2) encConfig encNames := by
  let enc := encPair encNames encNames
  let lists := fst enc encNat
  let name := snd enc encNat
  have reading : ComputableInPolyTime (fun p : (List Nat × List Nat) × Nat =>
      p.1.1.contains p.2 || p.1.2.contains p.2) (encPair enc encNat) encBool :=
    bool_or.comp ((UniformAutarky.member_poly.comp (lists.fst'.prod name)).prod
      (UniformAutarky.member_poly.comp (lists.snd'.prod name)))
  have f := fst encCNF encNames
  have evidence := (positiveNames_poly.comp crossRows_poly).comp f
  have flip := (PolarityChange.formula_poly
    (mask := fun (p : List Nat × List Nat) v => p.1.contains v || p.2.contains v) reading).comp
      ((evidence.prod (snd encCNF encNames)).prod f)
  exact certified_poly.comp flip

theorem step_poly : ComputableInPolyTime step encCNF encCNF := by
  have trials := flatMapWithInput (f := trial) choices_poly trial_poly
  have names := listAppend' certified_poly trials
  exact UniformAutarky.erase_poly.comp (id'.prod names)

theorem tryAligned_poly : ComputableInPolyTime tryAligned encCNF (encOption encBool) := by
  have width : ComputableInPolyTime BinaryLookahead.widthTest encCNF encBool := by
    unfold BinaryLookahead.widthTest
    fun_prop
  exact width.ite (AutarkyProfile.tryUnique_poly.comp step_poly) (const (some false))

end CanonicalResidual.GuardAlignment

#print axioms CanonicalResidual.GuardAlignment.step_poly
#print axioms CanonicalResidual.GuardAlignment.tryAligned_poly
