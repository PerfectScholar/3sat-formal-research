import ResidualScopeGuardWitnessPropagationPrivateSplitJointComponentCuts
import ResidualScopeGuardWitnessPropagationPrivateSplitJointUnitNative
import ResidualScopeGuardFactorNative

/-! Charge discovery and propagation, the scan of pivot names, and both
restricted recursive calls for every tested pivot. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.ComponentCuts

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1000000

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev N := encNat
private abbrev B := encBool
private abbrev O := encOption B

private theorem orElse_poly (f g : Solver) (hf : ComputableInPolyTime f C O)
    (hg : ComputableInPolyTime g C O) :
    ComputableInPolyTime (fun x => (f x).orElse (fun _ => g x)) C O := by
  have code := optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    hf hg ((optionSome B).comp (snd C B))
  exact code.of_enc_eq (fun x => by cases f x <;> rfl)

theorem base_poly : ComputableInPolyTime base C O :=
  orElse_poly _ _ Unit.finish_poly GuardFactor.finish_poly

private theorem branchAnswer_poly :
    ComputableInPolyTime branchAnswer (encPair O O) O := by
  let l := fst O O
  let r := snd O O
  let yes := const (encIn := encPair O O) (encOut := O) (some true)
  let no := const (encIn := encPair O O) (encOut := O) (some false)
  exact (bool_or' (beq l yes) (beq r yes)).ite yes
    ((bool_and' (beq l no) (beq r no)).ite no (const none))

theorem cut_poly {probe : Solver} (code : ComputableInPolyTime probe C O) :
    ComputableInPolyTime (fun p : CNF Nat × Nat => cut probe p.1 p.2) (encPair C N) O := by
  let f := fst C N
  let v := snd C N
  have pin (b : Bool) : ComputableInPolyTime (fun p : CNF Nat × Nat => p.1.restrict p.2 b) (encPair C N) C :=
    TwoTerminal.restrict_poly.comp (f.prod (v.prod (const (encOut := B) b)))
  exact branchAnswer_poly.comp ((code.comp (pin false)).prod (code.comp (pin true)))

private theorem choose_poly : ComputableInPolyTime choose (encList O) O := by
  let e := encList O
  have found := findWithInput (test := fun (_ : List (Option Bool)) v => v.isSome)
    id' (optionIsSome (snd e O))
  have code := optionElimWithInput (body := fun (_ : List (Option Bool)) a => a)
    found (const none) (snd e O)
  apply code.of_enc_eq
  intro f
  change O ((f.find? Option.isSome).join) = O ((f.find? Option.isSome).elim none id)
  cases f.find? Option.isSome <;> rfl

theorem alternatives_poly {probe : Solver} (code : ComputableInPolyTime probe C O) :
    ComputableInPolyTime (alternatives probe) C (encList O) :=
  mapWithInput (f := cut probe) (CNF.computableInPolyTime_distinctVars N) (cut_poly code)

theorem local_poly {probe : Solver} (code : ComputableInPolyTime probe C O) :
    ComputableInPolyTime (localCheck probe) C O :=
  orElse_poly _ _ base_poly (choose_poly.comp (alternatives_poly code))

theorem factor_poly {probe : Solver} (code : ComputableInPolyTime probe C O) :
    ComputableInPolyTime (factor probe) C O := by
  have tag : ComputableInPolyTime (fun r : Clause Nat => (([],r) : GuardComponents.Row)) R (encPair R R) :=
    (const (encOut := R) []).prod (id' (encIn := R))
  have blocks := GuardComponents.splitComponents_poly.comp (map tag)
  have tests := map (code.comp (map (snd R R)))
  exact GuardFactor.collect_poly.comp ((tests.comp blocks).comp Probe.unit_poly)

theorem solve_poly (k : Nat) : ComputableInPolyTime (solve k) C O := by
  induction k with
  | zero => exact factor_poly base_poly
  | succ k ih => exact factor_poly (local_poly ih)

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.ComponentCuts
