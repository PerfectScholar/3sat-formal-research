import ResidualScopeGuardWitnessPropagationPrivateSplitJointGroupsDecision
import ResidualTernaryTableNative

/-! Charge group discovery, all selected phases and the one shared implication build. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.Groups

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open GuardImplicationTable (Oracle encOracle build_poly)
open TernaryTable (Sample assignment samples)

set_option maxHeartbeats 1600000

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev N := encNat
private abbrev S := encList N
private abbrev Fs := encList C
private abbrev P := encPair encOracle (encPair C C)
private abbrev E := encPair encOracle (encPair C S)
private abbrev A := encPair E S
private abbrev W := encPair C encOracle
private abbrev T := encPair C R

theorem offers_poly (k : Nat) : ComputableInPolyTime (offers k) C Fs := by
  induction k with
  | zero => exact const ([[]] : List (CNF Nat))
  | succ k ih =>
    let Q := encPair C R
    have each := mapWithInput (encA := C) (encB := C) (f := fun (p : CNF Nat × Clause Nat) (g : CNF Nat) => p.2 :: g)
      (ih.comp (fst C R)) (cons' (fst Q C).snd' (snd Q C))
    have rows := flatMapWithInput (f := fun (f : CNF Nat) (r : Clause Nat) => (offers k f).map (r :: ·)) id' each
    exact cons' (const (encOut := C) []) rows

theorem signed_poly : ComputableInPolyTime signed (encPair S S) R := by
  let Q := encPair S S
  let v := snd Q N
  exact mapWithInput (f := fun (p : List Nat × Sample) v => (v,assignment p.2 v))
    (fst S S) (v.prod (contains (fst Q N).snd' v))

theorem prepare_poly : ComputableInPolyTime prepare P E := by
  let d := snd encOracle (encPair C C)
  exact (fst encOracle (encPair C C)).prod ((gather_poly.comp d).prod
    ((CNF.computableInPolyTime_distinctVars N).comp d.snd'))

theorem accepts_poly : ComputableInPolyTime accepts A encBool := by
  let state := fst E S
  let bits := snd E S
  let names := state.snd'.snd'
  have phase := signed_poly.comp (names.prod bits)
  have cached := pinOK_poly.comp (state.fst'.prod phase)
  have source := CNF.computableInPolyTime_eval (σ := fun (p : Ready × Sample) v => assignment p.2 v)
    state.snd'.fst' (contains (fst A N).snd' (snd A N))
  exact bool_and' source cached

theorem tested_poly (k : Nat) : ComputableInPolyTime (tested k) E encBool := by
  have sweep := (TernaryTable.samples_poly (3*k)).comp (snd encOracle (encPair C S)).snd'
  exact anyWithInput (test := fun (p : Ready) (bits : Sample) => accepts (p,bits)) sweep accepts_poly

theorem test_poly (k : Nat) : ComputableInPolyTime (test k) P encBool := (tested_poly k).comp prepare_poly

theorem withOracle_poly (k : Nat) : ComputableInPolyTime (withOracle k) W encBool := by
  let head := fst W C
  let part := snd W C
  have tests := (test_poly k).comp (head.snd'.prod (head.fst'.prod part))
  exact allWithInput (test := fun (p : CNF Nat × Oracle) (g : CNF Nat) => test k (p.2,p.1,g))
    ((offers_poly k).comp (fst C encOracle)) tests

theorem solve_poly (k : Nat) : ComputableInPolyTime (solve k) T encBool := by
  have base := GuardAnchorChain.condition_poly.comp ((Short.retain_poly 2).prod (snd C R))
  have frame : ComputableInPolyTime Six.frame T C := base.of_enc_eq (fun _ => rfl)
  have data := (fst C R).prod (build_poly.comp frame)
  exact (withOracle_poly k).comp data

theorem solvePatch_poly (k : Nat) : ComputableInPolyTime (solvePatch k) (encPair (encPair C C) R) encBool :=
  (solve_poly k).comp ((gather_poly.comp (fst (encPair C C) R)).prod (snd (encPair C C) R))

theorem phases_per_offer (k : Nat) (p : Ready) : (samples (3*k) p.2.2).length ≤ 2^(3*k) :=
  TernaryTable.samples_length _ _

theorem offers_bound (k : Nat) (f : CNF Nat) : (offers k f).length ≤ (f.length+1)^k := by
  induction k with
  | zero => simp [offers]
  | succ k ih =>
    have family (xs : CNF Nat) : (xs.flatMap fun r => (offers k f).map (r :: ·)).length = xs.length*(offers k f).length := by
      induction xs with
      | nil => simp
      | cons r tail step => simp [step,Nat.succ_mul,Nat.add_comm]
    have positive : 1 ≤ (f.length+1)^k := Nat.one_le_pow _ _ (by omega)
    calc
      (offers (k+1) f).length = 1 + f.length*(offers k f).length := by simp [offers,family,Nat.add_comm]
      _ ≤ 1 + f.length*(f.length+1)^k := Nat.add_le_add_left (Nat.mul_le_mul_left _ ih) _
      _ ≤ (f.length+1)^k + f.length*(f.length+1)^k := Nat.add_le_add_right positive _
      _ = (f.length+1)^(k+1) := by rw [pow_succ]; ring

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.Groups
