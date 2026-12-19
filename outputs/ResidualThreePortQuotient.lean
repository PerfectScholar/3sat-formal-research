import ResidualThreePortPrimalBarrier

namespace CanonicalResidual.ThreePortQuotient

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SemanticSupport
open ParityReach (encEdges encEdge)
open ThreePortPrimalBarrier (DegreeFloor)

def quotient (f : CNF Nat) : CNF Nat :=
  let es := BinaryQuotient.edges f
  if es.isEmpty then f else BinaryQuotient.contract f es

theorem quotient_sat (f : CNF Nat) : (quotient f).Satisfiable ↔ f.Satisfiable := by
  by_cases empty : (BinaryQuotient.edges f).isEmpty = true
  · simp [quotient,empty]
  · simpa only [quotient,ite_eq_right empty,BinaryQuotient.prepare] using BinaryQuotient.prepare_sat f

theorem quotient_poly : ComputableInPolyTime quotient encCNF encCNF := by
  let P := encPair encCNF encEdges
  let empty := (listIsEmpty' encEdge).comp (snd encCNF encEdges)
  have packed : ComputableInPolyTime (fun f : CNF Nat => (f,BinaryQuotient.edges f)) encCNF P :=
    id'.prod BinaryQuotient.edges_poly
  exact ((empty.ite (fst encCNF encEdges) BinaryQuotient.contract_poly).comp packed).of_enc_eq (fun _ => rfl)

def attempt (f : CNF Nat) : Option Bool := ThreePortRelative.run (quotient (SingletonScope.normalize f))

def run (f : CNF Nat) : Option Bool := (attempt f).elim (ThreePortRelative.run f) some

theorem attempt_exact {f : CNF Nat} {b : Bool} (hit : attempt f = some b) : b = true ↔ f.Satisfiable :=
  (ThreePortRelative.run_exact hit).trans ((quotient_sat _).trans
    (exists_congr (fun a => by rw [SingletonScope.normalize_eval])))

theorem run_exact {f : CNF Nat} {b : Bool} (hit : run f = some b) : b = true ↔ f.Satisfiable := by
  cases trial : attempt f with
  | none => exact ThreePortRelative.run_exact (by simpa [run,trial] using hit)
  | some value =>
    have same : value = b := by simpa [run,trial] using hit
    exact same ▸ attempt_exact trial

theorem run_preserves_relative {f : CNF Nat} {b : Bool} (old : ThreePortRelative.run f = some b) : run f = some b := by
  cases trial : attempt f with
  | none => simpa [run,trial] using old
  | some value =>
    have same := Bool.eq_iff_iff.mpr ((attempt_exact trial).trans (ThreePortRelative.run_exact old).symm)
    simp [run,trial,same]

attribute [local irreducible] ThreePortRelative.run quotient SingletonScope.normalize in
set_option maxHeartbeats 600000 in
theorem run_poly : ComputableInPolyTime run encCNF (encOption encBool) := by
  have prepared := quotient_poly.comp SingletonScope.normalize_poly
  have integrated := ThreePortRelative.run_poly.comp prepared
  have native : ComputableInPolyTime attempt encCNF (encOption encBool) := by
    unfold attempt
    simpa only [Function.comp_def] using integrated
  have encode : ComputableInPolyTime (fun p : CNF Nat × Bool => some p.2) (encPair encCNF encBool) (encOption encBool) :=
    (optionSome encBool).comp (snd encCNF encBool)
  have machine := optionElimWithInput (body := fun (_ : CNF Nat) b => some b) native ThreePortRelative.run_poly encode
  exact machine.of_enc_eq (fun _ => rfl)

theorem run_declines {f : CNF Nat} (linear : HornPair.LinearThree f) (dense : DegreeFloor 6 f) (present : f ≠ []) :
    run f = none := by
  have old := ThreePortPrimalBarrier.relative_declines linear dense present
  simp [run,attempt,quotient,ThreePortPrimalBarrier.linear_normalize linear,
    ThreePortPrimalBarrier.quotient_edges_empty linear,old]

end CanonicalResidual.ThreePortQuotient
