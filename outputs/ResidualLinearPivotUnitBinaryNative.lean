import ResidualLinearPivotUnitBinarySweep

namespace CanonicalResidual.LinearPivotUnitBinary

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ProjectionWidth ProjectionWidth.RelativeBorder
open PhaseSubclause (removeLiteral)
open AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.CliquePeel

set_option maxRecDepth 7800
set_option maxHeartbeats 600000

private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev A := encPair C R
private abbrev Q := encPair A L
private abbrev O := encOption encBool
private abbrev P := encPair R R

private theorem touches_inner_poly : ComputableInPolyTime (fun p : (Row × Row) × Lit =>
    p.1.1.any fun l => l.1 == p.2.1) (encPair P L) B := by
  let D := encPair P L
  exact anyWithInput (test := fun (p : (Row × Row) × Lit) (l : Lit) => l.1 == p.2.1)
    (fst P L).fst' (beq (snd D L).fst' (fst D L).snd'.fst')

theorem touches_poly : ComputableInPolyTime touches P B :=
  anyWithInput (test := fun (p : Row × Row) (t : Lit) => p.1.any fun l => l.1 == t.1) (snd R R) touches_inner_poly

theorem incident_poly : ComputableInPolyTime incident A C :=
  filterWithInput (test := fun (p : CNF Nat × Row) s => touches (p.2,s)) (fst C R)
    (touches_poly.comp ((fst A R).snd'.prod (snd A R)))

private theorem pins_poly : ComputableInPolyTime pins (encPair R L) R :=
  cons' (snd R L) ((map Learn.flip_poly).comp Learn.without_poly)

private theorem pin_input_poly : ComputableInPolyTime
    (fun p : (CNF Nat × Row) × Lit => (p.1.1,pins (p.1.2,p.2))) Q A :=
  (fst A L).fst'.prod (pins_poly.comp ((fst A L).snd'.prod (snd A L)))

attribute [local irreducible] ClauseRefutation.refutes pins

theorem refutes_poly : ComputableInPolyTime refutes Q B :=
  (ClauseRefutation.refutes_poly.comp pin_input_poly).of_enc_eq (fun _ => rfl)

private theorem select_poly : ComputableInPolyTime select A (encOption L) :=
  findWithInput (test := fun (p : CNF Nat × Row) l => refutes (p,l)) (snd C R) refutes_poly

private theorem shortenLocal_poly : ComputableInPolyTime
    (fun p : CNF Nat × Row => (select p).elim p.2 (removeLiteral p.2)) A R :=
  optionElimWithInput (body := fun (p : CNF Nat × Row) l => removeLiteral p.2 l) select_poly (snd C R)
    (Learn.without_poly.comp ((fst A L).snd'.prod (snd A L)))

theorem shorten_poly : ComputableInPolyTime (fun p : CNF Nat × Row => shorten p.1 p.2) A R :=
  (beq ((length_list L).comp (snd C R)) (const (encOut := encUnary) 3)).ite
    (shortenLocal_poly.comp (incident_poly.prod (snd C R))) (snd C R)

theorem sweep_poly : ComputableInPolyTime sweep C C := by
  unfold sweep
  exact mapWithInput (f := shorten) (id' (encIn := C)) shorten_poly

def finish (f : CNF Nat) : Option Bool :=
  if TwoSAT.solve (HornHull.binaryPart f) then Core.BinaryMinimum.finish f else some false

theorem finish_exact {f : CNF Nat} {b : Bool} (answer : finish f = some b) : b = true ↔ f.Satisfiable := by
  unfold finish at answer
  split at answer
  · exact Core.BinaryMinimum.finish_exact answer
  · rename_i rejects
    have wrong : b = false := (Option.some.inj answer).symm
    constructor
    · simp [wrong]
    · rintro ⟨a,model⟩
      have base : (HornHull.binaryPart f).eval a = true := (CNF.eval_eq_true_iff ..).mpr
        fun r used => (CNF.eval_eq_true_iff ..).mp model r (List.mem_filter.mp used).1
      exact (rejects ((TwoSAT.solve_eq_true_iff_mem _).mpr ⟨Obstruction.binary_width _,a,base⟩)).elim

theorem finish_poly : ComputableInPolyTime finish C O :=
  (TwoSAT.computableInPolyTime_solve.comp ForcedBatch.binary_poly).ite Core.BinaryMinimum.finish_poly (const (some false))

def solveCNF (cap : Nat) (f : CNF Nat) : Option Bool :=
  (finish (sweep f)).orElse fun _ => Twin.BinaryConsequences.solveCNF cap f

theorem solveCNF_exact {cap : Nat} {f : CNF Nat} {b : Bool} (answer : solveCNF cap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases branch : finish (sweep f) with
  | none => exact Twin.BinaryConsequences.solveCNF_exact (by simpa [solveCNF,branch] using answer)
  | some c =>
    have same : c = b := by simpa [solveCNF,branch] using answer
    exact same ▸ (finish_exact branch).trans (sweep_sat f)

theorem solveCNF_retains {cap : Nat} {f : CNF Nat} {b : Bool} (prior : Twin.BinaryConsequences.solveCNF cap f = some b) :
    solveCNF cap f = some b := by
  cases branch : finish (sweep f) with
  | none => simp [solveCNF,branch,prior]
  | some c =>
    have exactC := (finish_exact branch).trans (sweep_sat f)
    have same : c = b := Bool.eq_iff_iff.mpr (exactC.trans (Twin.BinaryConsequences.solveCNF_exact prior).symm)
    simp [solveCNF,branch,same]

theorem solveCNF_poly (cap : Nat) : ComputableInPolyTime (solveCNF cap) C O :=
  BinaryTorsoPath.Mixed.orElse_poly (finish_poly.comp sweep_poly) (Twin.BinaryConsequences.solveCNF_poly cap)

end CanonicalResidual.LinearPivotUnitBinary
