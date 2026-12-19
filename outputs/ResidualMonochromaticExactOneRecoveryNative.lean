import ResidualMonochromaticExactOneRecovery
import ResidualPrivateLinkCoreRecoveryNative
import ResidualLinearPacketSyndromeWedgeComponentReadoutNative

namespace CanonicalResidual.MonochromaticLinearPadding.Recovery.ExactOne

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open DenseLinearPadding (home)
open SemanticSupport SemanticPivotFactor
open PinSummary.ExteriorScope.GuardMiddleCut
open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.AffineSource

set_option maxHeartbeats 1600000
set_option maxRecDepth 10000

attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev B := encBool
private abbrev N := encNat
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow

private theorem unscale_poly : ComputableInPolyTime unscale C C :=
  CNF.computableInPolyTime_relabel (binary_div' (id' (encIn := N)) (const 16))

private theorem positiveRow_poly : ComputableInPolyTime positiveRow R B := by
  change ComputableInPolyTime (fun r : Clause Nat => r.all Prod.snd) (encList L) B
  have test : ComputableInPolyTime (fun p : Clause Nat × Literal Nat => p.2.2)
      (encPair R L) B := (snd N B).comp (snd R L)
  exact allWithInput (test := fun (_ : Clause Nat) (l : Literal Nat) => l.2)
    (id' (encIn := R)) test

private theorem readPositive_poly : ComputableInPolyTime readPositive C C :=
  (beq id' (const (encOut := C) Barrier.acceptingSource)).ite (const ([] : CNF Nat)) (filter positiveRow_poly)

theorem read_poly : ComputableInPolyTime read C C :=
  readPositive_poly.comp (LinearEncoding.Recovery.readEncoding_poly.comp unscale_poly)

theorem rebuild_poly : ComputableInPolyTime rebuild C C :=
  (CNF.computableInPolyTime_relabel (binary_mul' (const 16) (id' (encIn := N)))).comp
    (LinearEncoding.reduce_poly.comp computableInPolyTime_toEUThreeSAT)

theorem verify_poly : ComputableInPolyTime (fun p : CNF Nat × CNF Nat => verify p.1 p.2) (encPair C C) B :=
  bool_and' (PositiveOneInExactThreeSATThree.computableInPolyTime_syntaxCheck.comp (snd C C))
    (AffineEmptyThreeEncoding.Recovery.sameRows_poly.comp ((fst C C).prod (rebuild_poly.comp (snd C C))))

attribute [local irreducible] NeutralFlood.prepare read verify in
theorem recoverPositive_poly : ComputableInPolyTime recoverPositive C (encOption C) := by
  have choose : ComputableInPolyTime
      (fun s : CNF Nat × CNF Nat => if verify s.1 s.2 then some s.2 else none)
      (encPair C C) (encOption C) :=
    verify_poly.ite ((optionSome C).comp (snd C C)) (const none)
  have pack : ComputableInPolyTime (fun f => (f,read f)) C (encPair C C) :=
    id'.prod read_poly
  exact choose.comp (pack.comp (NeutralFlood.prepare_poly 8))

/-- Pass the compact constraints directly to the existing affine and pair-component entry. -/
def solveRecovered (f : CNF Nat) : Option Bool :=
  (recoverPositive f).bind (fun p => ComponentReadout.solve (fromPositive p))

theorem solveRecovered_exact {f : CNF Nat} {b : Bool} (hit : solveRecovered f = some b) :
    b = true ↔ f.Satisfiable := by
  cases h : recoverPositive f with
  | none => simp [solveRecovered,h] at hit
  | some p =>
    have valid := (PositiveOneInExactThreeSATThree.syntaxCheck_iff _).mp (recover_shape h)
    have syntaxOk := (PositiveOneInExactThreeSAT.syntaxCheck_iff _).mpr ⟨valid.1,valid.2.1⟩
    have got : ComponentReadout.solve (fromPositive p) = some b := by simpa [solveRecovered,h] using hit
    exact (ComponentReadout.solve_exact got).trans
      ((exists_congr (fromPositive_exact syntaxOk)).trans (recover_sat h).symm)

theorem solveRecovered_poly : ComputableInPolyTime solveRecovered C (encOption B) := by
  have ask := ComponentReadout.solve_poly.comp fromPositive_poly
  apply (optionElimWithInput (body := fun (_ : CNF Nat) p => ComponentReadout.solve (fromPositive p))
    recoverPositive_poly (const none) (ask.comp (snd C C))).of_enc_eq
  intro f
  cases h : recoverPositive f <;> simp [solveRecovered,h]

def solve (f : CNF Nat) : Option Bool :=
  (solveRecovered f).orElse (fun _ => solveJoint f)

theorem solve_exact {f : CNF Nat} {b : Bool} (width : ∀ r ∈ f, r.length ≤ 3)
    (hit : solve f = some b) : b = true ↔ f ∈ ThreeSAT := by
  cases first : solveRecovered f with
  | some a =>
    have ready : solveRecovered f = some b := by
      have same : a = b := by simpa [solve,first] using hit
      simpa [same] using first
    exact (solveRecovered_exact ready).trans (and_iff_right width).symm
  | none =>
    exact solveJoint_exact (by simpa [solve,first] using hit)

theorem solve_poly : ComputableInPolyTime solve C (encOption B) := by
  apply (optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    solveRecovered_poly solveJoint_poly ((optionSome B).comp (snd C B))).of_enc_eq
  intro f
  cases h : solveRecovered f <;> simp [solve,h]

attribute [local irreducible] HardImage.image ComponentReadout.solve fromPositive
  toPositiveOneInExactThreeSATThree in
theorem solve_image (f : CNF Nat) :
    solve (HardImage.image f) = ComponentReadout.solve (fromPositive (toPositiveOneInExactThreeSATThree f)) := by
  have exactRun : solveRecovered (HardImage.image f) =
      ComponentReadout.solve (fromPositive (toPositiveOneInExactThreeSATThree f)) := by
    unfold solveRecovered
    rw [recover_image]
    rfl
  unfold solve
  rw [exactRun,HardImage.image_declines]
  cases ComponentReadout.solve (fromPositive (toPositiveOneInExactThreeSATThree f)) <;> rfl

theorem P_eq_NP_of_coverage
    (covered : ∀ f, ∃ b, ComponentReadout.solve (fromPositive (toPositiveOneInExactThreeSATThree f)) = some b)
    {A : Type} (enc : A ↪ List Bool) : P enc = NP enc := by
  let answer (f : CNF Nat) := (solve f).getD false
  have time : ComputableInPolyTime answer C B := optionGetDWithInput solve_poly (const false)
  refine HardImage.P_eq_NP_of_image_solver answer time (fun f => ?_) enc
  obtain ⟨b,h⟩ := covered f
  have hit : solve (HardImage.image f) = some b := (solve_image _).trans h
  have width : ∀ r ∈ HardImage.image f, r.length ≤ 3 :=
    fun r hr => ((HardImage.image_shape f).1.1 r hr).1.le
  have agrees := solve_exact width hit
  have narrow : HardImage.image f ∈ ThreeSAT ↔ (HardImage.image f).Satisfiable := and_iff_right width
  simpa [answer,hit] using agrees.trans narrow

end CanonicalResidual.MonochromaticLinearPadding.Recovery.ExactOne
