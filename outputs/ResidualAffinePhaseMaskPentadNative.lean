import ResidualAffinePhaseMaskPentadScan
import ResidualAffinePhaseMaskQuartetNative
import ResidualAffineWidthTwoNative
import ResidualAffineBoundedOverlapNative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryDivision

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn Equations encEqn encSystem)

set_option maxHeartbeats 850000

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev E := encEqn
private abbrev G := encSystem
private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev Q := encQuery
private abbrev A := encPair G G
private abbrev S := encPair A C
private abbrev M := encOption E
private abbrev O := encOption B

namespace SmallCoverage

theorem scale_poly (budget : Nat) : ComputableInPolyTime (scale budget) U N := by
  induction budget with
  | zero => exact (const (encOut := N) 1).of_enc_eq (fun n => by simp [scale])
  | succ b ih =>
    have rest := ih.comp (unary_sub' (id' (encIn := U)) (const 1))
    exact ((beq (id' (encIn := U)) (const 0)).ite (const (2^(b+1))) rest).of_enc_eq
      (fun n => by cases n <;> simp [scale])

attribute [local irreducible] scale in
theorem mass_poly (budget : Nat) : ComputableInPolyTime (mass budget) A N := by
  let g := fst G G
  let d := snd G G
  have live := XORSAT.computableInPolyTime_solve.comp (listAppend' d g)
  have relative := (length_list E).comp AffineRelativeBasis.select_poly
  exact live.ite ((scale_poly budget).comp relative) (const 0)

attribute [local irreducible] mass in
theorem remaining_poly (budget fuel : Nat) : ComputableInPolyTime (remaining budget fuel) S N := by
  induction fuel with
  | zero => exact (mass_poly budget).comp (fst A C)
  | succ fuel ih =>
    let prior := fst A C
    let rows := snd A C
    let head := (headD (encA := R) (encL := encList R) ([] : Row)).comp rows
    let tail := (listTail R).comp rows
    have live := XORSAT.computableInPolyTime_solve.comp (listAppend' prior.snd' prior.fst')
    have plain := ih.comp (prior.prod tail)
    have extra := listAppend' (AffineClauseVolume.deny_poly.comp head) prior.snd'
    have denied := ih.comp ((prior.fst'.prod extra).prod tail)
    have program := ((listIsEmpty' R).comp rows).ite ((mass_poly budget).comp prior)
      (live.ite (binary_sub.comp (plain.prod denied)) (const 0))
    refine program.of_enc_eq (fun x => ?_)
    obtain ⟨p,f⟩ := x
    cases f <;> rfl

theorem violationMass_poly (cap : Nat) : ComputableInPolyTime (violationMass cap) (encPair Q E) N :=
  let q := fst Q E
  let neg := AffineWidthTwo.negate_poly.comp (snd Q E)
  (remaining_poly (3*cap) cap).comp (((cons' neg q.fst').prod (const ([] : Equations))).prod q.snd')

end SmallCoverage

namespace Pentad

theorem candidates_poly : ComputableInPolyTime candidates C G := by
  have first : ComputableInPolyTime (fun f : CNF Nat => f.take 3) C (encList R) :=
    (takeUnary R).comp (id'.prod (const 3))
  exact (flatten E).comp ((map Quartet.candidates_poly).comp first)

attribute [local irreducible] SmallCoverage.violationMass in
theorem check_poly : ComputableInPolyTime check (encPair Q E) B := by
  let q := fst Q E
  let e := snd Q E
  have on := XORSAT.computableInPolyTime_solve.comp (cons' e q.fst')
  have off := XORSAT.computableInPolyTime_solve.comp (cons' (AffineWidthTwo.negate_poly.comp e) q.fst')
  have zero := beq (SmallCoverage.violationMass_poly 5) (const 0)
  exact bool_and' (bool_and' on off) zero

attribute [local irreducible] candidates check in
theorem inspectReady_poly : ComputableInPolyTime inspectReady Q M := by
  let f := snd G C
  have size := beq ((length_list R).comp f) (const (encOut := U) 5)
  have select := findWithInput (test := fun (q : Query) e => check (q,e)) (candidates_poly.comp f) check_poly
  exact size.ite select (const none)

attribute [local irreducible] Quartet.eligible inspectReady in
theorem inspect_poly : ComputableInPolyTime inspect Q M := by
  have test := Quartet.eligible_poly.comp (((fst Q R).fst').prod (snd Q R))
  have all := allWithInput (test := fun (q : Query) c => Quartet.eligible (q.1,c)) (snd G C) test
  exact all.ite inspectReady_poly (const none)

theorem blocks_poly (n : Nat) : ComputableInPolyTime (blocks n) C (encList C) := by
  induction n with
  | zero => exact const ([[]] : List (CNF Nat))
  | succ n ih =>
    let ctx := encPair R C
    have attach := cons' (fst ctx C).fst' (snd ctx C)
    have withHead := mapWithInput (f := fun (p : Row × CNF Nat) f => p.1::f)
      (ih.comp (snd R C)) attach
    exact flatMapWithInput (f := fun (_ : CNF Nat) (p : Row × CNF Nat) => (blocks n p.2).map (p.1::·))
      AffineClauseVolume.BoundedOverlap.tails_poly (withHead.comp (snd C ctx))

theorem groups_poly : ComputableInPolyTime groups Q (encList C) := (blocks_poly 5).comp Quartet.pending_poly

attribute [local irreducible] groups inspectReady in
theorem learned_poly : ComputableInPolyTime learned Q G := by
  let input := encPair Q C
  have inspectGroup : ComputableInPolyTime (fun p : Query × CNF Nat => inspectReady (p.1.1,p.2)) input M :=
    inspectReady_poly.comp (((fst Q C).fst').prod (snd Q C))
  have one := cons' (snd input E) (const ([] : Equations))
  have lists := optionElimWithInput (body := fun (_ : Query × CNF Nat) e => [e])
    inspectGroup (const ([] : Equations)) one
  have emit : ComputableInPolyTime (fun p : Query × CNF Nat => (inspectReady (p.1.1,p.2)).toList) input G :=
    lists.of_enc_eq (fun p => by cases inspectReady (p.1.1,p.2) <;> rfl)
  exact (flatMapWithInput (f := fun (q : Query) f => (inspectReady (q.1,f)).toList) groups_poly emit).of_enc_eq
    (fun q => by rw [learned,List.filterMap_eq_flatMap_toList]; rfl)

theorem strengthen_poly : ComputableInPolyTime strengthen Q Q :=
  (listAppend' learned_poly (fst G C)).prod (snd G C)

theorem prepare_poly : ComputableInPolyTime prepare Q Q :=
  strengthen_poly.comp (Feedback.close_poly.comp Quartet.prepare_poly)

attribute [local irreducible] prepare Feedback.solve Quartet.solve in
theorem solve_poly : ComputableInPolyTime solve Q O := by
  have attempt : ComputableInPolyTime (fun q : Query => Feedback.solve (prepare q)) Q O :=
    Feedback.solve_poly.comp prepare_poly
  have answer : ComputableInPolyTime (fun p : Query × Bool => some p.2) (encPair Q B) O :=
    (optionSome B).comp (snd Q B)
  have program := optionElimWithInput (body := fun (_ : Query) b => some b) attempt Quartet.solve_poly answer
  exact program.of_enc_eq (fun q => by cases h : Feedback.solve (prepare q) <;> simp [solve,h])

theorem solveCNF_poly : ComputableInPolyTime solveCNF C O := solve_poly.comp MinimumClause.ofCNF_poly

attribute [local irreducible] solve compileMixed in
theorem tryMask_poly : ComputableInPolyTime tryMask encProbe O := solve_poly.comp compileMixed_poly

theorem prune_poly : ComputableInPolyTime prune encProbe Q := by
  let c := snd Q (encPair N B)
  let q := fst Q (encPair N B)
  have learned := AffineClauseLearning.pin_poly.comp (c.fst'.prod (bool_not.comp c.snd'))
  exact (beq tryMask_poly (const (some true))).ite ((cons' learned q.fst').prod q.snd') q

end Pentad
end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
