import ResidualAffinePhaseMaskMinimumClause
import ResidualAffinePhaseMaskImplicationAbsorptionNative
import ResidualSharedAffineDenialReplayNative
import ResidualAffineCertificateNative

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.MinimumClause

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (encSystem)
open AffineClauseVolume (opposite)
open SharedAffineDenialReplay (Book encBook encCut)

set_option maxHeartbeats 600000

private abbrev N := encNat
private abbrev B := encBool
private abbrev G := encSystem
private abbrev C := encCNF
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev Q := encQuery
private abbrev K := encBook
private abbrev P := encPair K R
private abbrev T := encPair (encPair P R) L
private abbrev Z := encOption B
private abbrev M := encOption R

private theorem opposite_poly : ComputableInPolyTime opposite L L :=
  (fst N B).prod (bool_not.comp (snd N B))

theorem test_poly : ComputableInPolyTime
    (fun p : (Book × Row) × Literal Nat => test p.1.1 p.1.2 p.2) (encPair P L) B := by
  let pair := fst P L
  let l := snd P L
  have denial := cons' (opposite_poly.comp l) (const ([] : Row))
  have cut := SharedAffineDenialReplay.condition_poly.comp pair
  exact SharedAffineDenialReplay.survives_poly.comp (pair.fst'.prod (cut.prod denial))

attribute [local irreducible] test in
theorem step_poly : ComputableInPolyTime
    (fun p : ((Book × Row) × Row) × Literal Nat => step p.1.1.1 p.1.2 p.2) T R := by
  let input := fst (encPair P R) L
  let l := snd (encPair P R) L
  have present := test_poly.comp ((input.fst'.fst'.prod input.snd').prod l)
  exact present.ite (cons' l input.snd') input.snd'

private theorem step_growth (b : Book) (kept : Row) (l : Literal Nat) :
    (R (step b kept l)).length ≤ (R kept).length + (2 * (L l).length + 1) := by
  unfold step
  split
  · change ((encList L) (l :: kept)).length ≤ ((encList L) kept).length + (2 * (L l).length + 1)
    simp only [encList_cons,List.length_append,length_frame]
    omega
  · exact Nat.le_add_right _ _

theorem selected_poly : ComputableInPolyTime (fun p : Book × Row => selected p.1 p.2) P R := by
  unfold selected
  refine foldlWithInput_of_bounded_growth (encA := L) (encL := R) (encB := R)
    (list := Prod.snd) (step := fun p : Book × Row => step p.1)
    (growth := fun p => 2 * (P p).length + 1) (const [])
    ⟨snd K R,step_poly,inferInstance,inferInstance⟩
    ⟨((PolyBounded.const 2).mul PolyBounded.self).add (.const 1),?_⟩
  intro p kept l used
  have len : (L l).length ≤ (P p).length :=
    (length_le_encList_of_mem L used).trans (length_le_encPair_right K R p)
  exact (step_growth p.1 kept l).trans (by omega)

theorem live_poly : ComputableInPolyTime (fun p : Book × Row => live p.1 p.2) P B :=
  SharedAffineDenialReplay.survives_poly.comp
    ((fst K R).prod (SharedAffineDenialReplay.condition_poly.prod (const ([] : Row))))

attribute [local irreducible] selected live in
theorem trim_poly : ComputableInPolyTime trim P M :=
  live_poly.ite ((optionSome R).comp ((listReverse L).comp selected_poly)) (const none)

attribute [local irreducible] trim in
theorem body_poly : ComputableInPolyTime body (encPair K C) C := by
  let input := encPair (encPair K C) R
  let s := fst (encPair K C) R
  have pair : ComputableInPolyTime (fun p : (Book × CNF Nat) × Row => (p.1.1,p.2))
      input P := s.fst'.prod (snd (encPair K C) R)
  have one := cons' (snd input R) (const ([] : CNF Nat))
  have rows := optionElimWithInput (body := fun (_ : (Book × CNF Nat) × Row) r => [r])
    (trim_poly.comp pair) (const ([] : CNF Nat)) one
  have emit : ComputableInPolyTime (fun p : (Book × CNF Nat) × Row => (trim (p.1.1,p.2)).toList) input C :=
    rows.of_enc_eq (fun p => by
      simp only [Function.comp_apply]
      cases trim (p.1.1,p.2) <;> rfl)
  exact (flatMapWithInput (f := fun (p : Book × CNF Nat) r => (trim (p.1,r)).toList)
    (snd K C) emit).of_enc_eq (fun p => by rw [body,List.filterMap_eq_flatMap_toList]; rfl)

attribute [local irreducible] SharedAffineDenialReplay.build body in
theorem normalize_poly : ComputableInPolyTime normalize Q Q := by
  have prepared : ComputableInPolyTime (fun q : Query => SharedAffineDenialReplay.build (SeedBinary.extend q)) Q K :=
    SharedAffineDenialReplay.build_poly.comp SeedBinary.extend_poly
  exact (fst G C).prod (body_poly.comp (prepared.prod (snd G C)))

attribute [local irreducible] normalize ImplicationAbsorption.solve in
theorem solve_poly : ComputableInPolyTime solve Q Z := by
  have attempt : ComputableInPolyTime (fun q : Query => ImplicationAbsorption.solve (normalize q)) Q Z :=
    ImplicationAbsorption.solve_poly.comp normalize_poly
  have decided : ComputableInPolyTime (fun p : Query × Bool => some p.2) (encPair Q B) Z :=
    (optionSome B).comp (snd Q B)
  have program := optionElimWithInput (body := fun (_ : Query) b => some b)
    attempt ImplicationAbsorption.solve_poly decided
  exact program.of_enc_eq (fun q => by cases h : ImplicationAbsorption.solve (normalize q) <;> simp [solve,h])

theorem ofCNF_poly : ComputableInPolyTime ofCNF C Q :=
  AffineCertificate.extract_poly.prod (id' (encIn := C))

theorem solveCNF_poly : ComputableInPolyTime solveCNF C Z := solve_poly.comp ofCNF_poly

attribute [local irreducible] solve compileMixed in
theorem tryMask_poly : ComputableInPolyTime tryMask encProbe Z := by
  have program : ComputableInPolyTime (fun p : Probe => solve (compileMixed p)) encProbe Z :=
    solve_poly.comp compileMixed_poly
  exact program.of_enc_eq (fun _ => rfl)

theorem prune_poly : ComputableInPolyTime prune encProbe Q := by
  let c := snd Q (encPair N B)
  let q := fst Q (encPair N B)
  have learned := AffineClauseLearning.pin_poly.comp (c.fst'.prod (bool_not.comp c.snd'))
  exact (beq tryMask_poly (const (some true))).ite ((cons' learned q.fst').prod q.snd') q

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.MinimumClause
