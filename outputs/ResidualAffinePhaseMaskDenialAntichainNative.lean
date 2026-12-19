import ResidualAffinePhaseMaskDenialAntichainSolve
import ResidualAffinePhaseMaskCrossingNative
import ResidualAffineBoundedOverlapNative

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.DenialAntichain

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (encSystem)
open AffineClauseVolume (opposite)
open SharedAffineDenialReplay (Book encBook encCut)

set_option maxHeartbeats 1300000

private abbrev N := encNat
private abbrev B := encBool
private abbrev G := encSystem
private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev Q := encQuery
private abbrev K := encBook
private abbrev U := encCut
private abbrev M := encPair R U
private abbrev V := encList M
private abbrev S := encPair K V
private abbrev J := encPair (encPair K U) R
private abbrev O := encOption B

theorem mark_poly : ComputableInPolyTime (fun p : Book × Row => mark p.1 p.2) (encPair K R) M :=
  (snd K R).prod SharedAffineDenialReplay.condition_poly

theorem dominates_poly : ComputableInPolyTime dominates J B := by
  let args := fst J L
  let lit := snd J L
  have op : ComputableInPolyTime opposite L L :=
    (fst N B).prod (bool_not.comp (snd N B))
  have row := cons' (op.comp lit) (const ([] : Row))
  have check := SharedAffineDenialReplay.survives_poly.comp (args.fst'.fst'.prod (args.fst'.snd'.prod row))
  exact allWithInput (test := fun (p : (Book × SharedAffineDenialReplay.Cut) × Row) l =>
    !SharedAffineDenialReplay.survives p.1.1 p.1.2 [opposite l]) (snd (encPair K U) R) (bool_not.comp check)

attribute [local irreducible] dominates in
theorem insert_poly :
    ComputableInPolyTime (fun p : (Book × List Marked) × Marked => insert p.1.1 p.1.2 p.2) (encPair S M) V := by
  let input := encPair S M
  let args := fst input M
  let old := snd input M
  let kept := (fst S M).snd'
  let new := snd S M
  let book := args.fst'.fst'
  let fresh := args.snd'
  have holds : ComputableInPolyTime (fun p : ((Book × List Marked) × Marked) × Marked =>
      dominates ((p.1.1.1,p.1.2.2),p.2.1)) (encPair input M) B :=
    dominates_poly.comp ((book.prod fresh.snd').prod old.fst')
  have remove : ComputableInPolyTime (fun p : ((Book × List Marked) × Marked) × Marked =>
      dominates ((p.1.1.1,p.2.2),p.1.2.1)) (encPair input M) B :=
    dominates_poly.comp ((book.prod old.snd').prod fresh.fst')
  have skip := anyWithInput (test := fun (p : (Book × List Marked) × Marked) d => dominates ((p.1.1,p.2.2),d.1))
    kept holds
  have keepOthers := filterWithInput
    (test := fun (p : (Book × List Marked) × Marked) d => !dominates ((p.1.1,d.2),p.2.1)) kept (bool_not.comp remove)
  exact skip.ite kept (cons' new keepOthers)

private theorem insert_growth (b : Book) (kept : List Marked) (c : Marked) :
    (V (insert b kept c)).length ≤ (V kept).length + (2*(M c).length+1) := by
  have sub := length_encList_sublist M (insert_sublist b kept c)
  change (V (insert b kept c)).length ≤ ((encList M) kept).length + (2*(M c).length+1)
  change (V (insert b kept c)).length ≤ ((encList M) (c::kept)).length at sub
  simp only [encList_cons,List.length_append,length_frame] at sub
  omega

theorem reduce_poly : ComputableInPolyTime (fun p : Book × List Marked => reduce p.1 p.2) S V := by
  have input := (listReverse M).comp (snd K V)
  let state := encPair S V
  let ctx := fst state M
  have update : ComputableInPolyTime (fun p : ((Book × List Marked) × List Marked) × Marked =>
      insert p.1.1.1 p.1.2 p.2) (encPair state M) V :=
    insert_poly.comp ((ctx.fst'.fst'.prod ctx.snd').prod (snd state M))
  have fold : ComputableInPolyTime (fun p : Book × List Marked => p.2.reverse.foldl (insert p.1) []) S V := by
    refine foldlWithInput_of_bounded_growth (encA := M) (encL := V) (encB := V)
      (list := fun p : Book × List Marked => p.2.reverse) (step := fun p : Book × List Marked => insert p.1)
      (growth := fun p => 2 * (S p).length + 1) (const [])
      ⟨input,update,inferInstance,inferInstance⟩
      ⟨((PolyBounded.const 2).mul PolyBounded.self).add (.const 1),?_⟩
    intro p kept c used
    have length : (M c).length ≤ (S p).length :=
      (length_le_encList_of_mem M (List.mem_reverse.mp used)).trans (length_le_encPair_right K V p)
    exact (insert_growth p.1 kept c).trans (by omega)
  exact fold.of_enc_eq (fun _ => by rw [reduce_reverse_fold])

attribute [local irreducible] reduce mark in
theorem contract_poly : ComputableInPolyTime contract Q Q := by
  let arg := encPair K C
  have tags := mapWithInput (f := fun (p : Book × CNF Nat) c => mark p.1 c)
    (snd K C) (mark_poly.comp (((fst arg R).fst').prod (snd arg R)))
  have reduced := reduce_poly.comp ((fst K C).prod tags)
  have body := (map (fst R U)).comp reduced
  have b := SharedAffineDenialReplay.build_poly.comp SeedBinary.extend_poly
  exact (fst G C).prod (body.comp (b.prod (snd G C)))

attribute [local irreducible] contract Feedback.close Crossing.prepare in
theorem prepare_poly : ComputableInPolyTime prepare Q Q :=
  contract_poly.comp (Feedback.close_poly.comp (Crossing.prepare_poly.comp contract_poly))

attribute [local irreducible] AffineClauseVolume.BoundedOverlap.solve Feedback.solve in
theorem attempt_poly : ComputableInPolyTime attempt Q O := by
  have answer : ComputableInPolyTime (fun p : Query × Bool => some p.2) (encPair Q B) O :=
    (optionSome B).comp (snd Q B)
  have program := optionElimWithInput (body := fun (_ : Query) b => some b)
    AffineClauseVolume.BoundedOverlap.solve_poly Feedback.solve_poly answer
  exact program.of_enc_eq (fun q => by cases h : AffineClauseVolume.BoundedOverlap.solve q <;> simp [attempt,h])

attribute [local irreducible] prepare attempt Crossing.solve in
theorem solve_poly : ComputableInPolyTime solve Q O := by
  have route : ComputableInPolyTime (fun q : Query => attempt (prepare q)) Q O := attempt_poly.comp prepare_poly
  have answer : ComputableInPolyTime (fun p : Query × Bool => some p.2) (encPair Q B) O :=
    (optionSome B).comp (snd Q B)
  have program := optionElimWithInput (body := fun (_ : Query) b => some b) route Crossing.solve_poly answer
  exact program.of_enc_eq (fun q => by cases h : attempt (prepare q) <;> simp [solve,h])

attribute [local irreducible] solve MinimumClause.ofCNF in
theorem solveCNF_poly : ComputableInPolyTime solveCNF C O := solve_poly.comp MinimumClause.ofCNF_poly

attribute [local irreducible] solve compileMixed in
theorem tryMask_poly : ComputableInPolyTime tryMask encProbe O := solve_poly.comp compileMixed_poly

theorem prune_poly : ComputableInPolyTime prune encProbe Q := by
  let c := snd Q (encPair N B)
  let q := fst Q (encPair N B)
  have learned := AffineClauseLearning.pin_poly.comp (c.fst'.prod (bool_not.comp c.snd'))
  exact (beq tryMask_poly (const (some true))).ite ((cons' learned q.fst').prod q.snd') q

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.DenialAntichain
