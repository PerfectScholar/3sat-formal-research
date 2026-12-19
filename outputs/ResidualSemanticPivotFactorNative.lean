import ResidualSemanticPivotFactor
import ResidualBoundedPivotNative
import ResidualBinaryFrameSharedProjectionNative
import ResidualPhaseSharedProductNative
import ModThreeMixedDemandSharedSignNative
import ResidualProbeSharedSeedPairCoverEliminateBlockOrderNative

namespace CanonicalResidual.SemanticPivotFactor

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PinSummary.ExteriorScope
open BinaryFrameMonomials.SharedProjection (clauseCheck clauseCheck_poly)
open ModThreeDense.MixedMasks.Relative
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 5000000
set_option maxRecDepth 21500
attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev I := encPair C N
private abbrev F := encPair C C
private abbrev P := encPair C F
private abbrev O := encOption C
private abbrev Q := GuardImplicationTable.encOracle

theorem thin_poly : ComputableInPolyTime thin C B := by
  unfold thin
  fun_prop

theorem withinThree_poly : ComputableInPolyTime withinThree C B := by
  unfold withinThree
  fun_prop

theorem splitAgainst_poly : ComputableInPolyTime splitAgainst F F := by
  let context := encPair C Q
  let oracle := (fst context R).snd'
  let test := clauseCheck_poly.comp (oracle.prod (snd context R))
  let yes := filterWithInput (test := fun (p : CNF Nat × GuardImplicationTable.Oracle) r => clauseCheck p.2 r)
    (fst C Q) test
  let no := filterWithInput (test := fun (p : CNF Nat × GuardImplicationTable.Oracle) r => !clauseCheck p.2 r)
    (fst C Q) (bool_not.comp test)
  let scan := yes.prod no
  exact scan.comp ((fst C C).prod (GuardImplicationTable.build_poly.comp (snd C C)))

theorem factor_poly : ComputableInPolyTime factor F P := by
  let dedup := AutarkyProfile.dedup_poly R
  let left := splitAgainst_poly
  let right := splitAgainst_poly.comp ((snd C C).prod (fst C C))
  let lEmpty := (listIsEmpty' R).comp left.snd'
  let rEmpty := (listIsEmpty' R).comp right.snd'
  let leftOnly := (dedup.comp (fst C C)).prod (const (encOut := F) ([],[]))
  let rightOnly := (dedup.comp (snd C C)).prod (const (encOut := F) ([],[]))
  let common := dedup.comp (listAppend' left.fst' right.fst')
  let rest := (dedup.comp left.snd').prod (dedup.comp right.snd')
  exact lEmpty.ite leftOnly (rEmpty.ite rightOnly (common.prod rest))

theorem emit_poly : ComputableInPolyTime emit P C :=
  listAppend' (fst C F) (ProjectionWidth.SharedProduct.products_poly.comp (snd C F))

theorem price_poly : ComputableInPolyTime price P N := by
  let size := unary_to_binary.comp (length_list R)
  let rest := snd C F
  exact binary_add' (size.comp (fst C F)) (binary_mul' (size.comp rest.fst') (size.comp rest.snd'))

private theorem outside_poly : ComputableInPolyTime BoundedPivot.outsideRows I C := by
  let pivot := snd C N
  exact PairProjection.outsideRows_poly.comp ((fst C N).prod (pivot.prod pivot))

theorem tryPlan_poly : ComputableInPolyTime tryPlan (encPair I P) O := by
  let input := fst I P
  let plan := snd I P
  let localCount := (unary_to_binary.comp (length_list R)).comp (BoundedPivot.localRows_poly.comp input)
  let budget := binary_lt' (price_poly.comp plan) localCount
  let body := emit_poly.comp plan
  let ready := withinThree_poly.comp (snd I C)
  let result := (optionSome C).comp (listAppend' (outside_poly.comp (fst I C)) (snd I C))
  let accepted := (ready.ite result (const none)).comp (input.prod body)
  exact (budget.ite accepted (const none)).of_enc_eq (fun _ => by simp [tryPlan])

theorem tryPivot_poly : ComputableInPolyTime tryPivot I O := by
  have side : ComputableInPolyTime phases I F := (BoundedPivot.phase_poly false).prod (BoundedPivot.phase_poly true)
  let checked := bool_and' (thin_poly.comp side.fst') (thin_poly.comp side.snd')
  exact checked.ite (tryPlan_poly.comp (id'.prod (factor_poly.comp side))) (const none)

theorem pick_poly : ComputableInPolyTime pick C O := by
  exact findSome_poly (offer := fun (f : CNF Nat) x => tryPivot (f,x))
    (CNF.computableInPolyTime_distinctVars N) tryPivot_poly

theorem step_poly : ComputableInPolyTime step C C :=
  (optionElimWithInput (body := fun (_ : CNF Nat) g => g) pick_poly id' (snd C C)).of_enc_eq
    (fun f => by cases h : pick f <;> simp [step,h])

private def invariant (f : CNF Nat) (_ : Nat) (g : CNF Nat) : Prop :=
  g.length ≤ f.length ∧ g.flatten ⊆ f.flatten ∧ ∀ r ∈ g,r ∈ f ∨ r.length ≤ 3

private theorem stageSize_bound (f : CNF Nat) {n : Nat} {g : CNF Nat} (good : invariant f n g) :
    (encCNF g).length ≤ (encCNF f).length * (12*(encCNF f).length+7) := by
  obtain ⟨count,literals,rows⟩ := good
  let size := (encCNF f).length
  have litSize (r : Clause Nat) (used : r ∈ g) (l : Literal Nat) (inside : l ∈ r) : (L l).length ≤ size := by
    obtain ⟨old,belongs,read⟩ := List.mem_flatten.mp (literals (List.mem_flatten.mpr ⟨r,used,inside⟩))
    exact (length_le_encList_of_mem L read).trans (length_le_encList_of_mem R belongs)
  have rowSize (r : Clause Nat) (used : r ∈ g) : (R r).length ≤ 6*size+3 := by
    rcases rows r used with old | width
    · have fits : (R r).length ≤ size := length_le_encList_of_mem R old
      omega
    · have exactSize : (R r).length ≤ r.length*(2*size+1) := length_encList_le L r (litSize r used)
      have bound := exactSize.trans (Nat.mul_le_mul_right (2*size+1) width)
      omega
  have formulaSize := length_encList_le R g rowSize
  have countBits : g.length ≤ size := count.trans (length_le_length_encList R f)
  have cap := formulaSize.trans (Nat.mul_le_mul_right (2*(6*size+3)+1) countBits)
  rw [show 2*(6*size+3)+1 = 12*size+7 by omega] at cap
  exact cap

theorem prepare_poly : ComputableInPolyTime prepare C C :=
  (iterate_spec (length_list R) id' step_poly invariant
    (fun _ => ⟨le_rfl,fun _ h => h,fun _ h => Or.inl h⟩)
    (fun _ _ g _ h => ⟨(step_rows g).trans h.1, fun _ used => h.2.1 (step_literals g used),
      fun _ seen => (step_row_cases seen).elim (h.2.2 _) Or.inr⟩)
    (PolyBounded.self.mul (((PolyBounded.const 12).mul PolyBounded.self).add (.const 7)))
    (fun f _ _ _ h => stageSize_bound f h)).1

theorem solve_poly : ComputableInPolyTime solve C (encOption B) := by
  let ready := thin_poly.comp prepare_poly
  let answer := (optionSome B).comp (TwoSAT.computableInPolyTime_solve.comp prepare_poly)
  exact withinThree_poly.ite (ready.ite answer (const none)) (const none)

/-! Use the shared sign names directly. The input is read before the
occurrence-conflict graph or any affine table is constructed. -/
def signed (f : CNF Nat) : CNF Nat := f.relabel DemandSharedSign.signName

theorem signed_exact (f : CNF Nat) : (signed f).Satisfiable ↔ DemandFixedImage.Satisfiable (DemandSharedSign.job f) := by
  have injective : Function.Injective DemandSharedSign.signName := by
    intro x y eq
    unfold DemandSharedSign.signName at eq
    omega
  rw [DemandSharedSign.job_exact,DemandFixedImage.encode_exact]
  constructor
  · rintro ⟨a,model⟩
    exact ⟨a ∘ DemandSharedSign.signName,by simpa only [signed,CNF.eval_relabel] using model⟩
  · rintro ⟨a,model⟩
    let b := Function.extend DemandSharedSign.signName a (fun _ => false)
    exact ⟨b,by rwa [signed,CNF.eval_relabel,Function.extend_comp injective]⟩

def solveReduced (f : CNF Nat) : Option Bool := solve (signed (SupportBlindReduction.reduceThreeSAT f))

theorem solveReduced_exact {f : CNF Nat} {b : Bool} (hit : solveReduced f = some b) : b = true ↔ f ∈ ThreeSAT :=
  (solve_exact hit).trans ((signed_exact _).trans (DemandSharedSign.reduce_exact f))

theorem solveReduced_poly : ComputableInPolyTime solveReduced C (encOption B) :=
  solve_poly.comp ((CNF.computableInPolyTime_relabel DemandSharedSign.signName_poly).comp
    SupportBlindReduction.reduceThreeSAT_poly)

def solveSource (f : CNF Nat) : Option Bool := if withinThree f then solve (signed f) else some false

theorem solveSource_exact {f : CNF Nat} {b : Bool} (hit : solveSource f = some b) : b = true ↔ f ∈ ThreeSAT := by
  unfold solveSource at hit
  split at hit
  · rename_i width
    have signedSat := (signed_exact f).trans ((DemandSharedSign.job_exact f).trans (DemandFixedImage.encode_exact f))
    exact (solve_exact hit).trans (signedSat.trans (and_iff_right (withinThree_exact.mp width)).symm)
  · rename_i wide
    obtain rfl := (Option.some.inj hit).symm
    exact iff_of_false Bool.false_ne_true (fun mem => wide (withinThree_exact.mpr mem.1))

theorem solveSource_poly : ComputableInPolyTime solveSource C (encOption B) :=
  withinThree_poly.ite (solve_poly.comp (CNF.computableInPolyTime_relabel DemandSharedSign.signName_poly))
    (const (some false))

end CanonicalResidual.SemanticPivotFactor
