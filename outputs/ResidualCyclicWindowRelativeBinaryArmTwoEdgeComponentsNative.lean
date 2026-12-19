
import ResidualCyclicWindowRelativeBinaryArmTwoEdgeComponents

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open AffineAbsorption (State)
open CanonicalResidual.PinSummary.ExteriorScope

set_option maxHeartbeats 500000
set_option maxRecDepth 15500
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev B := encBool
private abbrev F := encCNF
private abbrev G := XORSAT.encoding
private abbrev R := BatchBinary.encRow
private abbrev S := encPair G F
private abbrev O := encOption B
private abbrev Job := encPair U G
private abbrev Side := encPair U B

attribute [local irreducible] AffineObservationRank.Components.pieces Boundary.finish GuardFactor.collect in
theorem solvePieces_poly (cap : Nat) : ComputableInPolyTime (solvePieces cap) S O := by
  have packets : ComputableInPolyTime AffineObservationRank.Components.pieces S (encList S) :=
    AffineObservationRank.Components.pieces_poly
  have stored : ComputableInPolyTime
      (fun xs : List State => xs.map (Boundary.finish cap)) (encList S) (encList O) :=
    map (Boundary.finish_poly cap)
  unfold solvePieces
  exact GuardFactor.collect_poly.comp (stored.comp packets)

attribute [local irreducible] solvePieces reduced in
theorem branch_poly (cap : Nat) :
    ComputableInPolyTime (fun p : (Nat × Bool) × Rows => branch cap p.1.1 p.1.2 p.2)
      (encPair Side G) O := by
  unfold branch
  exact (solvePieces_poly cap).comp Orientation.reduced_poly

private theorem header_poly : ComputableInPolyTime Boundary.header S U :=
  unary_div' (unary_sub' ((length_list R).comp (snd G F)) (const 2)) (const 3)

private theorem merge_poly : ComputableInPolyTime merge (encPair O O) O :=
  ComputableInPolyTime.of_finite _

attribute [local irreducible] branch Boundary.header recognized merge in
theorem attempt_poly (cap : Nat) : ComputableInPolyTime (attempt cap) S O := by
  let m := fst U G
  let r := snd U G
  let scan (flag : Bool) := (branch_poly cap).comp ((m.prod (const (encOut := B) flag)).prod r)
  let both := merge_poly.comp ((scan false).prod (scan true))
  have input : ComputableInPolyTime (fun s : State => (Boundary.header s,s.1)) S Job :=
    header_poly.prod (fst G F)
  let program := recognized_poly.ite (both.comp input) (const none)
  exact program.of_enc_eq (fun s => by rw [attempt_eq_merge]; rfl)

attribute [local irreducible] attempt Orientation.solveMixed in
theorem solveMixed_poly (cap : Nat) : ComputableInPolyTime (solveMixed cap) S O :=
  BinaryTorsoPath.Mixed.orElse_poly (attempt_poly cap) (Orientation.solveMixed_poly cap)

attribute [local irreducible] attempt TwoEdgePaths.image in
theorem tryCNF_poly (cap : Nat) : ComputableInPolyTime (tryCNF cap) F O :=
  (attempt_poly cap).comp TwoEdgePaths.image_poly

def decision (cap : Nat) (f : CNF Nat) : Bool := (tryCNF cap f).getD false

theorem P_eq_NP_of_local_image_rank (cap : Nat)
    (bound : ∀ f : CNF Nat, (∀ r ∈ f,r.length ≤ 3) → ∀ t,
      ∀ p ∈ Pieces (reduced (Boundary.header (TwoEdgePaths.image f)) t (TwoEdgePaths.image f).1),
        Available cap p) {I : Type} (enc : I ↪ List Bool) : Cslib.Complexity.P enc = NP enc := by
  apply ThreeSAT_npComplete.P_eq_NP_of_mem_P _ enc
  apply mem_P.mpr
  refine ⟨decision cap,optionGetDWithInput (tryCNF_poly cap) (const false),fun f => ?_⟩
  by_cases width : ∀ r ∈ f,r.length ≤ 3
  · have ready := attempt_ready (cap := cap) (image_admitted f) (bound f width)
    obtain ⟨b,hit⟩ := Option.isSome_iff_exists.mp ready
    have accepted : tryCNF cap f = some b := hit
    simpa [decision,accepted] using (tryCNF_exact accepted).symm
  · cases hit : tryCNF cap f with
    | none =>
      have bad : f ∉ ThreeSAT := fun yes => width yes.1
      simp [decision,hit,bad]
    | some b => simpa [decision,hit] using (tryCNF_exact hit).symm

#print axioms solvePieces_poly
#print axioms branch_poly
#print axioms attempt_poly
#print axioms solveMixed_poly
#print axioms tryCNF_poly
#print axioms P_eq_NP_of_local_image_rank

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component
