import ResidualBinaryOneHotShorteningRun

namespace CanonicalResidual.BinaryOneHotShortening

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle encOracle)
open CanonicalResidual.PinSummary.ExteriorScope.GuardedPrivateEnvelope (pins_poly)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination (narrow narrow_poly)

set_option maxRecDepth 19500
set_option maxHeartbeats 2500000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev O := encOracle
private abbrev T := encPair L (encPair L L)
private abbrev Q := encPair O T
private abbrev S := encPair B F
private abbrev V := encOption B

private theorem short_test_poly :
    ComputableInPolyTime (fun r : Row => decide (r.length ≤ 2)) R B :=
  unary_le' (length_list L) (const (encOut := encUnary) 2)

private theorem base_poly : ComputableInPolyTime base F F := filter short_test_poly

attribute [local irreducible] ProjectedPins.Shared.check in
theorem one_poly :
    ComputableInPolyTime (fun p : Oracle × (Lit × Lit × Lit) => one p.1 p.2.1 p.2.2.1 p.2.2.2)
      Q B := by
  let t := snd O T
  let y := CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.negate_poly.comp t.snd'.fst'
  let z := CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.negate_poly.comp t.snd'.snd'
  exact pins_poly.comp ((fst O T).prod (cons' t.fst' (cons' y (cons' z (const (encOut := R) [])))))

attribute [local irreducible] one in
private theorem pick_poly :
    ComputableInPolyTime (fun p : Oracle × (Lit × Lit × Lit) => pick p.1 p.2.1 p.2.2.1 p.2.2.2)
      Q R := by
  let ctx := fst O T
  let t := snd O T
  let x := t.fst'
  let y := t.snd'.fst'
  let z := t.snd'.snd'
  let tail := cons' z (const (encOut := R) [])
  let full := cons' x (cons' y tail)
  let maybeX := one_poly
  let maybeY := one_poly.comp (ctx.prod (y.prod (x.prod z)))
  let maybeZ := one_poly.comp (ctx.prod (z.prod (x.prod y)))
  exact maybeX.ite (maybeY.ite (maybeZ.ite full (cons' x (cons' y (const (encOut := R) []))))
      (cons' x tail)) (cons' y tail)

attribute [local irreducible] pick in
theorem shorten_poly :
    ComputableInPolyTime (fun p : Oracle × Row => shorten p.1 p.2) (encPair O R) R := by
  let row := snd O R
  let fallback := const (encIn := encPair O R) (encOut := L) (0,false)
  let tail := (ComputableInPolyTime.tail (encA := L)).comp row
  let tail₂ := (ComputableInPolyTime.tail (encA := L)).comp tail
  let a := listHeadDWithInput row fallback
  let b := listHeadDWithInput tail fallback
  let c := listHeadDWithInput tail₂ fallback
  let exactThree := decide_eq' ((length_list L).comp row) (const (encOut := encUnary) 3)
  let shortened := pick_poly.comp ((fst O R).prod (a.prod (b.prod c)))
  exact (exactThree.ite shortened row).of_enc_eq (fun ⟨o,r⟩ => by
    rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,rs⟩⟩⟩⟩ <;> rfl)

attribute [local irreducible] base shorten in
theorem sweep_poly : ComputableInPolyTime sweep F F := by
  let table := _root_.CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable.build_poly.comp base_poly
  let keep := mapWithInput (f := fun (input : Rows × Oracle) r => shorten input.2 r) (fst F O)
    (shorten_poly.comp ((fst (encPair F O) R).snd'.prod (snd (encPair F O) R)))
  exact keep.comp (id'.prod table)

theorem sweep_bits (f : Rows) : (F (sweep f)).length ≤ (F f).length := by
  unfold sweep
  apply length_encList_map_le R R
  intro row _
  exact length_encList_sublist L (row_sublist _ row)

theorem tick_bits (s : State) : (S (tick s)).length ≤ (S s).length := by
  obtain ⟨done,f⟩ := s
  cases done
  · have next := sweep_bits f
    simp only [tick,S,length_encPair,encBool_apply,List.length_singleton,Bool.false_eq_true,ite_false]
    omega
  · exact le_rfl

attribute [local irreducible] sweep in
private theorem tick_poly : ComputableInPolyTime tick S S := by
  let f := snd B F
  let ready := f.prod (sweep_poly.comp f)
  let next := snd F F
  let stage := (beq next (fst F F)).prod next
  exact (fst B F).ite id' (stage.comp ready)

theorem run_poly : ComputableInPolyTime run F F := by
  have loop := iterate_of_bounded_growth (encIn := F) (encState := S)
    (length_list R) ((const false (encOut := B)).prod (id' (encIn := F)))
    tick_poly (growth := 0) (fun s => by simpa only [Nat.add_zero] using tick_bits s)
  exact loop.snd'

private theorem all_binary_poly : ComputableInPolyTime allBinary F B := by
  let test (_ : Rows) (r : Row) := decide (r.length ≤ 2)
  have time : ComputableInPolyTime (fun p : Rows × Row => test p.1 p.2) (encPair F R) B :=
    short_test_poly.comp (snd F R)
  exact allWithInput (test := test) (id' (encIn := F)) time

attribute [local irreducible] CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.SharedForest.PhaseMerge.TwoPort.PinnedBinary.RowQuotient.solve in
private theorem dispatch_poly : ComputableInPolyTime dispatch F V :=
  all_binary_poly.ite ((optionSome B).comp TwoSAT.computableInPolyTime_solve) CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.SharedForest.PhaseMerge.TwoPort.PinnedBinary.RowQuotient.solve_poly

attribute [local irreducible] CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.SharedForest.PhaseMerge.TwoPort.PinnedBinary.RowQuotient.solve dispatch run narrow in
theorem solve_poly : ComputableInPolyTime solve F V := by
  let first := dispatch_poly.comp run_poly
  let old := CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.SharedForest.PhaseMerge.TwoPort.PinnedBinary.RowQuotient.solve_poly
  let retry := optionElimWithInput (body := fun (_ : Rows) b => some b) first old
    ((optionSome B).comp (snd F B))
  exact (narrow_poly.ite retry old).of_enc_eq (fun f => by
    unfold solve
    cases narrow f
    · rfl
    · simp only [ite_true,Function.comp_apply]
      cases dispatch (run f) <;> rfl)

#print axioms one_poly
#print axioms shorten_poly
#print axioms sweep_poly
#print axioms tick_bits
#print axioms run_poly
#print axioms solve_poly

end CanonicalResidual.BinaryOneHotShortening
