import ResidualBinaryHeadBundlesRun

namespace CanonicalResidual.BinaryHeadBundles

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle encOracle)
open CanonicalResidual.PinSummary.ExteriorScope.GuardedPrivateEnvelope (pins_poly)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination (narrow narrow_poly)
open BinaryOneHotShortening (base)

set_option maxRecDepth 19500
set_option maxHeartbeats 2900000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev H := encPair L L
private abbrev Hs := encList H
private abbrev Ts := encPair L H
private abbrev Rec := encPair H L
private abbrev Recs := encList Rec
private abbrev O := encOracle
private abbrev D := encPair O Hs
private abbrev U := encPair (encPair O H) R
private abbrev S := encPair B F
private abbrev V := encOption B

private theorem key_poly : ComputableInPolyTime CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.SharedForest.PhaseMerge.TwoPort.PinnedBinary.RowQuotient.key L N := by
  let timesTwo := binary_mul' (const (encOut := N) 2) (fst N B)
  let bit := (snd N B).ite (const (encOut := N) 1) (const (encOut := N) 0)
  exact (binary_add' timesTwo bit).of_enc_eq (fun ⟨v,b⟩ => by cases b <;> rfl)

attribute [local irreducible] CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.SharedForest.PhaseMerge.TwoPort.PinnedBinary.RowQuotient.key in
theorem order_poly :
    ComputableInPolyTime (fun p : Lit × Lit => order p.1 p.2) H H := by
  let x := fst L L
  let y := snd L L
  exact ite_decide (binary_le' (key_poly.comp x) (key_poly.comp y)) id' (y.prod x)

private def readTriple (r : Row) : Lit × Lit × Lit :=
  (r.headD (0,false),r.tail.headD (0,false),r.tail.tail.headD (0,false))

private theorem read_triple_poly : ComputableInPolyTime readTriple R Ts := by
  let list := id' (encIn := R)
  let fallback := const (encIn := R) (encOut := L) (0,false)
  let tail := (ComputableInPolyTime.tail (encA := L)).comp list
  let last := (ComputableInPolyTime.tail (encA := L)).comp tail
  exact (listHeadDWithInput list fallback).prod
    ((listHeadDWithInput tail fallback).prod (listHeadDWithInput last fallback))

private theorem exact_three_poly :
    ComputableInPolyTime (fun r : Row => decide (r.length = 3)) R B :=
  decide_eq' (length_list L) (const (encOut := encUnary) 3)

attribute [local irreducible] order in
private theorem entry_poly : ComputableInPolyTime entry R Recs := by
  let x := fst L H
  let y := (snd L H).fst'
  let z := (snd L H).snd'
  let xy := (order_poly.comp (x.prod y)).prod z
  let xz := (order_poly.comp (x.prod z)).prod y
  let yz := (order_poly.comp (y.prod z)).prod x
  let all := cons' xy (cons' xz (cons' yz (const (encOut := Recs) [])))
  exact (exact_three_poly.ite (all.comp read_triple_poly) (const (encOut := Recs) [])).of_enc_eq (fun r => by
    rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,tail⟩⟩⟩⟩ <;> rfl)

theorem records_poly : ComputableInPolyTime records F Recs :=
  flatMapWithInput (f := fun (_ : Rows) r => entry r) id' (entry_poly.comp (snd F R))

private theorem tails_poly :
    ComputableInPolyTime (fun p : List Record × Head => tailsOf p.1 p.2) (encPair Recs H) R := by
  let ctx := fst (encPair Recs H) Rec
  let row := snd (encPair Recs H) Rec
  let selected := filterWithInput (test := fun (p : List Record × Head) r => r.1 == p.2)
    (fst Recs H) (beq row.fst' ctx.snd')
  exact (map (snd H L)).comp selected

theorem heads_poly : ComputableInPolyTime heads Recs Hs :=
  (AutarkyProfile.dedup_poly H).comp (map (fst H L))

theorem viable_poly :
    ComputableInPolyTime (fun p : (Oracle × Head) × List Lit => viable p.1.1 p.1.2 p.2) U B := by
  let h := (fst (encPair O H) R).snd'
  let neg1 := CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.negate_poly.comp h.fst'
  let neg2 := CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.negate_poly.comp h.snd'
  exact pins_poly.comp ((fst (encPair O H) R).fst'.prod (cons' neg1 (cons' neg2 (snd (encPair O H) R))))

attribute [local irreducible] viable heads tailsOf in
private theorem dead_poly :
    ComputableInPolyTime (fun p : Oracle × List Record => deadOf p.1 p.2) (encPair O Recs) Hs := by
  let outer := encPair O Recs
  let context := fst outer H
  let h := snd outer H
  let tails := tails_poly.comp (context.snd'.prod h)
  let test := bool_not.comp (viable_poly.comp ((context.fst'.prod h).prod tails))
  exact filterWithInput (test := fun (p : Oracle × List Record) h => !viable p.1 h (tailsOf p.2 h))
    (heads_poly.comp (snd O Recs)) test

private theorem base_poly : ComputableInPolyTime base F F :=
  filter (unary_le' (length_list L) (const (encOut := encUnary) 2))

attribute [local irreducible] base records deadOf in
theorem ready_poly : ComputableInPolyTime ready F D := by
  let oracle := _root_.CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable.build_poly.comp base_poly
  let combine := (fst O Recs).prod dead_poly
  exact combine.comp (oracle.prod records_poly)

attribute [local irreducible] order BinaryOneHotShortening.shorten in
theorem compress_poly :
    ComputableInPolyTime (fun p : Ready × Row => compress p.1 p.2) (encPair D R) R := by
  let state := fst D Ts
  let known := state.snd'
  let t := snd D Ts
  let x := t.fst'
  let y := t.snd'.fst'
  let z := t.snd'.snd'
  let tail := cons' z (const (encOut := R) [])
  let xy := cons' x (cons' y (const (encOut := R) []))
  let xz := cons' x tail
  let yz := cons' y tail
  let full := cons' x (cons' y tail)
  let haveXY := contains known (order_poly.comp (x.prod y))
  let haveXZ := contains known (order_poly.comp (x.prod z))
  let haveYZ := contains known (order_poly.comp (y.prod z))
  let fallback := BinaryOneHotShortening.shorten_poly.comp (state.fst'.prod full)
  let body := haveXY.ite xy (haveXZ.ite xz (haveYZ.ite yz fallback))
  let row := snd D R
  let applyOne := body.comp ((fst D R).prod (read_triple_poly.comp row))
  exact ((exact_three_poly.comp row).ite applyOne row).of_enc_eq (fun ⟨d,r⟩ => by
    rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,tail⟩⟩⟩⟩ <;> rfl)

attribute [local irreducible] ready compress in
theorem sweep_poly : ComputableInPolyTime sweep F F := by
  let applyOne := compress_poly.comp ((fst (encPair F D) R).snd'.prod (snd (encPair F D) R))
  let changeAll := mapWithInput (f := fun (p : Rows × Ready) r => compress p.2 r) (fst F D) applyOne
  exact changeAll.comp (id'.prod ready_poly)

theorem sweep_bits (f : Rows) : (F (sweep f)).length ≤ (F f).length := by
  unfold sweep
  apply length_encList_map_le R R
  intro r _
  exact length_encList_sublist L (compress_sublist _ r)

theorem tick_bits (s : BinaryOneHotShortening.State) : (S (tick s)).length ≤ (S s).length := by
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

attribute [local irreducible] BinaryOneHotShortening.solve run narrow in
theorem solve_poly : ComputableInPolyTime solve F V := by
  let first := BinaryOneHotShortening.solve_poly.comp run_poly
  let old := BinaryOneHotShortening.solve_poly
  let tryBoth := optionElimWithInput (body := fun (_ : Rows) b => some b) first old
    ((optionSome B).comp (snd F B))
  exact (narrow_poly.ite tryBoth old).of_enc_eq (fun f => by
    unfold solve
    cases narrow f
    · rfl
    · simp only [ite_true,Function.comp_apply]
      cases BinaryOneHotShortening.solve (run f) <;> rfl)

#print axioms order_poly
#print axioms records_poly
#print axioms heads_poly
#print axioms viable_poly
#print axioms ready_poly
#print axioms compress_poly
#print axioms sweep_poly
#print axioms run_poly
#print axioms solve_poly

end CanonicalResidual.BinaryHeadBundles
