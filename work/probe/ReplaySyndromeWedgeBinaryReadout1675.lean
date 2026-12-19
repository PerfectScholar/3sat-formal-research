import ResidualLinearPacketSyndromeWedgeBinaryReadout
import ReplaySyndromeWedgeComponentReadout1674

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.AffineSource.BinaryReadout.Replay

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin
open CanonicalResidual.NonGrowingPivot.Overlap.PairModes
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors

set_option maxHeartbeats 3000000
set_option maxRecDepth 15700

private def Anchored (s : State) : Prop :=
  ∀ w ∈ s.2.2, w.1 = 0 ∧ w.2.1 ≠ 0 ∧ w.2.2 ≠ 0 ∧ w.2.1 ≠ w.2.2

private theorem free_anchor {s : State} (empty : active s = []) (shape : Anchored s) (b : Potential) :
    (observed (ComponentReadout.mixed s)).1.Holds b := by
  apply ComponentReadout.observed_free _ b
  intro values
  let a : Potential := fun v => if v = 0 then false else values (ComponentReadout.readoutName (0,v))
  have base : (active s).Holds a := by simp [empty,AffineSystem.Holds]
  refine ⟨ComponentReadout.embed a,ComponentReadout.embed_board base,?_⟩
  intro v hv
  obtain ⟨r,hr,sign,seen⟩ := CNF.mem_vars.mp hv
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hr)
  obtain ⟨center,one,two,_⟩ := shape w hw
  have aligned (j : Nat) (hj : j ≠ 0) :
      ComponentReadout.embed a (ComponentReadout.readoutName (0,j)) = values (ComponentReadout.readoutName (0,j)) := by
    rw [ComponentReadout.embed_readout]
    simp [edgeBit,a,hj]
  have names : v = ComponentReadout.readoutName (0,w.2.1) ∨
      v = ComponentReadout.readoutName (0,w.2.2) := by
    simpa [ComponentReadout.readoutClause,xy,xz,center]
      using (List.mem_map_of_mem (f := Prod.fst) seen)
  rcases names with rfl | rfl
  · exact aligned _ one
  · exact aligned _ two

private theorem anchor_fixed {s : State} (empty : active s = []) (shape : Anchored s) : step s = s := by
  apply (step_fixed_iff _).mpr
  intro w hw
  obtain ⟨center,one,two,unequal⟩ := shape w hw
  have diff (u v : Nat) (unequal : u ≠ v) : SourceSeeds.tests [] (u,v) = false := by
    apply Bool.eq_false_iff.mpr
    intro rejected
    let model : Potential := fun x => decide (x = u)
    have yes : edgeBit model (u,v) = true := by simp [edgeBit,model,Ne.symm unequal]
    have no := (SourceSeeds.tests_exact _ _).mp rejected model (by simp [AffineSystem.Holds])
    rw [yes] at no
    contradiction
  have first : SourceSeeds.tests [] (xy w) = false :=
    diff _ _ (by simpa only [center] using one.symm)
  have second : SourceSeeds.tests [] (xz w) = false :=
    diff _ _ (by simpa only [center] using two.symm)
  have third : SourceSeeds.tests [] (yz w) = false := diff _ _ unequal
  have zero : trial [] w false false = true := (trial_exact _ _ _ _).mpr
    ⟨fun _ => false,rfl,rfl,by simp [AffineSystem.Holds]⟩
  simp [inspectOne,empty,zero,first,second,third]

private theorem anchor_model {s : State} (empty : active s = []) (shape : Anchored s) : ∃ a, Fulfills s a := by
  let a : Potential := fun v => decide (v ≠ 0)
  refine ⟨a,by simp [empty,AffineSystem.Holds],?_⟩
  intro w hw
  obtain ⟨center,one,_,_⟩ := shape w hw
  exact Or.inl (by simp [edgeBit,a,center,one])

private theorem anchor_solve {s : State} (empty : active s = []) (shape : Anchored s) : solve s = some true := by
  have stable := anchor_fixed empty shape
  have held (k : Nat) : (step^[k]) s = s := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',ih,stable]
  have unshaken : CoverFour.fastClose s = s := by rw [CoverFour.fastClose_eq,close,held]
  have sat := anchor_model empty shape
  rw [solve,unshaken]
  unfold judge
  cases old : CoverFour.judge s with
  | some b =>
    have yes := (CoverFour.judge_exact stable old).mpr sat
    simp [yes]
  | none =>
    have done := direct_ready_of_free (ComponentReadout.mixed s)
      (fun r hr => (ComponentReadout.mixed_width s hr).le) (free_anchor empty shape)
    cases h : direct (ComponentReadout.mixed s) with
    | none => simp [h] at done
    | some b =>
      have yes := (direct_exact h).mpr ((ComponentReadout.mixed_exact s).mpr sat)
      simp [mixedJudge,h,yes]

theorem path_solves_for_every_size (n : Nat) : solve (ComponentReadout.Replay.path n) = some true := by
  apply anchor_solve
  · rfl
  · intro w hw
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hw
    change (0 : Nat) = 0 ∧ i+1 ≠ 0 ∧ i+2 ≠ 0 ∧ i+1 ≠ i+2
    omega

def ternaryWithPath (start n : Nat) : State :=
  ([⟨[0,1,2,3],false⟩],[],[(0,1,2),(0,2,3)] ++ (List.range n).map (fun i => (0,i+start,i+start+1)))

def inspectState (s : State) : List (Nat × Option Bool × Option Bool) × Option Bool × Option Bool × Option Bool :=
  let closed := CoverFour.fastClose s
  let q := ComponentReadout.mixed closed
  let profile := (Joint.packets q).map fun p =>
    (p.2.length,binaryJudge p,AffineClauseVolume.BoundedOverlap.solve p)
  (profile,binaryJudge (Joint.normalized (observed q)),ComponentReadout.solve s,solve s)

#eval inspectState (ComponentReadout.Replay.path 10)
#eval inspectState (ternaryWithPath 10 10)
#eval inspectState (ternaryWithPath 3 10)

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.AffineSource.BinaryReadout.Replay
