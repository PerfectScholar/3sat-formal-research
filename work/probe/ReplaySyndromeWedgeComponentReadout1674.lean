import ResidualLinearPacketSyndromeWedgeComponentReadoutScope
import ReplaySyndromeWedgeCoverFour1673

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.AffineSource.ComponentReadout.Replay

open Cslib.Logic.PL
open CanonicalResidual.PhaseJoin
open CanonicalResidual.NonGrowingPivot.Overlap.PairModes
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.PairBatch.Simple (normalEdge)

local notation "packets" => CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Joint.packets

set_option maxHeartbeats 2500000
set_option maxRecDepth 15000

private def petal (i : Nat) : Wedge := (0,2*i+1,2*i+2)

def star (n : Nat) : State := ([],[],(List.range n).map petal)

def path (n : Nat) : State :=
  ([],[],(List.range n).map (fun i => (0,i+1,i+2)))

theorem reversed_edge_shares_one_port :
    (ports [(0,1,2),(1,0,3)]).length = 3 ∧
      readoutName (0,1) = readoutName (1,0) := by
  decide +kernel

private theorem star_index {n : Nat} {r : Clause Nat} (hr : r ∈ (mixed (star n)).2) :
    ∃ i, r = readoutClause (petal i) := by
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hr)
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hw
  exact ⟨i,rfl⟩

private theorem petal_names {i v : Nat} (inside : v ∈ (readoutClause (petal i)).map Prod.fst) :
    v = readoutName (0,2*i+1) ∨ v = readoutName (0,2*i+2) := by
  simpa [readoutClause,petal,xy,xz] using inside

private theorem recover_readout {u v : Nat} (hu : 0 < u) (hv : 0 < v)
    (same : readoutName (0,u) = readoutName (0,v)) : u = v := by
  have h := (shared_iff _ _).mp same
  have eq : (0,u) = (0,v) := by simpa [normalEdge,hu,hv] using h
  exact congrArg Prod.snd eq

theorem star_observed_free (n : Nat) (b : Potential) :
    (CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.observed (mixed (star n))).1.Holds b := by
  apply observed_free _ b
  intro values
  let a : Potential := fun v => if v = 0 then false else values (readoutName (0,v))
  have base : (active (star n)).Holds a := by simp [star,active,Contraction.equations,AffineSystem.Holds]
  refine ⟨embed a,embed_board base,?_⟩
  intro v hv
  obtain ⟨r,hr,sign,seen⟩ := CNF.mem_vars.mp hv
  obtain ⟨i,rfl⟩ := star_index hr
  have aligned (j : Nat) (hj : j ≠ 0) :
      embed a (readoutName (0,j)) = values (readoutName (0,j)) := by
    rw [embed_readout]
    simp [edgeBit,a,hj]
  rcases petal_names (List.mem_map_of_mem (f := Prod.fst) seen) with rfl | rfl
  · exact aligned _ (by omega)
  · exact aligned _ (by omega)

theorem star_rows_separate (n : Nat) :
    ∀ r ∈ (mixed (star n)).2, ∀ t ∈ (mixed (star n)).2, ∀ v,
      v ∈ r.map Prod.fst → v ∈ t.map Prod.fst → r = t := by
  intro r hr t ht v hv hw
  obtain ⟨i,rfl⟩ := star_index hr
  obtain ⟨j,rfl⟩ := star_index ht
  suffices same : i = j by rw [same]
  rcases petal_names hv with one | one <;> rcases petal_names hw with two | two <;>
    have arith := recover_readout (by omega) (by omega) (one.symm.trans two) <;> omega

private theorem star_model (n : Nat) : ∃ a, Fulfills (star n) a := by
  let a : Potential := fun v => decide (v ≠ 0)
  refine ⟨a,by simp [star,active,Contraction.equations,AffineSystem.Holds],?_⟩
  intro w hw
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hw
  exact Or.inl (by simp [petal,edgeBit,a])

theorem star_readout_sat (n : Nat) : readoutJudge (star n) = some true := by
  have decided := ready_of_free_disjoint (star n) (star_rows_separate n) (star_observed_free n)
  cases h : readoutJudge (star n) with
  | none => simp [h] at decided
  | some b =>
    have yes := (readoutJudge_exact h).mpr (star_model n)
    rw [yes]

theorem star_fixed (n : Nat) : step (star n) = star n := by
  apply (step_fixed_iff _).mpr
  intro w hw
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hw
  have difference (u v : Nat) (neq : u ≠ v) : SourceSeeds.tests [] (u,v) = false := by
    apply Bool.eq_false_iff.mpr
    intro blocked
    let a : Potential := fun x => decide (x = u)
    have bit : edgeBit a (u,v) = true := by simp [edgeBit,a,Ne.symm neq]
    have equality := (SourceSeeds.tests_exact _ _).mp blocked a (by simp [AffineSystem.Holds])
    rw [bit] at equality
    contradiction
  have first : SourceSeeds.tests [] (xy (petal i)) = false := difference _ _ (by simp [petal])
  have second : SourceSeeds.tests [] (xz (petal i)) = false := difference _ _ (by simp [petal])
  have third : SourceSeeds.tests [] (yz (petal i)) = false := difference _ _ (by simp [petal])
  have zero : trial [] (petal i) false false = true := (trial_exact _ _ _ _).mpr
    ⟨fun _ => false,rfl,rfl,by simp [AffineSystem.Holds]⟩
  change inspectOne ([],petal i) = none
  simp [inspectOne,zero,first,second,third]

theorem star_solves_for_every_size (n : Nat) : solve (star n) = some true := by
  have held (k : Nat) : (step^[k]) (star n) = star n := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',ih,star_fixed]
  have same : CoverFour.fastClose (star n) = star n := by rw [CoverFour.fastClose_eq,close,held]
  rw [solve,same]
  unfold judge
  cases h : CoverFour.judge (star n) with
  | none => simpa [h] using star_readout_sat n
  | some b =>
    have sat := (CoverFour.judge_exact (star_fixed n) h).mpr (star_model n)
    simp [sat]

def compare (s : State) : List Nat × Option Bool × Option Bool :=
  let q := mixed (CoverFour.fastClose s)
  ((packets q).map (fun p => p.2.length),AffineClauseVolume.BoundedOverlap.solve q,solve s)

#eval compare (star 10)
#eval compare (path 10)
#eval compare CoverFour.Replay.five

#guard (compare (star 10)).2 == (none,some true)
#guard (compare (path 10)).2 == (none,none)
#guard (compare CoverFour.Replay.five).2 == (some false,some false)

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.AffineSource.ComponentReadout.Replay
