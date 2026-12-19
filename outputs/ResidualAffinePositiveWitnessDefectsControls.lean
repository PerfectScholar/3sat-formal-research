import ResidualAffinePositiveWitnessDefectsNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.PositiveDefects

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open Conditioned.Shared.Absorbed.PrivateGroupMass (locked_exact)
open CanonicalResidual.PinSummary.MomentBall (selections)
open Conditioned.Shared.Absorbed.PrivateGroupProjection.Eliminate.BoundaryLower
  (ports hitPairs encoded source source_exact)

set_option maxHeartbeats 1600000
set_option maxRecDepth 19500

def pairedMenu (n : Nat) : List Names := (List.range n).map fun i => [2*i,2*i+1]

theorem pairedMenu_exact (n : Nat) (a : Assignment) :
    (∃ term ∈ pairedMenu n, ∀ v ∈ term,a v = true) ↔ hitPairs n a := by
  constructor
  · rintro ⟨term,ht,good⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
    exact ⟨i,List.mem_range.mp hi,good _ (by simp),good _ (by simp)⟩
  · rintro ⟨i,hi,left,right⟩
    refine ⟨[2*i,2*i+1],List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩,?_⟩
    simpa only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
      using And.intro left right

/-- This uses the positive relation of the selector/carry CNF in #1800. The
affine context is allowed to couple any of the exterior ports. -/
theorem source_context_exact (n : Nat) (F : Equations)
    (outside : ∀ e ∈ F,e.vars ⊆ ports n) :
    (∃ a : Assignment,F.Holds a ∧ (encoded n).eval a = true) ↔
      ∃ a, satisfied (F,[pairedMenu n]) a := by
  have one (a : Assignment) : satisfied (F,[pairedMenu n]) a ↔ F.Holds a ∧ hitPairs n a := by
    simpa only [satisfied,List.forall_mem_singleton] using
      and_congr_right_iff.mpr (fun _ : F.Holds a => pairedMenu_exact n a)
  constructor
  · rintro ⟨a,ha,encodedHolds⟩
    have sourceHolds := (source_exact n a).mp ⟨a,(locked_exact ..).mpr ⟨
      (by intro e he; exact (List.not_mem_nil he).elim),fun _ _ => rfl⟩,encodedHolds⟩
    exact ⟨a,(one a).mpr ⟨ha,sourceHolds⟩⟩
  · rintro ⟨a,ha⟩
    obtain ⟨board,hasPair⟩ := (one a).mp ha
    obtain ⟨b,reads,yes⟩ := (source_exact n a).mpr hasPair
    have same := ((locked_exact ..).mp reads).2
    refine ⟨b,fun e he => ?_,yes⟩
    change (e.vars.map b).sum = e.rhs
    rw [List.map_congr_left (fun v hv => same v (outside e he hv))]
    exact board e he

private def manyMenus : Problem :=
  (List.replicate 4 ⟨List.range 24,true⟩,
    (List.range 12).map fun i => [[2*i],[2*i+1]])

theorem many_menus_controls :
    (prepare manyMenus).1.length = 1 ∧
    (selections 1 (XORSAT.labels (prepare manyMenus).1)).length = 25 ∧
    run 0 manyMenus = none ∧ run 1 manyMenus = some true := by
  decide +kernel

private def jointFail : Problem := ([⟨[0,1],true⟩],[[[0]],[[1]]])

theorem separate_witnesses_do_not_glue :
    run 1 (jointFail.1,[[[0]]]) = some true ∧
    run 1 (jointFail.1,[[[1]]]) = some true ∧
    run 1 jointFail = some false := by
  decide +kernel

private def lowerSource : Problem := ([⟨[0,1],true⟩],[pairedMenu 24])

theorem source_context_controls :
    run 1 lowerSource = some true ∧
    run 1 ([⟨[0],false⟩,⟨[2],false⟩],[pairedMenu 2]) = none ∧
    run 2 ([⟨[0],false⟩,⟨[2],false⟩],[pairedMenu 2]) = some false := by
  decide +kernel

end CanonicalResidual.PhaseJoin.AffineObservationRank.PositiveDefects
