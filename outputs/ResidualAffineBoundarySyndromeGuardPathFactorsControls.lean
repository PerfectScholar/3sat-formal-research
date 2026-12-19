import ResidualAffineBoundarySyndromeGuardPathFactorsNative
import ResidualAffineBoundarySyndromeGuardPathFactorsLadder

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.Factors.Controls

open Cslib.Logic.PL
open Cofactor (Assignment)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.GuardReach
  (Wire ReachEnd Respects active active_mem on full clash clash_exact reach_iff_no_model)

set_option maxHeartbeats 500000
set_option maxRecDepth 3500

attribute [local irreducible] blocks clash

def bypass (tag : Literal Nat) (ws : List Wire) : List Wire := (some tag,(0,1)) :: ws

theorem bypass_breaks_precedence (tag : Literal Nat) (ws : List Wire) {u : Nat}
    (interior : u ≠ 0) (different : u ≠ 1) : precedes (bypass tag ws) u 1 = false := by
  have openEdge : (0,1) ∈ active (prune (bypass tag ws) u) (fun _ => true) := by
    apply active_mem.mpr
    refine ⟨(some tag,(0,1)),List.mem_filter.mpr ⟨List.mem_cons_self,?_⟩,rfl,rfl⟩
    simp [away,Ne.symm interior,Ne.symm different]
  have trace : Between (active (prune (bypass tag ws) u) (fun _ => true)) 0 1 := .single openEdge
  have fullPath := (localize_exact ..).mpr trace
  have found : clash (full (localize (prune (bypass tag ws) u) 0 1)) = true := by
    apply (clash_exact _).mpr
    rw [full_active]
    exact fullPath
  simp [precedes,interior,different,found]

private theorem bypass_keeps_direct {ws : List Wire} {tag : Literal Nat} {cap : Nat}
    (path : ReachEnd (network (blocks cap (bypass tag ws)))) :
    (0,1) ∈ network (blocks cap (bypass tag ws)) := by
  by_contra no
  let a : Assignment := fun v => v == 0
  have rules : Respects (network (blocks cap (bypass tag ws))) a := by
    intro e edge start
    obtain ⟨q,listed,rfl⟩ := List.mem_map.mp edge
    have mandatory := (blocks_sound listed).2.1
    by_cases zero : q.1.2 = 0
    · simp [a,zero]
    by_cases one : q.1.2 = 1
    · have source : q.1.1 = 0 := by simpa [a] using start
      exact (no (List.mem_map.mpr ⟨q,listed,Prod.ext source one⟩)).elim
    rw [bypass_breaks_precedence tag ws zero one] at mandatory
    contradiction
  exact (reach_iff_no_model _).mp path ⟨a,rfl,rfl,rules⟩

private def turnOff (tag : Literal Nat) (flag : Literal Nat → Bool) (l : Literal Nat) : Bool :=
  if l = tag then false else flag l

private theorem bypass_off {ws : List Wire} {tag : Literal Nat}
    (fresh : ∀ w ∈ ws, w.1 ≠ some tag) (flag : Literal Nat → Bool) :
    active (bypass tag ws) (turnOff tag flag) = active ws flag := by
  simp only [active,bypass,List.filter_cons,on,Option.elim_some,turnOff,ite_true,Bool.false_eq_true,ite_false]
  congr 1
  apply List.filter_congr
  intro w hw
  cases h : w.1 with
  | none => rfl
  | some l =>
    have different : l ≠ tag := fun same => fresh w hw (same ▸ h)
    simp [turnOff,different]

theorem bypass_requires_direct_cover {ws : List Wire} {tag : Literal Nat} {cap : Nat} {out : Cuts}
    (fresh : ∀ w ∈ ws, w.1 ≠ some tag) (found : factor cap (bypass tag ws) = some out) :
    ∃ g : CNF Nat, g.length ≤ cap ∧ Covers ws g := by
  have path : ReachEnd (network (blocks cap (bypass tag ws))) := by
    unfold factor coverByBlocks at found
    split at found
    · rename_i yes
      exact (clash_exact _).mp yes
    · contradiction
  obtain ⟨⟨e,rows⟩,used,same⟩ := List.mem_map.mp (bypass_keeps_direct path)
  change e = (0,1) at same
  subst e
  obtain ⟨_,_,size,summary⟩ := blocks_sound used
  let keep (r : Clause Nat) := !r.contains tag
  have sub : (rows.filter keep).Sublist rows := List.filter_sublist
  refine ⟨rows.filter keep,sub.length_le.trans size,?_⟩
  intro flag
  have changeGraph : ReachEnd (active ws flag) ↔
      ReachEnd (active (localize (bypass tag ws) 0 1) (turnOff tag flag)) := by
    rw [localize_exact (bypass tag ws) 0 1 (turnOff tag flag),bypass_off fresh flag]
    rfl
  apply changeGraph.trans
  rw [summary (turnOff tag flag)]
  constructor
  · rintro ⟨r,hr,enabled⟩
    have absent : tag ∉ r := by
      intro bad
      have unusable := enabled tag bad
      simp [turnOff] at unusable
    have good : ∀ l ∈ r, l ≠ tag := fun _ hl eq => absent (eq ▸ hl)
    refine ⟨r,List.mem_filter.mpr ⟨hr,by simp [keep,List.contains_iff_mem,absent]⟩,?_⟩
    intro l hl
    simpa [turnOff,good l hl] using enabled l hl
  · rintro ⟨r,hr,enabled⟩
    obtain ⟨listed,off⟩ := List.mem_filter.mp hr
    have absent : tag ∉ r := by simpa [keep] using off
    refine ⟨r,listed,?_⟩
    intro l hl
    have different : l ≠ tag := fun eq => absent (eq ▸ hl)
    simpa [turnOff,different] using enabled l hl

theorem bypass_ladder_declines {n cap : Nat} {tag : Literal Nat}
    (fresh : ∀ w ∈ ladder n, w.1 ≠ some tag) (small : cap < 2^n) :
    factor cap (bypass tag (ladder n)) = none := by
  cases h : factor cap (bypass tag (ladder n)) with
  | none => rfl
  | some fs =>
    obtain ⟨g,size,meaning⟩ := bypass_requires_direct_cover fresh h
    have lower := ladder_cover_lower meaning
    omega

end CanonicalResidual.PhaseJoin.GuardPathProjection.Factors.Controls
