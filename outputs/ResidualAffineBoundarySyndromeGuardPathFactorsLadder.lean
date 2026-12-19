import ResidualAffineBoundarySyndromeGuardPathFactorsRun
import ResidualAffineBoundarySyndromeGuardPathProjectionLower

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.Factors

open Cslib.Logic.PL
open Cofactor (Assignment)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.GuardReach
  (Wire ReachEnd Respects active active_mem on full clash clash_exact)

set_option maxHeartbeats 2000000

def level (n v : Nat) : Nat := if v = 0 then 0 else if v = 1 then n+2 else v-1

private theorem level_inj {n x y : Nat} (hx : x ≤ n+2) (hy : y ≤ n+2) (same : level n x = level n y) :
    x = y := by
  have form (z : Nat) : (z = 0 ∧ level n z = 0) ∨ (z = 1 ∧ level n z = n+2) ∨
      (2 ≤ z ∧ level n z = z-1) := by
    by_cases z0 : z = 0
    · exact Or.inl ⟨z0,by simp [level,z0]⟩
    by_cases z1 : z = 1
    · exact Or.inr (Or.inl ⟨z1,by simp [level,z1]⟩)
    exact Or.inr (Or.inr ⟨by omega,by simp [level,z0,z1]⟩)
  rcases form x with ⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_⟩ <;>
    rcases form y with ⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_⟩ <;> omega

theorem ladder_wire_cases {n : Nat} {w : Wire} (used : w ∈ ladder n) :
    w = (none,(0,2)) ∨ w = (none,(n+2,1)) ∨ ∃ i < n, ∃ b, w = layerWire i b := by
  rcases List.mem_cons.mp used with first | more
  · exact Or.inl first
  · rcases List.mem_cons.mp more with last | stage
    · exact Or.inr (Or.inl last)
    · obtain ⟨i,hi,member⟩ := List.mem_flatMap.mp stage
      refine Or.inr (Or.inr ⟨i,List.mem_range.mp hi,?_⟩)
      rcases List.mem_cons.mp member with left | right
      · exact ⟨false,left⟩
      · exact ⟨true,List.mem_singleton.mp right⟩

private theorem ladder_wire_level {n : Nat} {w : Wire} (used : w ∈ ladder n) :
    w.2.1 ≤ n+2 ∧ w.2.2 ≤ n+2 ∧ level n w.2.2 = level n w.2.1 + 1 := by
  rcases ladder_wire_cases used with rfl | rfl | ⟨i,hi,b,rfl⟩
  · simp [level]
  · simp [level]
  · simp [level,layerWire]; omega

theorem ladder_precedes {n u v : Nat} (bound : u ≤ n+2) (ordered : level n u ≤ level n v) :
    precedes (ladder n) u v = true := by
  by_cases h0 : u = 0
  · simp [precedes,h0]
  · let a : Assignment := fun j => decide (level n j < level n u)
    have pos : 0 < level n u := by
      by_cases h1 : u = 1 <;> simp [level,h0,h1]
      omega
    have start : a 0 = true := by simpa [a,level] using pos
    have stop : a v = false := by simp [a,ordered]
    have respect : Respects (active (prune (ladder n) u) (fun _ => true)) a := by
      intro e he yes
      obtain ⟨w,hw,_,rfl⟩ := active_mem.mp he
      obtain ⟨used,awayFrom⟩ := List.mem_filter.mp hw
      obtain ⟨_,boundV,step⟩ := ladder_wire_level used
      simp only [a,decide_eq_true_eq] at yes ⊢
      by_contra tooFar
      have vIs : w.2.2 = u := level_inj boundV bound (by omega)
      simp [away,vIs] at awayFrom
    have no : ¬ Between (active (prune (ladder n) u) (fun _ => true)) 0 v :=
      fun route => (between_no_cut ..).mp route ⟨a,start,stop,respect⟩
    have miss : clash (full (localize (prune (ladder n) u) 0 v)) = false := by
      apply Bool.eq_false_iff.mpr
      intro reach
      have h := (clash_exact _).mp reach
      rw [full_active] at h
      exact no ((localize_exact ..).mp h)
    simp [precedes,miss]

theorem ladder_local {n u v : Nat} (hu : u ≤ n+2) (hv : v ≤ n+2)
    (step : level n v = level n u + 1) (flag : Literal Nat → Bool) :
    Between (active (ladder n) flag) u v ↔
      ∃ w ∈ ladder n, on flag w.1 = true ∧ w.2 = (u,v) := by
  constructor
  · intro route
    by_contra no
    let a : Assignment := fun j => decide (level n j ≤ level n u)
    have start : a u = true := by simp [a]
    have stop : a v = false := by simp [a,step]
    have rules : Respects (active (ladder n) flag) a := by
      intro e he yes
      obtain ⟨w,hw,on,rfl⟩ := active_mem.mp he
      obtain ⟨bs,bt,distance⟩ := ladder_wire_level hw
      simp only [a,decide_eq_true_eq] at yes ⊢
      by_contra far
      have left : w.2.1 = u := level_inj bs hu (by omega)
      have right : w.2.2 = v := level_inj bt hv (by omega)
      exact no ⟨w,hw,on,Prod.ext left right⟩
    exact (between_no_cut ..).mp route ⟨a,start,stop,rules⟩
  · intro witness
    exact .single (active_mem.mpr witness)

private theorem stage_mem {n i : Nat} (hi : i < n) (b : Bool) : layerWire i b ∈ ladder n := by
  refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,?_⟩))
  cases b <;> simp

private theorem source_mem (n : Nat) : ((none,(0,2)) : Wire) ∈ ladder n := List.mem_cons_self

private theorem sink_mem (n : Nat) : ((none,(n+2,1)) : Wire) ∈ ladder n :=
  List.mem_cons_of_mem _ List.mem_cons_self

private theorem always_step {ws : List Wire} {u v : Nat} (h : (none,(u,v)) ∈ ws) :
    Covers (localize ws u v) [[]] := by
  intro flag
  rw [localize_exact]
  have edge : (u,v) ∈ active ws flag := active_mem.mpr ⟨_,h,rfl,rfl⟩
  exact ⟨fun _ => ⟨[],List.mem_cons_self,by simp [Enables]⟩,fun _ => .single edge⟩

theorem ladder_stage_cover {n i : Nat} (hi : i < n) :
    Covers (localize (ladder n) (i+2) (i+3)) [[layerLabel i false],[layerLabel i true]] := by
  have ranges := ladder_wire_level (stage_mem hi false)
  change i+2 ≤ n+2 ∧ i+3 ≤ n+2 ∧ level n (i+3) = level n (i+2) + 1 at ranges
  intro flag
  rw [localize_exact,ladder_local ranges.1 ranges.2.1 ranges.2.2 flag]
  constructor
  · rintro ⟨w,hw,opened,ends⟩
    rcases ladder_wire_cases hw with rfl | rfl | ⟨j,_,b,rfl⟩
    · have wrong := congrArg Prod.fst ends
      simp at wrong
    · have wrong := congrArg Prod.snd ends
      simp at wrong
    · have jIs : j = i := by
        have eq := congrArg Prod.fst ends
        simp [layerWire] at eq
        exact eq
      subst j
      cases b
      · exact ⟨[layerLabel i false],by simp,by simpa [Enables,layerWire,on] using opened⟩
      · exact ⟨[layerLabel i true],by simp,by simpa [Enables,layerWire,on] using opened⟩
  · rintro ⟨r,hr,opened⟩
    rcases List.mem_cons.mp hr with rfl | rest
    · exact ⟨layerWire i false,stage_mem hi false,opened _ List.mem_cons_self,rfl⟩
    · obtain rfl := List.mem_singleton.mp rest
      exact ⟨layerWire i true,stage_mem hi true,opened _ List.mem_cons_self,rfl⟩

theorem ladder_factor_total (n : Nat) : (factor 2 (ladder n)).isSome = true := by
  apply factor_exists
  have sourceQ : 0 ∈ vertices (ladder n) ∧ 2 ∈ vertices (ladder n) := vertices_wire (source_mem n)
  have sinkQ : n+2 ∈ vertices (ladder n) ∧ 1 ∈ vertices (ladder n) := vertices_wire (sink_mem n)
  have first : (0,2) ∈ network (blocks 2 (ladder n)) := by
    apply blocks_discovers sourceQ.1 sourceQ.2 (by simp [precedes])
      (ladder_precedes (by omega) (by simp [level])) (always_step (source_mem n))
    decide
  have last : (n+2,1) ∈ network (blocks 2 (ladder n)) := by
    apply blocks_discovers sinkQ.1 sinkQ.2 (ladder_precedes (by omega) (by simp [level]))
      (by simp [precedes]) (always_step (sink_mem n))
    decide
  have stage (i : Nat) (hi : i < n) : (i+2,i+3) ∈ network (blocks 2 (ladder n)) := by
    have seen := stage_mem hi false
    obtain ⟨left,right⟩ := vertices_wire seen
    have bounded : i+2 ≤ n+2 ∧ i+3 ≤ n+2 ∧ level n (i+3) = level n (i+2) + 1 := ladder_wire_level seen
    obtain ⟨boundLeft,boundRight,step⟩ := bounded
    change i+2 ∈ vertices (ladder n) at left
    change i+3 ∈ vertices (ladder n) at right
    apply blocks_discovers left right
      (ladder_precedes boundLeft (by omega)) (ladder_precedes boundRight (by simp [level]; omega))
      (ladder_stage_cover hi)
    simp
  have run (i : Nat) (hi : i ≤ n) : Between (network (blocks 2 (ladder n))) 0 (i+2) := by
    induction i with
    | zero => exact .single first
    | succ i ih => exact (ih (by omega)).tail (stage i (by omega))
  exact (run n le_rfl).tail last

end CanonicalResidual.PhaseJoin.GuardPathProjection.Factors
