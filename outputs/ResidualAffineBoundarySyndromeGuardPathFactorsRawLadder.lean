import ResidualAffineBoundarySyndromeGuardPathFactorsLadder
import ResidualAffineBoundarySyndromeGuardPathFactorsNative

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.Factors.RawLadder

open Cslib.Logic.PL
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.GuardReach
  (Wire ReachEnd active on full clash clash_exact valid decoded parse emit exterior interior box tagEdge)
open CanonicalResidual.PhaseJoin.GuardPathProjection
  (Enables Covers visible ladder layerWire layerLabel)

set_option maxHeartbeats 2100000

def relabelWire (name : Literal Nat → Literal Nat) (w : Wire) : Wire := (w.1.map name,w.2)

theorem active_relabel (name : Literal Nat → Literal Nat) (ws : List Wire) (flag : Literal Nat → Bool) :
    active (ws.map (relabelWire name)) flag = active ws (flag ∘ name) := by
  unfold active
  rw [List.filter_map,List.map_map]
  congr 1
  apply List.filter_congr
  intro w _
  cases h : w.1 <;> simp [Function.comp_apply,relabelWire,on,h]

theorem covers_relabel {ws : List Wire} {g : CNF Nat} (cover : Covers ws g)
    (name : Literal Nat → Literal Nat) :
    Covers (ws.map (relabelWire name)) (g.map (List.map name)) := by
  intro flag
  rw [active_relabel,cover]
  constructor
  · rintro ⟨r,hr,enabled⟩
    refine ⟨r.map name,List.mem_map_of_mem hr,?_⟩
    rintro l mem
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp mem
    exact enabled k hk
  · rintro ⟨r,hr,enabled⟩
    obtain ⟨orig,ho,rfl⟩ := List.mem_map.mp hr
    exact ⟨orig,ho,fun l hl => enabled _ (List.mem_map_of_mem hl)⟩

private theorem vertices_relabel (name : Literal Nat → Literal Nat) (ws : List Wire) :
    vertices (ws.map (relabelWire name)) = vertices ws := by
  simp [vertices,List.flatMap_map,relabelWire]

private theorem localize_relabel (name : Literal Nat → Literal Nat) (ws : List Wire) (u v : Nat) :
    localize (ws.map (relabelWire name)) u v = (localize ws u v).map (relabelWire name) := by
  simp [localize,List.map_map,Function.comp_def,relabelWire,liftWire]

private theorem precedes_relabel (name : Literal Nat → Literal Nat) (ws : List Wire) (u v : Nat) :
    precedes (ws.map (relabelWire name)) u v = precedes ws u v := by
  simp [precedes,prune,List.filter_map,Function.comp_def,relabelWire,localize,List.map_map,full,liftWire]

theorem factor_relabel {cap : Nat} {ws : List Wire} (name : Literal Nat → Literal Nat)
    (old : (factor cap ws).isSome = true) : (factor cap (ws.map (relabelWire name))).isSome = true := by
  have original : ReachEnd (network (blocks cap ws)) := by
    apply (clash_exact _).mp
    by_contra no
    simp [factor,coverByBlocks,no] at old
  apply factor_exists
  apply Relation.ReflTransGen.mono _ _ _ original
  intro u v arc
  change (u,v) ∈ network (blocks cap ws) at arc
  obtain ⟨⟨e,body⟩,used,edgeIs⟩ := List.mem_map.mp arc
  change e = (u,v) at edgeIs
  subst e
  obtain ⟨whereUsed,hSite,found⟩ := List.mem_filterMap.mp used
  have noShift : whereUsed = (u,v) := by
    unfold block at found
    split at found
    · cases lift : CanonicalResidual.PhaseJoin.GuardPathProjection.summarize cap (localize ws whereUsed.1 whereUsed.2) with
      | none => simp [lift] at found
      | some rows =>
        have same : (whereUsed,rows) = ((u,v),body) := by simpa only [lift,Option.map_some,Option.some.injEq] using found
        exact congrArg Prod.fst same
    · contradiction
  subst whereUsed
  obtain ⟨head,hHead,tail,hTail,eq⟩ : ∃ head ∈ vertices ws, ∃ tail ∈ vertices ws, (head,tail) = (u,v) := by
    simpa [pairs,List.mem_flatMap,List.mem_map] using hSite
  cases eq
  obtain ⟨before,mandatory,small,cover⟩ := blocks_sound used
  apply blocks_discovers (by simpa only [vertices_relabel] using hHead)
    (by simpa only [vertices_relabel] using hTail)
    (by simpa only [precedes_relabel] using before)
    (by simpa only [precedes_relabel] using mandatory)
    (by rw [localize_relabel]; exact covers_relabel cover name)
  simpa only [List.length_map] using small

def moveName (n : Nat) (l : Literal Nat) : Literal Nat := (l.1 + (n+1),l.2)

def stageRow (n i : Nat) (b : Bool) : Clause Nat :=
  [moveName n (layerLabel i b),(i,false),(i+1,true)]

def input (n : Nat) : CNF Nat :=
  [(0,true)] :: [(n,false)] :: (List.range n).flatMap fun i => [stageRow n i false,stageRow n i true]

theorem lead_mem {n v : Nat} :
    v ∈ leadNames (input n) ↔ ∃ i < n, ∃ b, v = (moveName n (layerLabel i b)).1 := by
  simp [leadNames,input,leadGuard,stageRow,List.flatMap_assoc,List.mem_flatMap]

private theorem guard_on {n i : Nat} (hi : i < n) (b : Bool) :
    (leadNames (input n)).contains (moveName n (layerLabel i b)).1 = true :=
  List.contains_iff_mem.mpr (lead_mem.mpr ⟨i,hi,b,rfl⟩)

private theorem rail_off {n i : Nat} (hi : i ≤ n) : (leadNames (input n)).contains i = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨j,_,b,equation⟩ := lead_mem.mp (List.contains_iff_mem.mp h)
  simp only [moveName,layerLabel] at equation
  omega

private theorem stage_parse {n i : Nat} (hi : i < n) (b : Bool) :
    parse (leadNames (input n)) (stageRow n i b) = some (relabelWire (moveName n) (layerWire i b)) := by
  have next : i+1 ≤ n := by omega
  simp only [stageRow,parse,exterior,CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.GuardReach.interior,List.filter_cons,List.filter_nil,
    guard_on hi b,rail_off hi.le,rail_off next,Bool.not_false,Bool.not_true,Bool.false_eq_true,
    ite_true,ite_false]
  rfl

private theorem first_parse (n : Nat) :
    parse (leadNames (input n)) [(0,true)] = some (none,(0,2)) := by
  simp only [parse,exterior,CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.GuardReach.interior,List.filter_cons,List.filter_nil,
    rail_off (Nat.zero_le n),Bool.not_false,Bool.false_eq_true,ite_true,ite_false]
  rfl

private theorem last_parse (n : Nat) :
    parse (leadNames (input n)) [(n,false)] = some (none,(n+2,1)) := by
  simp only [parse,exterior,CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.GuardReach.interior,List.filter_cons,List.filter_nil,
    rail_off (Nat.le_refl n),Bool.not_false,Bool.false_eq_true,ite_true,ite_false]
  rfl

theorem input_valid (n : Nat) : valid (leadNames (input n)) (input n) = true := by
  apply List.all_eq_true.mpr
  intro r hr
  rcases List.mem_cons.mp hr with rfl | rest
  · simp [first_parse]
  · rcases List.mem_cons.mp rest with rfl | internal
    · simp [last_parse]
    · obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp internal
      have bound := List.mem_range.mp hi
      rcases List.mem_cons.mp h with rfl | last
      · simp [stage_parse bound false]
      · obtain rfl := List.mem_singleton.mp last
        simp [stage_parse bound true]

theorem input_decoded (n : Nat) :
    decoded (leadNames (input n)) (input n) = (ladder n).map (relabelWire (moveName n)) := by
  let ns := leadNames (input n)
  have first : parse ns [(0,true)] = some (none,(0,2)) := first_parse n
  have last : parse ns [(n,false)] = some (none,(n+2,1)) := last_parse n
  have untagged (e : Nat × Nat) : relabelWire (moveName n) (none,e) = (none,e) := rfl
  change decoded ns (input n) = _
  simp only [decoded,input,ladder,List.flatMap_cons,first,last,Option.toList_some,
    List.singleton_append,List.map_cons,List.flatMap_assoc,List.map_flatMap,untagged]
  congr 2
  apply List.flatMap_congr
  intro i hi
  have h0 : parse ns (stageRow n i false) = some (relabelWire (moveName n) (layerWire i false)) :=
    stage_parse (List.mem_range.mp hi) false
  have h1 : parse ns (stageRow n i true) = some (relabelWire (moveName n) (layerWire i true)) :=
    stage_parse (List.mem_range.mp hi) true
  simp only [h0,h1,Option.toList_some,List.singleton_append,List.flatMap_nil,List.map_nil]

theorem input_attempt_total (n width : Nat) :
    (attempt width 2 ([],input n)).isSome = true := by
  have listed : leadNames (input n) ∈ candidates width (input n) := List.mem_cons_self
  have got : (factor 2 (decoded (leadNames (input n)) (input n))).isSome = true := by
    rw [input_decoded]
    exact factor_relabel _ (ladder_factor_total n)
  cases h : factor 2 (decoded (leadNames (input n)) (input n)) with
  | none => simp [h] at got
  | some gs =>
    apply attempt_discovers (q := ([],input n)) listed
    have scope : visible [] (leadNames (input n)) = leadNames (input n) := by
      change leadNames (input n) ++ [] = _
      exact List.append_nil _
    simpa only [scope,discover,input_valid,ite_true] using h

theorem input_solve_before_fallback (n width fallback : Nat) :
    ∃ b, attempt width 2 ([],input n) = some b ∧ solveCNF width 2 fallback (input n) = some b := by
  have total := input_attempt_total n width
  cases h : attempt width 2 ([],input n) with
  | none => simp [h] at total
  | some b => exact ⟨b,rfl,by simp only [solveCNF,h,Option.orElse_some]⟩

end CanonicalResidual.PhaseJoin.GuardPathProjection.Factors.RawLadder
