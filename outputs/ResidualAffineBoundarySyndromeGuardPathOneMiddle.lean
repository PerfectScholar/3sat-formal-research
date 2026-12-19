import ResidualAffineBoundarySyndromeGuardPathBypassRegionsNative

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.OneMiddle

open Cslib.Logic.PL
open Factors (Between)
open BypassRegions (inner internal insideWires weak table reads reads_exact canRemove inner_exact weak_has_both)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.GuardReach (Wire Edge Graph)

set_option maxHeartbeats 870000
set_option maxRecDepth 4100

def bareInside (ws : List Wire) : Graph :=
  ((insideWires ws).filter fun w => w.1.isNone).map Prod.snd

def guardedInside (ws : List Wire) : List Wire :=
  (insideWires ws).filter fun w => w.1.isSome

def chainable (o : CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable.Oracle)
    (tags : List Wire) (w : Wire) : Bool :=
  tags.any fun z => reads o w.2.2 z.2.1

def marked (ws : List Wire) : List Nat :=
  let ts := guardedInside ws
  let o := table (bareInside ws)
  (ts.filter (chainable o ts)).map fun w => w.2.1

def ports (ws : List Wire) : List Nat :=
  let o := table (weak ws)
  let seeds := marked ws
  (Factors.vertices ws).filter (canRemove o seeds)

theorem bareInside_spec {ws : List Wire} {e : Edge} :
    e ∈ bareInside ws ↔ ∃ w ∈ ws, internal w = true ∧ w.1 = none ∧ w.2 = e := by
  simp only [bareInside,insideWires,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨w,⟨⟨mem,inside⟩,bare⟩,rfl⟩
    exact ⟨w,mem,inside,by cases h : w.1 <;> simp_all,rfl⟩
  · rintro ⟨w,mem,inside,bare,rfl⟩
    exact ⟨w,⟨⟨mem,inside⟩,by simp [bare]⟩,rfl⟩

theorem guardedInside_spec {ws : List Wire} {w : Wire} :
    w ∈ guardedInside ws ↔ w ∈ ws ∧ internal w = true ∧ w.1.isSome = true := by
  simp only [guardedInside,insideWires,List.mem_filter,and_assoc]

theorem marked_spec {ws : List Wire} {v : Nat} :
    v ∈ marked ws ↔ ∃ w ∈ guardedInside ws, w.2.1 = v ∧
      ∃ z ∈ guardedInside ws, Between (bareInside ws) w.2.2 z.2.1 := by
  simp only [marked,List.mem_map,List.mem_filter,chainable,List.any_eq_true,reads_exact]
  constructor
  · rintro ⟨w,⟨hw,thenSome⟩,rfl⟩
    exact ⟨w,hw,rfl,thenSome⟩
  · rintro ⟨w,hw,rfl,thenSome⟩
    exact ⟨w,⟨hw,thenSome⟩,rfl⟩

theorem ports_spec {ws : List Wire} {v : Nat} :
    v ∈ ports ws ↔ v ∈ Factors.vertices ws ∧ inner v = true ∧
      ∀ s ∈ marked ws, ¬ Between (weak ws) v s := by
  simp only [ports,List.mem_filter,canRemove,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff]
  constructor
  · rintro ⟨listed,h,none⟩
    exact ⟨listed,h,fun s hs path => none (List.any_eq_true.mpr ⟨s,hs,(reads_exact ..).mpr path⟩)⟩
  · rintro ⟨listed,h,blocked⟩
    refine ⟨listed,h,fun hit => ?_⟩
    obtain ⟨s,hs,reached⟩ := List.any_eq_true.mp hit
    exact blocked s hs ((reads_exact ..).mp reached)

theorem port_inner {ws : List Wire} {v : Nat} (h : v ∈ ports ws) : inner v = true :=
  (ports_spec.mp h).2.1

theorem linked_ports {ws : List Wire} {w : Wire} (used : w ∈ ws) (joined : internal w = true) :
    w.2.1 ∈ ports ws ↔ w.2.2 ∈ ports ws := by
  obtain ⟨front,rear⟩ := Factors.vertices_wire used
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp joined
  obtain ⟨go,back⟩ := weak_has_both used joined
  constructor
  · intro h
    exact ports_spec.mpr ⟨rear,right,fun s hs path => (ports_spec.mp h).2.2 s hs
      ((Relation.ReflTransGen.single go).trans path)⟩
  · intro h
    exact ports_spec.mpr ⟨front,left,fun s hs path => (ports_spec.mp h).2.2 s hs
      ((Relation.ReflTransGen.single back).trans path)⟩

def inPorts (ps : List Nat) (w : Wire) : Bool := ps.contains w.2.1 && ps.contains w.2.2

def bareCore (ws : List Wire) (ps : List Nat) : Graph :=
  ((ws.filter (inPorts ps)).filter fun w => w.1.isNone).map Prod.snd

def taggedCore (ws : List Wire) (ps : List Nat) : List Wire :=
  (ws.filter (inPorts ps)).filter fun w => w.1.isSome

theorem bareCore_spec {ws : List Wire} {ps : List Nat} {e : Edge} :
    e ∈ bareCore ws ps ↔ ∃ w ∈ ws, w.2.1 ∈ ps ∧ w.2.2 ∈ ps ∧ w.1 = none ∧ w.2 = e := by
  simp only [bareCore,inPorts,List.mem_map,List.mem_filter,Bool.and_eq_true,List.contains_iff_mem]
  constructor
  · rintro ⟨w,⟨⟨mem,left,right⟩,off⟩,rfl⟩
    exact ⟨w,mem,left,right,by cases h : w.1 <;> simp_all,rfl⟩
  · rintro ⟨w,mem,left,right,off,rfl⟩
    exact ⟨w,⟨⟨mem,left,right⟩,by simp [off]⟩,rfl⟩

theorem taggedCore_spec {ws : List Wire} {ps : List Nat} {w : Wire} :
    w ∈ taggedCore ws ps ↔ w ∈ ws ∧ w.2.1 ∈ ps ∧ w.2.2 ∈ ps ∧ w.1.isSome = true := by
  simp only [taggedCore,inPorts,List.mem_filter,Bool.and_eq_true,List.contains_iff_mem,and_assoc]

private theorem bare_sub (ws : List Wire) : bareCore ws (ports ws) ⊆ bareInside ws := by
  intro e he
  obtain ⟨w,hw,first,second,off,rfl⟩ := bareCore_spec.mp he
  exact bareInside_spec.mpr ⟨w,hw,Bool.and_eq_true_iff.mpr ⟨port_inner first,port_inner second⟩,off,rfl⟩

private theorem tagged_sub {ws : List Wire} {w : Wire} :
    w ∈ taggedCore ws (ports ws) → w ∈ guardedInside ws := by
  rintro h
  obtain ⟨hw,first,second,tag⟩ := taggedCore_spec.mp h
  exact guardedInside_spec.mpr ⟨hw,Bool.and_eq_true_iff.mpr ⟨port_inner first,port_inner second⟩,tag⟩

theorem no_second_middle {ws : List Wire} {w z : Wire}
    (wIn : w ∈ taggedCore ws (ports ws)) (zIn : z ∈ taggedCore ws (ports ws)) :
    ¬ Between (bareCore ws (ports ws)) w.2.2 z.2.1 := by
  intro path
  have reach := Relation.ReflTransGen.mono (fun _ _ e => bare_sub ws e) _ _ path
  have markedSource : w.2.1 ∈ marked ws := marked_spec.mpr ⟨w,tagged_sub wIn,rfl,z,tagged_sub zIn,reach⟩
  exact (ports_spec.mp (taggedCore_spec.mp wIn).2.1).2.2 _ markedSource .refl

end CanonicalResidual.PhaseJoin.GuardPathProjection.OneMiddle
