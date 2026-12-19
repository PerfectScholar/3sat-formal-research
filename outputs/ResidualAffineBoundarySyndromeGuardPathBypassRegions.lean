import ResidualAffineBoundarySyndromeGuardPathBypassPairsNative

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.BypassRegions

open Cslib.Logic.PL
open Cofactor (Assignment)
open Factors (Between)
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle build precedes precedes_exact)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.GuardReach
  (Wire Edge Graph Respects edgeRow edgeRow_exact reachable_reads)

set_option maxHeartbeats 780000
set_option maxRecDepth 3700

def relation (g : Graph) : CNF Nat := g.map edgeRow

theorem relation_exact (g : Graph) (a : Assignment) : (relation g).eval a = true ↔ Respects g a := by
  simp only [relation,CNF.eval_eq_true_iff,List.forall_mem_map,edgeRow_exact,Respects]

theorem relation_width (g : Graph) : ∀ c ∈ relation g, c.length ≤ 2 := by
  simp only [relation,List.forall_mem_map,edgeRow]
  simp

def table (g : Graph) : Oracle := build (relation g)

def reads (o : Oracle) (u v : Nat) : Bool := precedes o (u,true) (v,true)

theorem reads_exact (g : Graph) (u v : Nat) : reads (table g) u v = true ↔ Between g u v := by
  unfold reads table
  rw [precedes_exact (relation_width g)]
  change (∀ a : Assignment, (relation g).eval a = true →
    Literal.eval a (u,true) = true → Literal.eval a (v,true) = true) ↔ Between g u v
  have positive (a : Assignment) (i : Nat) : Literal.eval a (i,true) = a i := by
    cases h : a i <;> simp [Literal.eval,h]
  simp only [positive,relation_exact]
  refine ⟨fun implied => (Factors.between_no_cut ..).mpr ?_,fun path a rules start => reachable_reads rules path start⟩
  rintro ⟨a,yes,no,rules⟩
  exact Bool.noConfusion ((implied a rules yes).symm.trans no)

def inner (v : Nat) : Bool := v != 0 && v != 1

theorem inner_exact (v : Nat) : inner v = true ↔ v ≠ 0 ∧ v ≠ 1 := by
  simp only [inner,Bool.and_eq_true,bne_iff_ne]

def internal (w : Wire) : Bool := inner w.2.1 && inner w.2.2

def insideWires (ws : List Wire) : List Wire := ws.filter internal

def reversePair (w : Wire) : List Edge := [w.2,w.2.swap]

def weak (ws : List Wire) : Graph := (insideWires ws).flatMap reversePair

def marked (ws : List Wire) : List Nat :=
  ((insideWires ws).filter fun w => w.1.isSome).map fun w => w.2.1

def canRemove (o : Oracle) (seeds : List Nat) (v : Nat) : Bool :=
  inner v && !(seeds.any fun s => reads o v s)

def ports (ws : List Wire) : List Nat :=
  let o := table (weak ws)
  let seeds := marked ws
  (Factors.vertices ws).filter (canRemove o seeds)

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

theorem port_interior {ws : List Wire} {v : Nat} (h : v ∈ ports ws) : inner v = true :=
  (ports_spec.mp h).2.1

theorem weak_has_both {ws : List Wire} {w : Wire} (used : w ∈ ws) (joined : internal w = true) :
    w.2 ∈ weak ws ∧ w.2.swap ∈ weak ws := by
  have taken : w ∈ insideWires ws := List.mem_filter.mpr ⟨used,joined⟩
  exact ⟨List.mem_flatMap.mpr ⟨w,taken,List.mem_cons_self⟩,
    List.mem_flatMap.mpr ⟨w,taken,List.mem_cons_of_mem _ List.mem_cons_self⟩⟩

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

theorem port_edge_unguarded {ws : List Wire} {w : Wire}
    (seen : w ∈ ws) (inRegion : w.2.1 ∈ ports ws) (joined : internal w = true) : w.1 = none := by
  cases h : w.1 with
  | none => rfl
  | some l =>
    have blocked : w.2.1 ∈ marked ws := List.mem_map_of_mem
      (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨seen,joined⟩,by simp only [h,Option.isSome_some]⟩)
    exact ((ports_spec.mp inRegion).2.2 _ blocked .refl).elim

def core (ws : List Wire) (ps : List Nat) : Graph :=
  (ws.filter fun w => ps.contains w.2.1 && ps.contains w.2.2).map Prod.snd

theorem core_spec {ws : List Wire} {ps : List Nat} {e : Edge} :
    e ∈ core ws ps ↔ ∃ w ∈ ws, w.2.1 ∈ ps ∧ w.2.2 ∈ ps ∧ w.2 = e := by
  simp only [core,List.mem_map,List.mem_filter,Bool.and_eq_true,List.contains_iff_mem]
  tauto

def entering (ws : List Wire) (ps : List Nat) : List Wire :=
  ws.filter fun w => w.2.1 == 0 && ps.contains w.2.2

def leaving (ws : List Wire) (ps : List Nat) : List Wire :=
  ws.filter fun w => ps.contains w.2.1 && w.2.2 == 1

theorem entering_spec {ws : List Wire} {ps : List Nat} {w : Wire} :
    w ∈ entering ws ps ↔ w ∈ ws ∧ w.2.1 = 0 ∧ w.2.2 ∈ ps := by
  simp only [entering,List.mem_filter,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem]

theorem leaving_spec {ws : List Wire} {ps : List Nat} {w : Wire} :
    w ∈ leaving ws ps ↔ w ∈ ws ∧ w.2.1 ∈ ps ∧ w.2.2 = 1 := by
  simp only [leaving,List.mem_filter,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem]

end CanonicalResidual.PhaseJoin.GuardPathProjection.BypassRegions
