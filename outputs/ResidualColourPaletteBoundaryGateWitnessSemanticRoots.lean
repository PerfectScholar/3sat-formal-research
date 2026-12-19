import ResidualColourPaletteBoundaryGateWitnessFunctionalRootsSolver
import ResidualUnitBankAdaptiveSharedGateMajorityPocketBoundaryCoverNative

/-! Use the compiled binary selector formula to compare entire row demands.
Its all-false model makes the shared literal implication test exact. -/
namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle build)
open CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.Shortening (Binary)
open Support (Scope)

namespace CoverFacts
export CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor.BoundaryCover
  (covers covers_iff covers_poly)
end CoverFacts

set_option maxRecDepth 6400
set_option maxHeartbeats 1950000

abbrev Prepared := CNF Nat × Oracle × CNF Nat

def demand (u : Row) : Clause Nat := u.1.map WitnessBinary.offer

def entails (o : Oracle) (u v : Row) : Bool := CoverFacts.covers (o,demand u,demand v)

def binary (s : Scope) : CNF Nat :=
  let seed : Seed := (s.1,s.2.zipIdx)
  compiled (seed,arcs seed)

def required (s : Scope) : List Row :=
  minimal (entails (build (binary s))) s.2.zipIdx

def prepareWith (q : Seed × List Arc) : Prepared :=
  let b := compiled q
  let o := build b
  (b,o,(minimal (entails o) q.1.2).map demand)

def prepare (s : Scope) : Prepared :=
  let seed : Seed := (s.1,s.2.zipIdx)
  prepareWith (seed,arcs seed)

def fold (s : Scope) : CNF Nat :=
  let p := prepare s
  p.1 ++ p.2.2

theorem compiled_zero (q : Seed × List Arc) : (compiled q).eval (fun _ => false) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro d hd
  rcases List.mem_append.mp hd with collisions | forced
  · obtain ⟨p,_,used⟩ := List.mem_flatMap.mp collisions
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp used
    exact (Clause.eval_eq_true_iff ..).mpr ⟨(WitnessBinary.name p,false),List.mem_cons_self,rfl⟩
  · obtain ⟨e,_,used⟩ := List.mem_flatMap.mp forced
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp used
    exact (Clause.eval_eq_true_iff ..).mpr ⟨(WitnessBinary.name p,false),List.mem_cons_self,rfl⟩

theorem demand_zero (u : Row) : (demand u).eval (fun _ => false) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨l,used,good⟩ := (Clause.eval_eq_true_iff ..).mp h
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp used
  exact Bool.false_ne_true good

theorem entails_exact {b : CNF Nat} (thin : Binary b) (zero : b.eval (fun _ => false) = true) (u v : Row) :
    entails (build b) u v = true ↔ BinarySubclause.Entails (b ++ [demand u]) (demand v) := by
  have fails := (BinaryClauseMinimum.falsifiable_iff b (demand v)).mpr ⟨fun _ => false,zero,demand_zero v⟩
  exact CoverFacts.covers_iff thin _ _ fails

theorem entails_refl {b : CNF Nat} (thin : Binary b) (zero : b.eval (fun _ => false) = true) (u : Row) :
    entails (build b) u u = true := by
  apply (entails_exact thin zero _ _).mpr
  intro a model
  simpa [CNF.eval_append,CNF.eval_cons] using (Bool.and_eq_true_iff.mp ((CNF.eval_append ..).symm.trans model)).2

theorem entails_trans {b : CNF Nat} (thin : Binary b) (zero : b.eval (fun _ => false) = true)
    {u v w : Row} (uv : entails (build b) u v = true) (vw : entails (build b) v w = true) :
    entails (build b) u w = true := by
  apply (entails_exact thin zero _ _).mpr
  intro a model
  have base := (Bool.and_eq_true_iff.mp ((CNF.eval_append ..).symm.trans model)).1
  have mid := (entails_exact thin zero _ _).mp uv a model
  exact (entails_exact thin zero _ _).mp vw a (by simp [CNF.eval_append,CNF.eval_cons,base,mid])

theorem required_cover (s : Scope) : CoversBy (entails (build (binary s))) s.2.zipIdx (required s) :=
  minimal_covers _ (entails_refl (compiled_binary _) (compiled_zero _))
    (fun uv vw => entails_trans (compiled_binary _) (compiled_zero _) uv vw)

theorem required_minimum {s : Scope} {ds : List Row} (subset : ds ⊆ s.2.zipIdx)
    (cover : CoversBy (entails (build (binary s))) s.2.zipIdx ds) :
    (required s).length ≤ ds.length :=
  minimal_minimum (r := entails (build (binary s))) (rs := s.2)
    (fun uv vw => entails_trans (compiled_binary _) (compiled_zero _) uv vw) subset cover

theorem topology_implies {s : Scope} {u v : Row} (hu : u ∈ s.2.zipIdx) (hv : v ∈ s.2.zipIdx)
    (path : reaches (reachTable s) u v = true) : entails (build (binary s)) u v = true :=
  (entails_exact (compiled_binary _) (compiled_zero _) _ _).mpr (compiled_implication_of_topology hu hv path)

theorem required_le_topology (s : Scope) : (required s).length ≤ (Roots.required s).length := by
  apply required_minimum (Roots.required_subset s)
  intro v hv
  obtain ⟨u,hu,edge⟩ := Roots.required_cover s v hv
  exact ⟨u,hu,topology_implies (Roots.required_subset s hu) hv edge⟩

theorem fold_exact (s : Scope) : (fold s).Satisfiable ↔ WitnessSplit.Covered s.1 s.2 := by
  apply compiled_demands_exact (minimal_subset (entails (build (binary s))) s.2.zipIdx)
  intro v hv
  obtain ⟨u,hu,edge⟩ := required_cover s v hv
  exact ⟨u,hu,(entails_exact (compiled_binary _) (compiled_zero _) _ _).mp edge⟩

theorem fold_width {s : Scope} (width : ∀ r ∈ s.2,r.length ≤ 3) : ∀ d ∈ fold s,d.length ≤ 3 := by
  intro d hd
  change d ∈ binary s ++ (required s).map demand at hd
  rcases List.mem_append.mp hd with base | kept
  · exact (compiled_binary _ d base).trans (by decide)
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp kept
    simp only [demand,List.length_map]
    exact width _ (List.mem_of_getElem?
      (List.mem_zipIdx_iff_getElem?.mp (minimal_subset (entails (build (binary s))) s.2.zipIdx hu)))

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic
