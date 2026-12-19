import ResidualNAEClosureBarrier
import ResidualHornPairDepthOneSaturation

namespace CanonicalResidual.NAE

open Cslib.Logic.PL
open LocalRefutation (Survives)

private theorem survives_pins {d : Nat} {f : CNF Nat} {s : Finset Nat} {a : Nat → Bool}
    (safe : Survives d f s a) (pins : List (Literal Nat))
    (placed : ∀ l ∈ pins, l.1 ∈ s ∧ a l.1 = l.2) :
    Survives d (f.restrictList pins) s a := by
  induction pins generalizing f with
  | nil => exact safe
  | cons l tail ih =>
    obtain ⟨inside,value⟩ := placed l List.mem_cons_self
    have step := safe.restrict inside
    rw [value] at step
    exact ih step (fun p hp => placed p (List.mem_cons_of_mem _ hp))

theorem probe_declines_with_pins {edges : Hypergraph} {limit d : Nat} (size : ThreeUniform edges)
    (expand : LargeUnions edges limit) {seed : Finset Nat} {a : Nat → Bool}
    (small : seed.card ≤ 3) (budget : seed.card + d ≤ limit)
    (compatible : Coloring (Internal edges seed) a) (pins : List (Literal Nat))
    (placed : ∀ l ∈ pins, l.1 ∈ seed ∧ a l.1 = l.2) :
    Probe.scan d ((encode edges).restrictList pins) = false := by
  obtain ⟨domain,b,extend,safe⟩ := survives_from_seed size expand small budget compatible
  have residual := survives_pins safe pins (fun l hl => by
    obtain ⟨inside,value⟩ := placed l hl
    exact ⟨extend.1 inside,(extend.2 _ inside).trans value⟩)
  apply Bool.eq_false_iff.mpr
  intro found
  exact LocalRefutation.trace_excludes_survival (Probe.scan_trace _ _ found) _ _ residual

private theorem seed_coloring_small {edges : Hypergraph} (size : ThreeUniform edges)
    {seed : Finset Nat} (small : seed.card ≤ 2) (a : Nat → Bool) :
    Coloring (Internal edges seed) a := by
  intro e he
  obtain ⟨used,subset⟩ := Finset.mem_filter.mp he
  have bound := Finset.card_le_card subset
  have exactSize := size e used
  omega

theorem probe_declines {edges : Hypergraph} {d : Nat} (size : ThreeUniform edges)
    (expand : LargeUnions edges (d+2)) : Probe.scan d (encode edges) = false := by
  have miss := probe_declines_with_pins (d := d) size expand (seed := ∅) (a := fun _ => false)
    (by simp) (by simp) (seed_coloring_small size (by simp) _) [] (by simp)
  simpa using miss

theorem probe_declines_two {edges : Hypergraph} {d : Nat} (size : ThreeUniform edges)
    (expand : LargeUnions edges (d+2)) {u v : Nat} (different : u ≠ v) (s t : Bool) :
    Probe.scan d (((encode edges).restrict u s).restrict v t) = false := by
  let a : Nat → Bool := Function.update (Function.update (fun _ => false) u s) v t
  have uValue : a u = s := by simp [a,Function.update_of_ne different]
  have vValue : a v = t := by simp [a]
  have small := DistinctSupports.card_pair u v
  apply probe_declines_with_pins (d := d) size expand (seed := {u,v}) (a := a)
    (small.trans (by decide)) (by omega) (seed_coloring_small size small a) [(u,s),(v,t)]
  intro l seen
  simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
  rcases seen with rfl | rfl
  · exact ⟨by simp,uValue⟩
  · exact ⟨by simp,vValue⟩

theorem depth_evidence_empty {edges : Hypergraph} {d : Nat} (size : ThreeUniform edges)
    (expand : LargeUnions edges (d+2)) : HornPair.evidenceAt d (encode edges) = [] := by
  apply List.filter_eq_nil_iff.mpr
  rintro ⟨u,v,k⟩ offered
  have lt := ((HornPair.pair_iff ..).mp offered).2.2
  have left := probe_declines_two size expand (Nat.ne_of_lt lt) false
    (!(SignedPropagationSubstitution.signedValue false k))
  simp [HornPair.detectsAt,HornPair.badPhase,left]

theorem depth_saturation_fixed {edges : Hypergraph} {d : Nat} (size : ThreeUniform edges)
    (expand : LargeUnions edges (d+2)) :
    HornPair.runWith (HornPair.evidenceAt d) (encode edges) = encode edges :=
  HornPair.runWith_fixed_of_empty (depth_evidence_empty size expand)

theorem encode_unique {edges : Hypergraph} (size : ThreeUniform edges) : HornPair.UniqueLits (encode edges) :=
  fun r hr => List.Nodup.of_map Prod.fst (uniform_encode edges size r hr).2.1

theorem encode_clean {edges : Hypergraph} (size : ThreeUniform edges) :
    HornPair.clean (encode edges) = encode edges := by
  unfold HornPair.clean
  exact (List.map_congr_left (fun r hr => List.dedup_eq_self.mpr (encode_unique size r hr))).trans
    (List.map_id _)

theorem depth_one_scheduled_fixed {edges : Hypergraph} (size : ThreeUniform edges)
    (expand : LargeUnions edges 3) : HornPair.runOne (encode edges) = encode edges := by
  rw [HornPair.runOne,encode_clean size]
  apply HornPair.runWith_fixed_of_empty
  apply (HornPair.depthOneEdges_empty _).mpr
  rw [HornPair.evidenceOne_eq (encode_unique size)]
  exact depth_evidence_empty (d := 1) size expand

theorem wider_cap_declines {edges : Hypergraph} (cap : Nat) (size : ThreeUniform edges)
    (expand : LargeUnions edges (cap+2)) :
    ∀ d ≤ cap, Probe.scan d (encode edges) = false ∧
      HornPair.evidenceAt d (encode edges) = [] ∧
      HornPair.runWith (HornPair.evidenceAt d) (encode edges) = encode edges := by
  intro d allowed
  have localExpand : LargeUnions edges (d+2) :=
    fun t sub live count => expand t sub live (by omega)
  exact ⟨probe_declines size localExpand,depth_evidence_empty size localExpand,
    depth_saturation_fixed size localExpand⟩

theorem unsat_fixed_of_expansion {edges : Hypergraph} (cap : Nat) (size : ThreeUniform edges)
    (expand : LargeUnions edges (cap+2)) (no : ¬ ∃ a, Coloring edges a) :
    (∀ r ∈ encode edges, r.length = 3) ∧ ¬ (encode edges).Satisfiable ∧
    ∀ d ≤ cap, Probe.scan d (encode edges) = false ∧
      HornPair.evidenceAt d (encode edges) = [] ∧
      HornPair.runWith (HornPair.evidenceAt d) (encode edges) = encode edges := by
  refine ⟨fun r hr => (uniform_encode edges size r hr).1,?_,wider_cap_declines cap size expand⟩
  rintro ⟨a,model⟩
  exact no ⟨a,eval_encode.mp model⟩

end CanonicalResidual.NAE

#print axioms CanonicalResidual.NAE.probe_declines_with_pins
#print axioms CanonicalResidual.NAE.depth_evidence_empty
#print axioms CanonicalResidual.NAE.depth_one_scheduled_fixed
#print axioms CanonicalResidual.NAE.unsat_fixed_of_expansion
