import ResidualProbeSharedSeedPairComponentsNative

/-! Recognize the component class without using matching and prove closure under edge deletion. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Edge

open Cslib.Logic.PL Cslib.Complexity
open _root_.CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Components
  (split minimum split_edges block_iff block_connected)
open ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Batch
  (aliases representative representative_exact)
open ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.Merge (Walk Arc)

def eligiblePart (es : Edges) : Prop :=
  Bipartite es ∨ ∃ u ∈ vertices es,Bipartite (Pivot.drop es [u])

def eligible (es : Edges) : Prop := ∀ p ∈ split es,eligiblePart p

def checkPart (es : Edges) : Bool :=
  TwoSAT.solve (coloring es) || (Pivot.pivot es).isSome

def check (es : Edges) : Bool := (split es).all checkPart

theorem check_part_exact (es : Edges) : checkPart es = true ↔ eligiblePart es := by
  classical
  rw [checkPart,Bool.or_eq_true,recognizes_bipartite,eligiblePart]
  apply or_congr_right
  cases h : Pivot.pivot es with
  | some u =>
    obtain ⟨inside,bip⟩ := Pivot.pivot_some h
    exact ⟨fun _ => ⟨u,inside,bip⟩,fun _ => rfl⟩
  | none =>
    have impossible := Pivot.pivot_none.mp h
    exact ⟨fun h' => by contradiction,fun ⟨u,inside,bip⟩ => (impossible u inside bip).elim⟩

theorem check_exact (es : Edges) : check es = true ↔ eligible es := by
  simp only [check,List.all_eq_true,check_part_exact,eligible]

theorem minimum_available (es : Edges) : (∃ n,minimum es = some n) ↔ eligible es := by
  classical
  have equiv : (¬ eligible es) ↔ minimum es = none := by
    simp only [eligible,eligiblePart,not_forall,not_or,not_exists,not_and,Components.minimum_none]
    exact ⟨fun ⟨p,seen,bad⟩ => ⟨p,seen,bad⟩,fun ⟨p,seen,bad⟩ => ⟨p,seen,bad⟩⟩
  cases h : minimum es with
  | none =>
    have impossible := equiv.mpr h
    simp [impossible]
  | some n =>
    have possible : eligible es := by
      by_contra absent
      have failure := equiv.mp absent
      simp [h] at failure
    simp [possible]

theorem eligible_part_mono {a b : Edges} (sub : a ⊆ b) (ready : eligiblePart b) : eligiblePart a := by
  rcases ready with bip | ⟨u,_,pivot⟩
  · exact Or.inl (Pivot.bipartite_mono sub bip)
  · by_cases present : u ∈ vertices a
    · refine Or.inr ⟨u,present,Pivot.bipartite_mono (fun e used => ?_) pivot⟩
      obtain ⟨h,l,r⟩ := Pivot.drop_iff.mp used
      exact Pivot.drop_iff.mpr ⟨sub h,l,r⟩
    · refine Or.inl (Pivot.bipartite_mono (fun e he => Pivot.drop_iff.mpr ⟨sub he,?_,?_⟩) pivot)
      · intro eq
        exact present (vertices_iff.mpr ⟨e,he,Or.inl (List.mem_singleton.mp eq).symm⟩)
      · intro eq
        exact present (vertices_iff.mpr ⟨e,he,Or.inr (List.mem_singleton.mp eq).symm⟩)

theorem walk_mono {a b : Edges} (sub : a ⊆ b) {x y : Nat} (reach : Walk a x y) : Walk b x y := by
  induction reach with
  | refl => exact .refl
  | tail _ edge ih => exact ih.tail (edge.elim (fun h => Or.inl (sub h)) (fun h => Or.inr (sub h)))

theorem part_contained {a b p : Edges} (sub : a ⊆ b) (part : p ∈ split a) {e : Nat × Nat} (he : e ∈ p) :
    ∃ smaller ∈ split b,p ⊆ smaller := by
  have inB : e ∈ b := sub ((split_edges a e).mp (List.mem_flatten.mpr ⟨p,part,he⟩))
  obtain ⟨other,inSplit,hit⟩ := List.mem_flatten.mp ((split_edges b e).mpr inB)
  obtain ⟨key,_,rfl⟩ := List.mem_map.mp part
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp inSplit
  refine ⟨_,inSplit,fun f hf => ?_⟩
  have connected : Walk a f.1 e.1 :=
    block_connected (key := key) (vertices_iff.mpr ⟨f,hf,.inl rfl⟩) (vertices_iff.mpr ⟨e,he,.inl rfl⟩)
  exact block_iff.mpr ⟨sub (block_iff.mp hf).1,
    ((representative_exact b _ _).mpr (walk_mono sub connected)).trans (block_iff.mp hit).2⟩

theorem eligible_mono {a b : Edges} (sub : a ⊆ b) (supported : eligible b) : eligible a := by
  intro p part
  cases p with
  | nil => exact Or.inl ⟨fun _ => false,by simp⟩
  | cons e rest =>
    obtain ⟨other,there,contained⟩ := part_contained sub part (e := e) List.mem_cons_self
    exact eligible_part_mono contained (supported other there)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Edge
