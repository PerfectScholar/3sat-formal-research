import ResidualProbeSharedSeedPairEdgeNative

/-! Recognize the one-edge class without matching and preserve it under subgraphs. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Star

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open _root_.CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Components
  (split block block_vertex block_iff block_connected edge_labels split_edges)
open ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Batch
  (aliases representative representative_exact)
open ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.Merge (Walk)

def readyPart (es : Edges) : Prop :=
  Edge.eligiblePart es ∨ ∃ e ∈ es,Edge.eligible (Edge.erasePair es e)

def ready (es : Edges) : Prop := ∀ p ∈ split es,readyPart p

def testPart (es : Edges) : Bool := Edge.checkPart es || (Edge.choice es).isSome

def test (es : Edges) : Bool := (split es).all testPart

theorem test_part_exact (es : Edges) : testPart es = true ↔ readyPart es := by
  rw [testPart,Bool.or_eq_true,Edge.check_part_exact,readyPart]
  apply or_congr_right
  cases h : Edge.choice es with
  | some e => exact ⟨fun _ => ⟨e,Edge.choice_some h⟩,fun _ => rfl⟩
  | none =>
    have no := Edge.choice_none.mp h
    exact ⟨fun impossible => by contradiction,fun ⟨e,present,good⟩ => (no e present good).elim⟩

theorem test_exact (es : Edges) : test es = true ↔ ready es := by
  simp only [test,List.all_eq_true,test_part_exact,ready]

theorem ready_part_of_local {es : Edges} : (∃ n,Edge.localMinimum es = some n) ↔ readyPart es := by
  classical
  have none : Edge.localMinimum es = none ↔ ¬ readyPart es := by
    simp only [Edge.local_none,Pivot.local_minimum_none,readyPart,Edge.eligiblePart,not_or,not_exists,not_and]
  cases h : Edge.localMinimum es with
  | none => simp [none.mp h]
  | some n =>
    have yes : readyPart es := by
      by_contra no
      have impossible := none.mpr no
      simp [h] at impossible
    simp [yes]

theorem ready_of_minimum {es : Edges} : (∃ n,Edge.minimum es = some n) ↔ ready es := by
  classical
  have none : Edge.minimum es = none ↔ ¬ ready es := by
    rw [Edge.minimum_none]
    simp only [ready,not_forall]
    constructor
    · rintro ⟨p,seen,no⟩
      exact ⟨p,seen,fun h => by
        obtain ⟨n,yes⟩ := ready_part_of_local.mpr h
        have impossible := (Edge.local_none p).mpr no
        simp [yes] at impossible⟩
    · rintro ⟨p,seen,no⟩
      refine ⟨p,seen,(Edge.local_none p).mp ?_⟩
      cases status : Edge.localMinimum p with
      | none => rfl
      | some n => exact (no (ready_part_of_local.mp ⟨n,status⟩)).elim
  cases h : Edge.minimum es with
  | none => simp [none.mp h]
  | some n =>
    have yes : ready es := by
      by_contra no
      have impossible := none.mpr no
      simp [h] at impossible
    simp [yes]

private theorem walk_in_block {es : Edges} {k x y : Nat} (path : Walk es x y)
    (start : representative es x = k) : Walk (block es (aliases es) k) x y := by
  induction path with
  | refl => exact .refl
  | @tail u v prior arc ih =>
    have label := ((representative_exact es x u).mpr prior).symm.trans start
    apply ih.tail
    rcases arc with forward | reverse
    · exact Or.inl (block_iff.mpr ⟨forward,label⟩)
    · exact Or.inr (block_iff.mpr ⟨reverse,(edge_labels reverse).trans label⟩)

theorem part_internal {es p : Edges} (part : p ∈ split es) :
    ∀ x ∈ vertices p,∀ y ∈ vertices p,Walk p x y := by
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp part
  exact fun _ hx _ hy => walk_in_block (block_connected hx hy) (block_vertex hx)

theorem connected_subgraph_eligible {p es : Edges} (sub : p ⊆ es) (ok : Edge.eligible es)
    (connected : ∀ x ∈ vertices p,∀ y ∈ vertices p,Walk p x y) : Edge.eligiblePart p := by
  cases p with
  | nil => exact Or.inl ⟨fun _ => false,by simp⟩
  | cons e tail =>
    obtain ⟨piece,here,used⟩ := List.mem_flatten.mp
      ((split_edges es e).mpr (sub List.mem_cons_self))
    have supported := ok piece here
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp here
    refine Edge.eligible_part_mono (fun f hf => block_iff.mpr ⟨sub hf,?_⟩) supported
    have link := connected f.1 (vertices_iff.mpr ⟨f,hf,.inl rfl⟩)
      e.1 (vertices_iff.mpr ⟨e,List.mem_cons_self,.inl rfl⟩)
    exact ((representative_exact es _ _).mpr (Edge.walk_mono sub link)).trans (block_iff.mp used).2

theorem ready_part_mono {a b : Edges} (sub : a ⊆ b)
    (connected : ∀ x ∈ vertices a,∀ y ∈ vertices a,Walk a x y)
    (ok : readyPart b) : readyPart a := by
  rcases ok with eligible | ⟨e,_,relaxed⟩
  · exact Or.inl (Edge.eligible_part_mono sub eligible)
  · by_cases same : e ∈ a
    · exact Or.inr ⟨e,same,Edge.eligible_mono (fun f hf =>
        let h := Edge.erase_pair_iff.mp hf
        Edge.erase_pair_iff.mpr ⟨sub h.1,h.2⟩) relaxed⟩
    · by_cases reverse : (e.2,e.1) ∈ a
      · refine Or.inr ⟨(e.2,e.1),reverse,Edge.eligible_mono (fun f hf => ?_) relaxed⟩
        obtain ⟨inside,h₁,h₂⟩ := Edge.erase_pair_iff.mp hf
        exact Edge.erase_pair_iff.mpr ⟨sub inside,by simpa using h₂,h₁⟩
      · have subsetOpen : a ⊆ Edge.erasePair b e := fun f hf =>
          Edge.erase_pair_iff.mpr ⟨sub hf,fun eq => same (eq ▸ hf),fun eq => reverse (eq ▸ hf)⟩
        exact Or.inl (connected_subgraph_eligible subsetOpen relaxed connected)

theorem ready_mono {a b : Edges} (sub : a ⊆ b) (ok : ready b) : ready a := by
  intro p seen
  cases p with
  | nil => exact Or.inl (Or.inl ⟨fun _ => false,by simp⟩)
  | cons e tail =>
    obtain ⟨part,there,contains⟩ := Edge.part_contained sub seen (e := e) List.mem_cons_self
    exact ready_part_mono contains (part_internal seen) (ok part there)

private abbrev N := encNat
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev B := encBool

theorem test_part_poly : ComputableInPolyTime testPart Es B :=
  bool_or' Edge.check_part_poly (optionIsSome Edge.choice_poly)

theorem test_poly : ComputableInPolyTime test Es B :=
  allWithInput (test := fun (_ : Edges) es => testPart es) Components.split_poly
    (test_part_poly.comp (snd Es Es))

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Star
