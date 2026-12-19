import ResidualScopeQuadraticSparseHull

/-! Three anchored edges can already force an incompatible fourth edge. -/
namespace CanonicalResidual.NAE.QuadraticMoments

open Cslib.Logic.PL Cslib.Complexity

def threeAnchors : Hypergraph := {{0,1,2},{3,4,5},{6,7,8}}

def closingEdge : Finset Nat := {0,3,6}

def threeAnchorFamily : Hypergraph := insert closingEdge threeAnchors

def threeAnchorColor (v : Nat) : Bool := v == 1 || v == 4 || v == 7

theorem three_anchor_expands : LargeUnions threeAnchorFamily 4 := by
  have check : ∀ b ∈ threeAnchorFamily.powerset, b.Nonempty → b.card ≤ 4 →
      2*b.card+1 ≤ (b.biUnion id).card := by decide +kernel
  exact fun b hb => check b (Finset.mem_powerset.mpr hb)

theorem three_original_color : Coloring threeAnchors threeAnchorColor := by
  unfold Coloring Mixed
  decide +kernel

theorem three_full_color :
    Coloring threeAnchorFamily (fun v => threeAnchorColor v || v == 0) := by
  unfold Coloring Mixed
  decide +kernel

theorem three_anchor_quadratic_failure :
    ¬ ∃ m, Anchored (threeAnchors.biUnion id) threeAnchorColor m ∧ FullHull {closingEdge} m := by
  rintro ⟨m,anchored,full⟩
  have shape : ThreeUniform {closingEdge} := by unfold ThreeUniform; decide +kernel
  have edge := (edge_eqs shape).mp (equations_of_full_hull shape full) closingEdge (by simp)
  have law := read_edge (x := 0) (y := 3) (z := 6) (by decide +kernel) (by rfl) edge
  have v0 : 0 ∈ threeAnchors.biUnion id := by decide +kernel
  have v3 : 3 ∈ threeAnchors.biUnion id := by decide +kernel
  have v6 : 6 ∈ threeAnchors.biUnion id := by decide +kernel
  have ze0 : m (atom 0) = false := anchored.1 0 v0
  have ze3 : m (atom 3) = false := anchored.1 3 v3
  have ze6 : m (atom 6) = false := anchored.1 6 v6
  have p03 : m (pair 0 3) = false := anchored.2 0 v0 3
  have p06 : m (pair 0 6) = false := anchored.2 0 v0 6
  have p36 : m (pair 3 6) = false := anchored.2 3 v3 6
  simp only [addSix,ze0,ze3,ze6,p03,p06,p36] at law
  exact Bool.false_ne_true law

theorem three_anchor_scope_limit :
    threeAnchors ⊆ threeAnchorFamily ∧ threeAnchors.card = 3 ∧
      closingEdge ∈ threeAnchorFamily := by
  decide +kernel

end CanonicalResidual.NAE.QuadraticMoments
