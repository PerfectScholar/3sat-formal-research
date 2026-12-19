import ResidualAffineSignalExteriorSupportTriangle
import ResidualAffineSignalExteriorSupportColourFamily
import CslibFrontier.Foundations.Data.BitString.ZModSpace
import Mathlib.LinearAlgebra.Dimension.Finite

/-! A full Boolean subcube of feasible supports forces independent parity columns.
For a binary forbidden-pair frame, cliques give exactly these subcubes. -/
namespace CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.Dimension

open Cslib Cslib.Logic.PL PhaseJoin BitString
open TwoTerminal (Names)
open Triangle (Edges adjacent_exact adjacent_models)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover (adjacent)
open scoped BigOperators

set_option maxRecDepth 7300
set_option maxHeartbeats 4900000

abbrev Bits (k : Nat) := Fin k → ZMod 2

def Feasible (q : Boundary) (s : Finset Nat) : Prop :=
  ∃ a : Nat → Bool,q.1.eval a = true ∧ (support q.2 a).toFinset = s

def syndrome {k : Nat} (tag : Nat → Bits k) (s : Finset Nat) : Bits k := ∑ x ∈ s,tag x

def DetectsWith {k : Nat} (q : Boundary) (tag : Nat → Bits k) : Prop :=
  ∀ s,Feasible q s → (syndrome tag s = 0 ↔ s = ∅)

def Clique (es : Edges) (s : Finset Nat) : Prop :=
  ∀ x ∈ s,∀ y ∈ s,x ≠ y → adjacent es x y = true

theorem detectsWith_independent {q : Boundary} {k : Nat} {tag : Nat → Bits k} {s : Finset Nat}
    (cube : ∀ t ⊆ s,Feasible q t) (exact_ : DetectsWith q tag) :
    LinearIndependent (ZMod 2) (fun x : ↥s => tag x.val) := by
  classical
  apply linearIndependent_iff'.mpr
  intro used g zero
  let chosen := used.filter (fun x => g x ≠ 0)
  let names : ↥s ↪ Nat := ⟨Subtype.val,Subtype.val_injective⟩
  let picked := chosen.map names
  have inside : picked ⊆ s := by
    intro v hv
    obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hv
    exact x.property
  have one_of_nonzero (b : ZMod 2) (nonzero : b ≠ 0) : b = 1 := by
    have binary : ∀ c : ZMod 2,c = 0 ∨ c = 1 := by decide
    exact (binary b).resolve_left nonzero
  have gone : syndrome tag picked = 0 := by
    unfold syndrome picked
    rw [Finset.sum_map]
    change (∑ x ∈ used.filter (fun x => g x ≠ 0),tag x.val) = 0
    rw [Finset.sum_filter]
    convert zero using 1
    apply Finset.sum_congr rfl
    intro x _
    by_cases off : g x = 0
    · simp [off]
    · simp [one_of_nonzero (g x) off]
  have empty := (exact_ picked (cube picked inside)).mp gone
  intro x seen
  by_contra nonzero
  have hx : x.val ∈ picked := Finset.mem_map.mpr ⟨x,Finset.mem_filter.mpr ⟨seen,nonzero⟩,rfl⟩
  simp [empty] at hx

theorem cube_dimension {q : Boundary} {k : Nat} {tag : Nat → Bits k} {s : Finset Nat}
    (cube : ∀ t ⊆ s,Feasible q t) (exact_ : DetectsWith q tag) : s.card ≤ k := by
  have dim := (detectsWith_independent cube exact_).fintype_card_le_finrank
  simpa [Bits,Module.finrank_pi] using dim

theorem feasible_frame {ns : Names} {allowed : Edge → Bool} {s : Finset Nat} :
    Feasible (frame ns allowed,ns) s ↔ s ⊆ ns.toFinset ∧ Clique (edges (frame ns allowed,ns)) s := by
  constructor
  · rintro ⟨a,model,same⟩
    have holds (x : Nat) (used : x ∈ s) : x ∈ ns ∧ a x = true :=
      mem_support.mp (List.mem_toFinset.mp (same.symm ▸ used))
    refine ⟨fun x used => List.mem_toFinset.mpr (holds x used).1,?_⟩
    intro x hx y hy ne
    exact (adjacent_models (frame_width ns allowed)).mpr
      ⟨(holds x hx).1,(holds y hy).1,ne,a,model,(holds x hx).2,(holds y hy).2⟩
  · rintro ⟨within,complete⟩
    let a (x : Nat) : Bool := decide (x ∈ s)
    refine ⟨a,(frame_exact ns allowed a).mpr ?_,?_⟩
    · rintro ⟨x,y⟩ seen no ⟨hx,hy⟩
      have order := (mem_pairs.mp seen).2.2
      have both := complete x (of_decide_eq_true hx) y (of_decide_eq_true hy) order.ne
      have actual : (x,y) ∈ edges (frame ns allowed,ns) :=
        (adjacent_exact _ _ _).mp both |>.resolve_right (fun reversed =>
          order.not_gt (mem_pairs.mp (List.mem_filter.mp reversed).1).2.2)
      exact Bool.noConfusion (((edges_frame.mp actual).2.2.2).symm.trans no)
    · ext x
      rw [List.mem_toFinset,mem_support]
      exact ⟨fun h => of_decide_eq_true h.2,fun h => ⟨List.mem_toFinset.mp (within h),decide_eq_true h⟩⟩

theorem clique_dimension {ns : Names} {allowed : Edge → Bool} {s : Finset Nat} {k : Nat} {tag : Nat → Bits k}
    (inside : s ⊆ ns.toFinset) (clique : Clique (edges (frame ns allowed,ns)) s)
    (exact_ : DetectsWith (frame ns allowed,ns) tag) : s.card ≤ k :=
  cube_dimension (fun _ sub => feasible_frame.mpr
    ⟨sub.trans inside,fun x hx y hy ne => clique x (sub hx) y (sub hy) ne⟩) exact_

def Proper {k : Nat} (es : Edges) (label : Nat → Fin k) : Prop := ∀ e ∈ es,label e.1 ≠ label e.2

def oneHot {k : Nat} (label : Nat → Fin k) (x : Nat) : Bits k := fun i => if label x = i then 1 else 0

theorem oneHot_on_clique {k : Nat} {es : Edges} {label : Nat → Fin k} (proper : Proper es label)
    {s : Finset Nat} (clique : Clique es s) : syndrome (oneHot label) s = 0 ↔ s = ∅ := by
  classical
  constructor
  · intro zero
    by_contra no
    obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr no
    have atX : syndrome (oneHot label) s (label x) = 1 := by
      rw [syndrome,Finset.sum_apply]
      rw [Finset.sum_eq_single_of_mem x hx]
      · simp [oneHot]
      · intro y hy ne
        have edge := (adjacent_exact es y x).mp (clique y hy x hx ne)
        have different := edge.elim (proper (y,x)) (fun rev => (proper (x,y) rev).symm)
        simp [oneHot,different]
    have off := congrFun zero (label x)
    rw [atX] at off
    exact one_ne_zero off
  · rintro rfl
    simp [syndrome]

theorem oneHot_detects {k : Nat} {q : Boundary} {label : Nat → Fin k} (thin : ProjectedPins.Binary q.1)
    (proper : Proper (edges q) label) : DetectsWith q (oneHot label) := by
  intro s known
  obtain ⟨a,model,rfl⟩ := known
  apply oneHot_on_clique proper
  intro x hx y hy ne
  obtain ⟨xu,xt⟩ := mem_support.mp (List.mem_toFinset.mp hx)
  obtain ⟨yu,yt⟩ := mem_support.mp (List.mem_toFinset.mp hy)
  exact (adjacent_models thin).mpr ⟨xu,yu,ne,a,model,xt,yt⟩

end CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.Dimension
