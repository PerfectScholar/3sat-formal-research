import ResidualBijectionBarrier
import Mathlib.Logic.Relation

/-! All variables are live in the switched residuals, and their clause
    graphs are connected. The common hub adds only a free Boolean; the
    attached gates are functional. -/

namespace ResidualBijectionBarrier

open Cslib.Logic.PL ResidualCountMarkers ResidualThresholdCNF

def Adjacent {V : Type} (φ : CNF V) (u v : V) : Prop :=
  ∃ c ∈ φ, ∃ a b, (u, a) ∈ c ∧ (v, b) ∈ c

abbrev Path {V : Type} (φ : CNF V) (u v : V) :=
  Relation.ReflTransGen (Adjacent φ) u v

private theorem edge_symm {V : Type} {φ : CNF V} {u v : V} (edge : Adjacent φ u v) :
    Adjacent φ v u := by
  obtain ⟨c, hc, a, b, hu, hv⟩ := edge
  exact ⟨c, hc, b, a, hv, hu⟩

private theorem edge_mono {V : Type} {φ ψ : CNF V} (sub : φ ⊆ ψ) {u v : V}
    (edge : Adjacent φ u v) : Adjacent ψ u v := by
  obtain ⟨c, hc, a, b, hu, hv⟩ := edge
  exact ⟨c, sub hc, a, b, hu, hv⟩

private theorem edge_relabel {V W : Type} (label : V → W) {φ : CNF V} {u v : V}
    (edge : Adjacent φ u v) : Adjacent (φ.relabel label) (label u) (label v) := by
  obtain ⟨c, hc, a, b, hu, hv⟩ := edge
  refine ⟨Clause.relabel label c, List.mem_map.mpr ⟨c, hc, rfl⟩, a, b, ?_, ?_⟩
  · exact List.mem_map.mpr ⟨(u, a), hu, rfl⟩
  · exact List.mem_map.mpr ⟨(v, b), hv, rfl⟩

private theorem mapPath {V W : Type} {φ : CNF V} {ψ : CNF W} (label : V → W) {u v : V}
    (remap : ∀ {a b}, Adjacent φ a b → Adjacent ψ (label a) (label b))
    (path : Path φ u v) : Path ψ (label u) (label v) := by
  induction path with
  | refl => exact .refl
  | tail _ edge ih => exact ih.tail (remap edge)

private theorem gate_edges {V : Type} (andMode : Bool) (out : V) (x y : Literal V) :
    let f := (if andMode then andGate else orGate) out x y
    Adjacent f out x.1 ∧ Adjacent f out y.1 ∧ Adjacent f x.1 y.1 := by
  rcases x with ⟨x, xb⟩
  rcases y with ⟨y, yb⟩
  cases andMode with
  | false =>
    let c : Clause V := [(x, xb), (y, yb), (out, false)]
    have mem : c ∈ orGate out (x, xb) (y, yb) := by simp [c, orGate]
    exact ⟨⟨c, mem, false, xb, by simp [c], by simp [c]⟩,
      ⟨c, mem, false, yb, by simp [c], by simp [c]⟩,
      ⟨c, mem, xb, yb, by simp [c], by simp [c]⟩⟩
  | true =>
    let c : Clause V := [(x, !xb), (y, !yb), (out, true)]
    have mem : c ∈ andGate out (x, xb) (y, yb) := by simp [c, andGate, Std.Sat.Literal.negate]
    exact ⟨⟨c, mem, true, !xb, by simp [c], by simp [c]⟩,
      ⟨c, mem, true, !yb, by simp [c], by simp [c]⟩,
      ⟨c, mem, !xb, !yb, by simp [c], by simp [c]⟩⟩

private theorem comparator_connected (n bound : Nat) (v : LocalVar n) :
    Path (comparator n bound) (output n) v := by
  induction n generalizing bound with
  | zero =>
    have hv : v = output 0 := by
      cases v with
      | inl i => exact Fin.elim0 i
      | inr i => congr 1; apply Fin.ext; simp
    rw [hv]
  | succ n ih =>
    let tail := comparator n (smaller n bound)
    let head := (if bound ≤ 2 ^ n then andGate else orGate)
      (output (n + 1)) (input (Fin.last n), false) (embed (output n), true)
    have edges : Adjacent head (output (n + 1)) (input (Fin.last n)) ∧
        Adjacent head (output (n + 1)) (embed (output n)) := by
      by_cases mode : bound ≤ 2 ^ n
      · have links := gate_edges true (output (n + 1))
          (input (Fin.last n), false) (embed (output n), true)
        simp only [head, ite_eq_left mode]
        exact ⟨links.1, links.2.1⟩
      · have links := gate_edges false (output (n + 1))
          (input (Fin.last n), false) (embed (output n), true)
        simp only [head, ite_eq_right mode]
        exact ⟨links.1, links.2.1⟩
    change Path (tail.relabel embed ++ head) (output (n + 1)) v
    have high := Relation.ReflTransGen.single
      (edge_mono (fun _ h => List.mem_append_right _ h) edges.1 :
        Adjacent (tail.relabel embed ++ head) (output (n + 1)) (input (Fin.last n)))
    have remap (v' : LocalVar n) : Path (tail.relabel embed ++ head) (output (n + 1)) (embed v') := by
      apply Relation.ReflTransGen.head
        (edge_mono (fun _ h => List.mem_append_right _ h) edges.2)
      exact mapPath embed
        (fun edge => edge_mono (fun _ h => List.mem_append_left _ h) (edge_relabel embed edge))
        (ih (smaller n bound) v')
    cases v with
    | inl i =>
      exact Fin.lastCases high (fun j => remap (input j)) i
    | inr i =>
      exact Fin.lastCases Relation.ReflTransGen.refl (fun j => remap (gate j)) i

private theorem block_subset {n : Nat} (p : Fin n → Bool) (i : Fin n) : block i ⊆ residual p := by
  intro c hc
  exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_append_left _ hc⟩

private theorem hub_edges {n : Nat} (p : Fin n → Bool) (i : Fin n) :
    Adjacent (residual p) hub (highBit i) ∧ Adjacent (residual p) hub (joinVar i) := by
  have links := gate_edges true (joinVar i) (hub, true) (highBit i, true)
  have addGuard : andGate (joinVar i) (hub, true) (highBit i, true) ⊆ residual p := by
    intro c hc
    exact block_subset p i (List.mem_append_right _ hc)
  exact ⟨edge_mono addGuard links.2.2, edge_mono addGuard (edge_symm links.1)⟩

theorem residual_connected {n : Nat} (p : Fin n → Bool) (v : Variable n) :
    Path (residual p) hub v := by
  cases v with
  | none => exact .refl
  | some packed =>
    rcases packed with ⟨i, channel⟩
    have edges := hub_edges p i
    cases channel with
    | none => exact .single edges.2
    | some v =>
      have fromOutput (x : LocalVar (width i)) : Path (residual p) (acceptBit i) (localVar i x) := by
        apply mapPath (localVar i) _ (comparator_connected (width i) (marker i) x)
        intro a b edge
        exact edge_mono (fun _ hc => block_subset p i (List.mem_append_left _ hc))
          (edge_relabel (localVar i) edge)
      have toOutput : Path (residual p) (highBit i) (acceptBit i) := by
        let _ : Std.Symm (Adjacent (residual p)) := ⟨fun _ _ => edge_symm⟩
        exact Std.Symm.symm _ _ (fromOutput (input (Fin.last (lowBits i))))
      exact Relation.ReflTransGen.head edges.1 (toOutput.trans (fromOutput v))

private theorem edge_live_right {V : Type} {φ : CNF V} {u v : V} (edge : Adjacent φ u v) :
    v ∈ φ.vars := by
  obtain ⟨c, hc, _, b, _, hv⟩ := edge
  exact CNF.mem_vars.mpr ⟨c, hc, b, hv⟩

theorem every_variable_live {n : Nat} (pos : 0 < n) (p : Fin n → Bool) (v : Variable n) :
    v ∈ (residual p).vars := by
  have begins := edge_live_right (edge_symm (hub_edges p ⟨0, pos⟩).1)
  induction residual_connected p v with
  | refl => exact begins
  | tail _ edge _ => exact edge_live_right edge

theorem zero_inputs_witness {n : Nat} (p : Fin n → Bool) : (residual p).Satisfiable := by
  have positive (i : Fin n) : 0 < limit p i := by
    cases b : p i with
    | false => simpa [limit, b] using Nat.two_pow_pos (lowBits i)
    | true =>
      have h := marker_gt_one i
      simp [limit, b]
      omega
  let choices : Choices p := (false, fun i => ⟨0, positive i⟩)
  let model := (modelEquiv p).symm choices
  exact ⟨model.val, model.property⟩

end ResidualBijectionBarrier

#print axioms ResidualBijectionBarrier.residual_connected
#print axioms ResidualBijectionBarrier.every_variable_live
#print axioms ResidualBijectionBarrier.zero_inputs_witness
