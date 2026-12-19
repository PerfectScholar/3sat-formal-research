import ResidualColourCyclicCover

namespace CanonicalResidual.ColourCyclicCover

open ColourApexFold (Graph adjacent adjacent_iff)
open ColourApexFold.SquareParityPadding (Loopless)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit
open TerminalCut (walk_reverse)

set_option maxRecDepth 14000
set_option maxHeartbeats 1050000

def Reaches (g : Graph) (x : Nat) (start : Sheet) (y : Nat) (i : Sheet) : Prop :=
  Merge.Walk (lift g).2 (code x start) (code y i)

private theorem three_sheets (i j k : Sheet) (different : i ≠ j) : k = i ∨ k = j ∨ k = j+(j-i) := by
  revert i j k
  decide

private theorem reaches_all_sheets {g : Graph} (loopless : Loopless g) {x y : Nat} {start i j : Sheet}
    (first : Reaches g x start y i) (second : Reaches g x start y j) (different : i ≠ j) :
    ∀ k, Reaches g x start y k := by
  have bridge : Merge.Walk (lift g).2 (code y i) (code y j) := (walk_reverse first).trans second
  have nextPhase : i+(j-i) = j := by rw [add_comm,sub_add_cancel]
  have next : Merge.Walk (lift g).2 (code y j) (code y (j+(j-i))) := by
    simpa only [rotate_code,nextPhase] using walk_rotate loopless bridge (j-i)
  intro k
  rcases three_sheets i j k different with eq | eq | eq
  · exact eq.symm ▸ first
  · exact eq.symm ▸ second
  · exact eq.symm ▸ second.trans next

private theorem reaches_edge_iff {g : Graph} (loopless : Loopless g) {x u v : Nat} {start i : Sheet}
    (edge : adjacent g u v = true) : Reaches g x start v (i+offset u v) ↔ Reaches g x start u i := by
  have lifted := adjacent_iff.mp ((adjacency_code_iff loopless (i := i)).mpr ⟨edge,rfl⟩)
  exact ⟨fun walk => walk.tail lifted.symm,fun walk => walk.tail lifted⟩

private def parity (row : Sheet → Bool) : Bool := Bool.xor (Bool.xor (row 0) (row 1)) (row 2)

private theorem parity_shift (delta : Sheet) (row : Sheet → Bool) :
    parity (fun i => row (i+delta)) = parity row := by
  revert delta row
  decide

private theorem parity_single (i : Sheet) : parity (fun j => decide (j = i)) = true := by
  revert i
  decide

private theorem parity_ne_of_odd_mask (keep first second : Sheet → Bool)
    (odd : parity keep = true) (different : ∀ i, keep i = true → first i ≠ second i) :
    parity (fun i => keep i && first i) ≠ parity (fun i => keep i && second i) := by
  revert keep first second
  decide

private theorem reaches_odd {g : Graph} (loopless : Loopless g) {x y : Nat} {start : Sheet}
    [∀ i : Sheet, Decidable (Reaches g x start y i)]
    (hit : ∃ i, Reaches g x start y i) : parity (fun i => decide (Reaches g x start y i)) = true := by
  obtain ⟨i,reached⟩ := hit
  by_cases second : ∃ j, i ≠ j ∧ Reaches g x start y j
  · obtain ⟨j,different,also⟩ := second
    have every := reaches_all_sheets loopless reached also different
    have mask : (fun i => decide (Reaches g x start y i)) = fun _ => true := by
      funext j
      exact decide_eq_true (every j)
    rw [mask]
    rfl
  · have mask : (fun j => decide (Reaches g x start y j)) = fun j => decide (j = i) := by
      funext j
      by_cases same : j = i
      · subst j; simp [reached]
      · have absent : ¬ Reaches g x start y j := fun got => second ⟨j,fun eq => same eq.symm,got⟩
        simp [same,absent]
    rw [mask]
    exact parity_single i

/-- Over a connected base, parity descends from any component of the cyclic cover. -/
theorem descend_two_colouring {g : Graph} (loopless : Loopless g) {root : Nat} (rootLive : root ∈ g.1)
    (connected : ∀ u ∈ g.1, ∀ v ∈ g.1, Merge.Walk g.2 u v) (start : Sheet)
    (allowed : Nat → Prop) (paint : Nat → Bool)
    (different : ∀ u ∈ g.1, ∀ v ∈ g.1, allowed u → allowed v → adjacent g u v = true →
      ∀ i, Reaches g root start u i → paint (code u i) ≠ paint (code v (i+offset u v))) :
    ∃ side : Nat → Bool, ∀ u ∈ g.1, ∀ v ∈ g.1, allowed u → allowed v → adjacent g u v = true → side u ≠ side v := by
  classical
  let mask (v : Nat) (i : Sheet) := decide (Reaches g root start v i)
  let side (v : Nat) := parity (fun i => mask v i && paint (code v i))
  refine ⟨side,?_⟩
  intro u hu v hv au av edge
  have hit : ∃ i, Reaches g root start u i := walk_lifts loopless (connected root rootLive u hu) start
  have odd : parity (mask u) = true := reaches_odd loopless hit
  have shifts (i : Sheet) : mask v (i+offset u v) = mask u i := by
    exact Bool.eq_iff_iff.mpr (by simpa [mask] using reaches_edge_iff loopless (start := start) (x := root) (i := i) edge)
  have differs := parity_ne_of_odd_mask (mask u) (fun i => paint (code u i))
    (fun i => paint (code v (i+offset u v))) odd (fun i got => different u hu v hv au av edge i (of_decide_eq_true got))
  intro same
  apply differs
  calc
    _ = side v := same
    _ = parity (fun i => mask v (i+offset u v) && paint (code v (i+offset u v))) :=
      (parity_shift _ _).symm
    _ = _ := congrArg parity (funext fun i => by rw [shifts i])

end CanonicalResidual.ColourCyclicCover
