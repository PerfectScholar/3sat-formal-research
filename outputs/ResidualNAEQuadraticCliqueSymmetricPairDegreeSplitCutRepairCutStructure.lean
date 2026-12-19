import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitCutRepairNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1700000

def DisjointSides (a b : Nat → Bool) : Prop := ∀ v, (a v && b v) = false

def NoCrossWire (ws : Wires) (a b : Nat → Bool) : Prop :=
  ∀ w ∈ ws, 0 < w.2 → (a w.1.1 && b w.1.2) = false ∧ (b w.1.1 && a w.1.2) = false

def HasVertex (q : Network) (side : Nat → Bool) : Prop := ∃ v ∈ names q, side v = true

def Connected (q : Network) : Prop :=
  ∀ side : Nat → Bool, HasVertex q side → HasVertex q (fun v => !side v) → 0 < capacity q.2 side

def Splittable (q : Network) (side : Nat → Bool) : Prop :=
  ∃ a b : Nat → Bool, (∀ v, side v = (a v || b v)) ∧ DisjointSides a b ∧
    NoCrossWire q.2 a b ∧ HasVertex q a ∧ HasVertex q b

theorem mass_disjoint_union (ds : Demands) {a b : Nat → Bool} (disjoint : DisjointSides a b) :
    mass ds (fun v => a v || b v) = mass ds a+mass ds b := by
  unfold mass
  rw [← List.sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro d _
  have no := disjoint d.1
  cases h : a d.1 <;> cases k : b d.1 <;> simp [h,k] at no ⊢

theorem capacity_separate_union (ws : Wires) {a b : Nat → Bool} (disjoint : DisjointSides a b)
    (separate : NoCrossWire ws a b) :
    capacity ws (fun v => a v || b v) = capacity ws a+capacity ws b := by
  unfold capacity
  rw [← List.sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro w hw
  by_cases positive : 0 < w.2
  · obtain ⟨c₀,c₁⟩ := separate w hw positive
    have n₀ := disjoint w.1.1
    have n₁ := disjoint w.1.2
    cases a₀ : a w.1.1 <;> cases a₁ : a w.1.2 <;> cases b₀ : b w.1.1 <;> cases b₁ : b w.1.2 <;>
      simp [a₀,a₁,b₀,b₁] at c₀ c₁ n₀ n₁ ⊢
  · have zero : w.2 = 0 := by omega
    simp [zero]

theorem mass_complement (ds : Demands) (a : Nat → Bool) :
    mass ds a+mass ds (fun v => !a v) = mass ds (fun _ => true) := by
  have disjoint : DisjointSides a (fun v => !a v) := by
    intro v
    change (a v && !a v) = false
    cases a v <;> rfl
  have all : (fun v => a v || !a v) = (fun _ => true) := by funext v; cases a v <;> rfl
  rw [← mass_disjoint_union ds disjoint,all]

theorem capacity_complement (ws : Wires) (a : Nat → Bool) :
    capacity ws (fun v => !a v) = capacity ws a := by
  unfold capacity
  apply congrArg List.sum
  apply List.map_congr_left
  intro w _
  dsimp only
  rw [Bool.not_bne_not]

theorem violates_complement (q : Network) (a : Nat → Bool) :
    violates q (fun v => !a v) ↔ violates q a := by
  simp only [violates,capacity_complement,Bool.not_not]
  rw [min_comm]

private theorem opposite_has_vertex {q : Network} {a b : Nat → Bool} (disjoint : DisjointSides a b)
    (present : HasVertex q b) : HasVertex q (fun v => !a v) := by
  obtain ⟨v,hv,hb⟩ := present
  have off := disjoint v
  rw [hb,Bool.and_true] at off
  exact ⟨v,hv,by simp [off]⟩

theorem split_smaller_violation {q : Network} (connected : Connected q) {s : Nat → Bool}
    (violation : violates q s) (split : Splittable q s) :
    ∃ t : Nat → Bool, violates q t ∧ capacity q.2 t < capacity q.2 s := by
  obtain ⟨a,b,total,disjoint,separate,hasA,hasB⟩ := split
  have posA := connected a hasA (opposite_has_vertex disjoint hasB)
  have reverse : DisjointSides b a := by intro v; rw [Bool.and_comm]; exact disjoint v
  have posB := connected b hasB (opposite_has_vertex reverse hasA)
  have fn : s = fun v => a v || b v := funext total
  have addMass : mass q.1 s = mass q.1 a+mass q.1 b := fn.symm ▸ mass_disjoint_union q.1 disjoint
  have addCap : capacity q.2 s = capacity q.2 a+capacity q.2 b :=
    fn.symm ▸ capacity_separate_union q.2 disjoint separate
  have compS := mass_complement q.1 s
  have compA := mass_complement q.1 a
  have compB := mass_complement q.1 b
  obtain ⟨low,high⟩ := lt_min_iff.mp violation
  have fails : capacity q.2 a < mass q.1 a ∨ capacity q.2 b < mass q.1 b := by omega
  rcases fails with bad | bad
  · exact ⟨a,lt_min bad (by omega),by omega⟩
  · exact ⟨b,lt_min bad (by omega),by omega⟩

theorem violating_cut_with_two_unsplittable_sides {q : Network} (connected : Connected q) :
    q ∈ ViolatingCut ↔ ∃ side : Nat → Bool, violates q side ∧
      ¬ Splittable q side ∧ ¬ Splittable q (fun v => !side v) := by
  classical
  change ¬ CutPays q.1 q.2 ↔ _
  rw [cut_counterexample_iff]
  constructor
  · rintro ⟨a,lo,hi⟩
    have existsValue : ∃ n : Nat, ∃ side, violates q side ∧ capacity q.2 side = n :=
      ⟨capacity q.2 a,a,lt_min lo hi,rfl⟩
    obtain ⟨b,fails,optimal⟩ := Nat.find_spec existsValue
    have minimal (side : Nat → Bool) (h : violates q side) : capacity q.2 b ≤ capacity q.2 side := by
      rw [optimal]
      exact Nat.find_min' existsValue ⟨side,h,rfl⟩
    refine ⟨b,fails,?_,?_⟩
    · intro split
      obtain ⟨side,h,strict⟩ := split_smaller_violation connected fails split
      exact (not_lt_of_ge (minimal side h)) strict
    · intro split
      obtain ⟨side,h,strict⟩ := split_smaller_violation connected
        ((violates_complement q b).mpr fails) split
      rw [capacity_complement] at strict
      exact (not_lt_of_ge (minimal side h)) strict
  · rintro ⟨a,bad,_,_⟩
    exact ⟨a,lt_min_iff.mp bad⟩

#print axioms split_smaller_violation
#print axioms violating_cut_with_two_unsplittable_sides

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair
