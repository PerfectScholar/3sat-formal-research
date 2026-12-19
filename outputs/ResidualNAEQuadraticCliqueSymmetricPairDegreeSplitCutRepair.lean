import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitEnergy

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair

set_option maxHeartbeats 1500000

abbrev Demands := List (Nat × Nat)
abbrev Wires := List (Key × Nat)

def mass (ds : Demands) (side : Nat → Bool) : Nat :=
  (ds.map fun d => if side d.1 then d.2 else 0).sum

def capacity (ws : Wires) (side : Nat → Bool) : Nat :=
  (ws.map fun w => if side w.1.1 != side w.1.2 then w.2 else 0).sum

def CutPays (ds : Demands) (ws : Wires) : Prop :=
  ∀ side : Nat → Bool, min (mass ds side) (mass ds (fun v => !side v)) ≤ capacity ws side

def changes (ds : Demands) (s : Nat → Int) (value : Int) : Nat :=
  mass ds (fun v => s v != value)

def penalty (ws : Wires) (s : Nat → Int) : Int :=
  (ws.map fun w => (w.2 : Int)*(s w.1.1-s w.1.2)^2).sum

def Below (s : Nat → Int) (v : Nat) : Bool := s v == (-1 : Int)
def Above (s : Nat → Int) (v : Nat) : Bool := s v == (1 : Int)

def repairValue (ds : Demands) (s : Nat → Int) : Int :=
  if mass ds (fun v => !Below s v) ≤ mass ds (Below s) then -1
  else if mass ds (fun v => !Above s v) ≤ mass ds (Above s) then 1
  else 0

theorem repair_value_ternary (ds : Demands) (s : Nat → Int) :
    repairValue ds s = -1 ∨ repairValue ds s = 0 ∨ repairValue ds s = 1 := by
  unfold repairValue
  split
  · exact .inl rfl
  · split
    · exact .inr (.inr rfl)
    · exact .inr (.inl rfl)

private theorem changes_zero {ds : Demands} {s : Nat → Int} (hs : Ternary s) :
    changes ds s 0 = mass ds (Below s)+mass ds (Above s) := by
  unfold changes mass
  rw [← List.sum_map_add]
  congr 1
  apply List.map_congr_left
  intro d _
  rcases hs d.1 with h | h | h <;> simp [Below,Above,h]

theorem changes_le_two_smaller_sides {ds : Demands} {s : Nat → Int} (hs : Ternary s) :
    changes ds s (repairValue ds s) ≤
      min (mass ds (Below s)) (mass ds (fun v => !Below s v))+
      min (mass ds (Above s)) (mass ds (fun v => !Above s v)) := by
  unfold repairValue
  split
  next lo =>
    have same : changes ds s (-1) = mass ds (fun v => !Below s v) := rfl
    rw [same,min_eq_right lo]
    exact Nat.le_add_right _ _
  next lo =>
    split
    next hi =>
      have same : changes ds s 1 = mass ds (fun v => !Above s v) := rfl
      rw [same,min_eq_right hi]
      exact Nat.le_add_left _ _
    next hi =>
      rw [changes_zero hs,min_eq_left (Nat.le_of_lt (Nat.lt_of_not_ge lo)),
        min_eq_left (Nat.le_of_lt (Nat.lt_of_not_ge hi))]

theorem two_cuts_le_penalty (ws : Wires) {s : Nat → Int} (hs : Ternary s) :
    (capacity ws (Below s) : Int)+(capacity ws (Above s) : Int) ≤ penalty ws s := by
  have inductionStep (w : Key × Nat) :
      (if Below s w.1.1 != Below s w.1.2 then (w.2 : Int) else 0)+
      (if Above s w.1.1 != Above s w.1.2 then (w.2 : Int) else 0) ≤ (w.2 : Int)*(s w.1.1-s w.1.2)^2 := by
    rcases hs w.1.1 with a | a | a <;> rcases hs w.1.2 with b | b | b <;>
      simp [Below,Above,a,b] <;> omega
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have localStep := inductionStep w
    simp only [capacity,penalty,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_ite,Nat.cast_zero] at ih ⊢
    omega

theorem cut_pays_rounding {ds : Demands} {ws : Wires} (h : CutPays ds ws) {s : Nat → Int} (hs : Ternary s) :
    (changes ds s (repairValue ds s) : Int) ≤ penalty ws s := by
  have lo := h (Below s)
  have hi := h (Above s)
  have cost : changes ds s (repairValue ds s) ≤ capacity ws (Below s)+capacity ws (Above s) :=
    (changes_le_two_smaller_sides hs).trans (Nat.add_le_add lo hi)
  exact (show (changes ds s (repairValue ds s) : Int) ≤
    (capacity ws (Below s) : Int)+(capacity ws (Above s) : Int) by exact_mod_cast cost).trans
    (two_cuts_le_penalty ws hs)

def paint (side : Nat → Bool) (v : Nat) : Int := if side v then 1 else 0

theorem paint_ternary (side : Nat → Bool) : Ternary (paint side) := by
  intro v
  cases h : side v <;> simp [paint,h]

theorem paint_penalty (ws : Wires) (side : Nat → Bool) :
    penalty ws (paint side) = capacity ws side := by
  unfold penalty capacity
  rw [Nat.cast_list_sum]
  simp only [List.map_map,Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro w _
  cases a : side w.1.1 <;> cases b : side w.1.2 <;> simp [paint,a,b]

private theorem two_sides_le_paint_changes (ds : Demands) (side : Nat → Bool) (t : Int) :
    min (mass ds side) (mass ds (fun v => !side v)) ≤ changes ds (paint side) t := by
  by_cases h : t = 0
  · subst t
    have cost : changes ds (paint side) 0 = mass ds side := by
      unfold changes mass
      congr 1
      apply List.map_congr_left
      intro d _
      cases a : side d.1 <;> simp [paint,a]
    exact cost.symm ▸ min_le_left _ _
  · apply (min_le_right ..).trans
    unfold changes mass
    apply List.sum_le_sum
    intro d _
    cases a : side d.1 <;> simp [paint,a,Ne.symm h]

theorem cut_pays_iff_uniform_repair (ds : Demands) (ws : Wires) :
    CutPays ds ws ↔ ∀ s : Nat → Int, Ternary s →
      ∃ t : Int, (t = -1 ∨ t = 0 ∨ t = 1) ∧ (changes ds s t : Int) ≤ penalty ws s := by
  constructor
  · intro h s hs
    exact ⟨repairValue ds s,repair_value_ternary ds s,cut_pays_rounding h hs⟩
  · intro round side
    obtain ⟨t,_,paid⟩ := round (paint side) (paint_ternary side)
    rw [paint_penalty] at paid
    exact (two_sides_le_paint_changes ds side t).trans (Int.ofNat_le.mp paid)

theorem cut_counterexample_iff (ds : Demands) (ws : Wires) :
    ¬ CutPays ds ws ↔ ∃ side : Nat → Bool,
      capacity ws side < mass ds side ∧ capacity ws side < mass ds (fun v => !side v) := by
  unfold CutPays
  push Not
  simp only [lt_min_iff]

#print axioms cut_pays_rounding
#print axioms cut_pays_iff_uniform_repair
#print axioms cut_counterexample_iff

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair
