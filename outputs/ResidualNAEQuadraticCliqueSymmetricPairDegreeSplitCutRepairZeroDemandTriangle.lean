import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitCutRepairOnePort

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair

namespace ZeroDemand

set_option maxHeartbeats 2300000

abbrev StarPacket := (Nat × Nat) × (Nat × Nat) × (Nat × Nat)

def clipped (a b c : Nat) : Nat := min a (b+c)

def triAB (a b c : Nat) : Nat := clipped a b c+clipped b a c-clipped c a b
def triAC (a b c : Nat) : Nat := clipped a b c+clipped c a b-clipped b a c
def triBC (a b c : Nat) : Nat := clipped b a c+clipped c a b-clipped a b c

def costBit (a : Nat) (s t : Bool) : Nat := if s != t then a else 0

def starEval (a b c : Nat) (p x y z : Bool) : Nat :=
  costBit a p x+costBit b p y+costBit c p z

def triangleEval (a b c : Nat) (x y z : Bool) : Nat :=
  costBit (triAB a b c) x y+costBit (triAC a b c) x z+costBit (triBC a b c) y z

theorem clipped_triangle (a b c : Nat) :
    clipped a b c ≤ clipped b a c+clipped c a b ∧
    clipped b a c ≤ clipped a b c+clipped c a b ∧
    clipped c a b ≤ clipped a b c+clipped b a c := by
  unfold clipped
  omega

theorem doubled_triangle_eval (a b c : Nat) (x y z : Bool) :
    triangleEval a b c x y z = 2*min (starEval a b c false x y z) (starEval a b c true x y z) := by
  have ⟨one,two,three⟩ := clipped_triangle a b c
  cases x <;> cases y <;> cases z <;>
    simp [triangleEval,starEval,costBit,triAB,triAC,triBC,clipped,add_comm,add_left_comm] at * <;> omega

def starWires (center : Nat) (p : StarPacket) : Wires :=
  [((center,p.1.1),p.1.2),((center,p.2.1.1),p.2.1.2),((center,p.2.2.1),p.2.2.2)]

def triangleWires (p : StarPacket) : Wires :=
  [((p.1.1,p.2.1.1),triAB p.1.2 p.2.1.2 p.2.2.2),
   ((p.1.1,p.2.2.1),triAC p.1.2 p.2.1.2 p.2.2.2),
   ((p.2.1.1,p.2.2.1),triBC p.1.2 p.2.1.2 p.2.2.2)]

theorem star_capacity (center : Nat) (p : StarPacket) (s : Nat → Bool) :
    capacity (starWires center p) s =
      starEval p.1.2 p.2.1.2 p.2.2.2 (s center) (s p.1.1) (s p.2.1.1) (s p.2.2.1) := by
  simp [starWires,starEval,capacity,costBit,Nat.add_assoc]

theorem triangle_capacity (p : StarPacket) (s : Nat → Bool) :
    capacity (triangleWires p) s =
      triangleEval p.1.2 p.2.1.2 p.2.2.2 (s p.1.1) (s p.2.1.1) (s p.2.2.1) := by
  simp [triangleWires,triangleEval,capacity,costBit,Nat.add_assoc]

def bestColor (p : StarPacket) (s : Nat → Bool) : Bool :=
  if starEval p.1.2 p.2.1.2 p.2.2.2 true (s p.1.1) (s p.2.1.1) (s p.2.2.1) <
    starEval p.1.2 p.2.1.2 p.2.2.2 false (s p.1.1) (s p.2.1.1) (s p.2.2.1) then true else false

theorem best_color_min (p : StarPacket) (s : Nat → Bool) :
    starEval p.1.2 p.2.1.2 p.2.2.2 (bestColor p s) (s p.1.1) (s p.2.1.1) (s p.2.2.1) =
      min (starEval p.1.2 p.2.1.2 p.2.2.2 false (s p.1.1) (s p.2.1.1) (s p.2.2.1))
        (starEval p.1.2 p.2.1.2 p.2.2.2 true (s p.1.1) (s p.2.1.1) (s p.2.2.1)) := by
  unfold bestColor
  split
  · rename_i h
    exact (Nat.min_eq_right (Nat.le_of_lt h)).symm
  · rename_i h
    exact (Nat.min_eq_left (Nat.le_of_not_gt h)).symm

def doubleWeight {α : Type} (p : α × Nat) : α × Nat := (p.1,2*p.2)

private theorem double_cap_list {α : Type} (rows : List (α × Nat)) (f : α → Bool) :
    ((rows.map doubleWeight).map fun p => if f p.1 then p.2 else 0).sum =
      2*(rows.map fun p => if f p.1 then p.2 else 0).sum := by
  induction rows with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons,doubleWeight] at ih ⊢
    rw [ih,Nat.mul_add]
    cases f p.1 <;> simp

theorem double_mass (ds : Demands) (s : Nat → Bool) :
    mass (ds.map doubleWeight) s = 2*mass ds s := double_cap_list ds s

theorem double_capacity (ws : Wires) (s : Nat → Bool) :
    capacity (ws.map doubleWeight) s = 2*capacity ws s :=
  double_cap_list ws (fun p => s p.1 != s p.2)

def StarReady (q : Network) (center : Nat) (p : StarPacket) : Prop :=
  center ∉ names q ∧ center ≠ p.1.1 ∧ center ≠ p.2.1.1 ∧ center ≠ p.2.2.1

def starNetwork (q : Network) (center : Nat) (p : StarPacket) : Network :=
  (q.1,q.2++starWires center p)

def triangleNetwork (q : Network) (p : StarPacket) : Network :=
  (q.1.map doubleWeight,q.2.map doubleWeight ++ triangleWires p)

theorem triangle_reduction_exact {q : Network} {center : Nat} {p : StarPacket} (ready : StarReady q center p) :
    (∃ s : Nat → Bool, violates (starNetwork q center p) s) ↔
      ∃ s : Nat → Bool, violates (triangleNetwork q p) s := by
  constructor
  · rintro ⟨s,bad⟩
    have eq := doubled_triangle_eval p.1.2 p.2.1.2 p.2.2.2 (s p.1.1) (s p.2.1.1) (s p.2.2.1)
    have cap : capacity (triangleWires p) s ≤ 2*capacity (starWires center p) s := by
      rw [triangle_capacity,star_capacity,eq]
      cases s center
      · exact Nat.mul_le_mul_left _ (min_le_left _ _)
      · exact Nat.mul_le_mul_left _ (min_le_right _ _)
    change capacity (q.2++starWires center p) s < min (mass q.1 s) (mass q.1 (fun v => !s v)) at bad
    rw [capacity_append,lt_min_iff] at bad
    refine ⟨s,?_⟩
    simp only [violates,triangleNetwork,capacity_append,double_capacity,double_mass,lt_min_iff]
    constructor <;> omega
  · rintro ⟨s,bad⟩
    let t (v : Nat) := if v = center then bestColor p s else s v
    have agrees : ∀ v ∈ names q, t v = s v := by
      intro v hv
      have away : v ≠ center := fun h => ready.1 (h ▸ hv)
      simp [t,away]
    have first := cut_fields_congr_names q agrees
    have other := cut_fields_congr_names q (fun v hv => congrArg Bool.not (agrees v hv))
    have c₀ : t center = bestColor p s := by simp [t]
    have c₁ : t p.1.1 = s p.1.1 := by simp [t,ready.2.1.symm]
    have c₂ : t p.2.1.1 = s p.2.1.1 := by simp [t,ready.2.2.1.symm]
    have c₃ : t p.2.2.1 = s p.2.2.1 := by simp [t,ready.2.2.2.symm]
    have cap : capacity (triangleWires p) s = 2*capacity (starWires center p) t := by
      rw [triangle_capacity,star_capacity,c₀,c₁,c₂,c₃,best_color_min]
      exact doubled_triangle_eval _ _ _ _ _ _
    simp only [violates,triangleNetwork,capacity_append,double_capacity,double_mass,lt_min_iff] at bad
    refine ⟨t,?_⟩
    simp only [violates,starNetwork,capacity_append,first.1,first.2,other.1,lt_min_iff]
    constructor <;> omega

theorem four_unit_star_no_triangle (scale a b c d e f : Nat) (positive : 0 < scale)
    (single₁ : a+b+c = scale) (single₂ : a+d+e = scale) (pair₁₂ : b+c+d+e = 2*scale)
    (single₃ : b+d+f = scale) (pair₁₃ : a+c+d+f = 2*scale)
    (single₄ : c+e+f = scale) (pair₁₄ : a+b+e+f = 2*scale) : False := by
  omega

#print axioms doubled_triangle_eval
#print axioms triangle_reduction_exact
#print axioms four_unit_star_no_triangle

end ZeroDemand
end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.CutRepair
