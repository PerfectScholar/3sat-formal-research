import ResidualProbeSharedSeedPairCoverComplementSeparator

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComplementSeparator

def tokens (cap size : Nat) : Nat :=
  if size ≤ cap then 1 else (cap+3)*(size-cap)-1

theorem tokens_pos (cap size : Nat) : 0 < tokens cap size := by
  unfold tokens
  split
  · decide
  · rename_i big
    have enough : 1 ≤ size-cap := by omega
    have product := Nat.mul_le_mul_left (cap+3) enough
    simp only [Nat.mul_one] at product
    omega

theorem tokens_le (cap size : Nat) : tokens cap size ≤ (cap+3)*(size+1) := by
  unfold tokens
  split
  · have product := Nat.mul_le_mul_left (cap+3) (show 1 ≤ size+1 by omega)
    simp only [Nat.mul_one] at product
    omega
  · exact (Nat.sub_le ..).trans (Nat.mul_le_mul_left _ (by omega))

private def lobeTokens (cap cut : Nat) (sizes : List Nat) : Nat :=
  (sizes.map fun size => tokens cap (cut+size)).sum

private theorem length_le_sum (sizes : List Nat) (positive : ∀ x ∈ sizes, 0 < x) :
    sizes.length ≤ sizes.sum := by
  induction sizes with
  | nil => simp
  | cons a tail ih =>
    have head := positive a (List.mem_cons_self ..)
    have rest := ih (fun x hx => positive x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons,List.sum_cons]
    omega

private theorem member_le_sum {sizes : List Nat} {x : Nat} (member : x ∈ sizes) : x ≤ sizes.sum := by
  induction sizes with
  | nil => simp at member
  | cons a tail ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp member with rfl | there
    · exact Nat.le_add_right ..
    · exact (ih there).trans (Nat.le_add_left ..)

private theorem small_tokens (cap cut : Nat) (sizes : List Nat)
    (small : ∀ x ∈ sizes, cut+x ≤ cap) : lobeTokens cap cut sizes = sizes.length := by
  induction sizes with
  | nil => rfl
  | cons a tail ih =>
    change tokens cap (cut+a) + lobeTokens cap cut tail = tail.length+1
    have one : tokens cap (cut+a) = 1 := by simp [tokens,small a (List.mem_cons_self ..)]
    rw [one,ih (fun x hx => small x (List.mem_cons_of_mem _ hx)),Nat.add_comm]

private theorem enough_for_another (cap cut x y : Nat) (within : cut ≤ cap)
    (pos : 0 < x) (large : cap < cut+y) :
    tokens cap (cut+x) + tokens cap (cut+y) + 1 ≤ tokens cap (cut+(x+y)) := by
  have grows : cap < cut+(x+y) := by omega
  have faces : ¬ cut+y ≤ cap := by omega
  have next : ¬ cut+(x+y) ≤ cap := by omega
  have b : 1 ≤ cut+y-cap := by omega
  have byB := Nat.mul_le_mul_left (cap+3) b
  simp only [Nat.mul_one] at byB
  by_cases small : cut+x ≤ cap
  · have plus : cut+(x+y)-cap = (cut+y-cap)+x := by omega
    have byX := Nat.mul_le_mul_left (cap+3) (show 1 ≤ x by omega)
    simp only [Nat.mul_one] at byX
    simp only [tokens,ite_eq_left small,ite_eq_right faces,ite_eq_right next,plus,Nat.mul_add]
    omega
  · have add : (cut+x-cap)+(cut+y-cap) ≤ cut+(x+y)-cap := by omega
    have byA := Nat.mul_le_mul_left (cap+3) (show 1 ≤ cut+x-cap by omega)
    have together := Nat.mul_le_mul_left (cap+3) add
    simp only [Nat.mul_add] at together
    simp only [Nat.mul_one] at byA
    simp only [tokens,ite_eq_right small,ite_eq_right faces,ite_eq_right next]
    omega

private theorem sum_tokens_le (cap cut : Nat) (within : cut ≤ cap) (sizes : List Nat)
    (positive : ∀ x ∈ sizes, 0 < x) (large : cap < cut+sizes.sum) :
    lobeTokens cap cut sizes + (if 2 ≤ sizes.length then 1 else 0) ≤ tokens cap (cut+sizes.sum) := by
  induction sizes with
  | nil => simp at large; omega
  | cons a tail ih =>
    have aPos := positive a (List.mem_cons_self ..)
    have tailPos (x : Nat) (hx : x ∈ tail) := positive x (List.mem_cons_of_mem _ hx)
    by_cases absent : tail = []
    · subst tail
      simp [lobeTokens]
    · have existsTail := List.length_pos_iff.mpr absent
      have many : 2 ≤ (a::tail).length := by simp only [List.length_cons]; omega
      have tailLen := length_le_sum tail tailPos
      simp only [List.sum_cons] at large
      change tokens cap (cut+a) + lobeTokens cap cut tail + (if 2 ≤ (a::tail).length then 1 else 0)
        ≤ tokens cap (cut+(a+tail.sum))
      rw [ite_eq_left many]
      by_cases largeTail : cap < cut+tail.sum
      · have tailBound := ih tailPos largeTail
        have dropExtra : lobeTokens cap cut tail ≤ tokens cap (cut+tail.sum) :=
          (Nat.le_add_right ..).trans tailBound
        exact (Nat.add_le_add_right (Nat.add_le_add_left dropExtra _) _).trans
          (enough_for_another cap cut a tail.sum within aPos largeTail)
      · have smallTail : lobeTokens cap cut tail = tail.length :=
          small_tokens cap cut tail (fun x hx => by have := member_le_sum hx; omega)
        rw [smallTail]
        have no : ¬ cut+(a+tail.sum) ≤ cap := by omega
        by_cases aBig : cut+a ≤ cap
        · have ratio : cap+2 ≤ (cap+2)*(cut+(a+tail.sum)-cap) := by
            have := Nat.mul_le_mul_left (cap+2) (show 1 ≤ cut+(a+tail.sum)-cap by omega)
            simpa only [Nat.mul_one] using this
          simp only [tokens,ite_eq_left aBig,ite_eq_right no]
          rw [show cap+3 = (cap+2)+1 by omega,Nat.add_mul,Nat.one_mul]
          omega
        · have split : cut+(a+tail.sum)-cap = (cut+a-cap)+tail.sum := by omega
          have extra : 2*tail.sum ≤ (cap+3)*tail.sum := Nat.mul_le_mul_right _ (by omega)
          have paid : 1 ≤ (cap+3)*(cut+a-cap) := by
            have := Nat.mul_le_mul_left (cap+3) (show 1 ≤ cut+a-cap by omega)
            simp only [Nat.mul_one] at this
            omega
          simp only [tokens,ite_eq_right aBig,ite_eq_right no,split,Nat.mul_add]
          omega

theorem split_tokens_lt (cap cut : Nat) (within : cut ≤ cap) (sizes : List Nat)
    (positive : ∀ x ∈ sizes, 0 < x) (large : cap < cut+sizes.sum) (multiple : 2 ≤ sizes.length) :
    ((sizes.map fun size => tokens cap (cut+size)).sum) < tokens cap (cut+sizes.sum) := by
  have bound := sum_tokens_le cap cut within sizes positive large
  rw [ite_eq_left multiple] at bound
  exact bound

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComplementSeparator
