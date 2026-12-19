import ResidualScopeQuadraticMomentPatches

/-! Multiplication by a guard characterizes the affine hull after filtering rows. -/
namespace CanonicalResidual.NAE.QuadraticMoments

def weighted {A : Type} (f : A → Bool) (xs : List A) : Bool := (xs.map f).sum

private theorem weighted_partition {A : Type} (f g : A → Bool) (xs : List A) :
    weighted f (xs.filter g) + weighted f (xs.filter (fun a => !(g a))) = weighted f xs := by
  induction xs with
  | nil => rfl
  | cons a tail ih =>
    cases flag : g a
    · simp only [List.filter_cons,flag,Bool.false_eq_true,ite_false,Bool.not_false,ite_true,weighted,
        List.map_cons,List.sum_cons] at ih ⊢
      rw [← add_left_comm,ih]
    · simp only [List.filter_cons,flag,ite_true,Bool.not_true,Bool.false_eq_true,ite_false,weighted,
        List.map_cons,List.sum_cons] at ih ⊢
      rw [add_assoc,ih]

theorem weighted_filter {A : Type} (f g : A → Bool) (xs : List A) :
    weighted f (xs.filter g) = weighted (fun a => g a && f a) xs := by
  induction xs with
  | nil => rfl
  | cons a tail ih =>
    cases flag : g a
    · simp only [weighted,List.filter_cons,flag,Bool.false_eq_true,ite_false,List.map_cons,List.sum_cons,
        Bool.false_and] at ih ⊢
      rw [ih,← Bool.zero_eq_false,zero_add]
    · simp only [weighted,List.filter_cons,flag,ite_true,List.map_cons,List.sum_cons,Bool.true_and] at ih ⊢
      rw [ih]

private theorem weighted_false {A : Type} (xs : List A) : weighted (fun _ => false) xs = false := by
  induction xs with
  | nil => rfl
  | cons a tail ih =>
    change false + weighted (fun _ => false) tail = false
    rw [ih]
    rfl

theorem weighted_side {A : Type} (f g : A → Bool) (xs : List A) (b v : Bool)
    (whole : weighted f xs = v) (marked : weighted (fun a => g a && f a) xs = (b && v)) :
    weighted f (xs.filter (fun a => g a == b)) = v := by
  have inside := (weighted_filter f g xs).trans marked
  cases b
  · have split := weighted_partition f g xs
    simp only [Bool.false_and] at inside
    rw [inside,← Bool.zero_eq_false,zero_add,whole] at split
    have match_ : (fun a => g a == false) = (fun a => !g a) := by
      funext a; cases g a <;> rfl
    simpa only [match_] using split
  · have match_ : (fun a => g a == true) = g := by funext a; cases g a <;> rfl
    simpa only [match_,Bool.true_and] using inside

/-- The observations of a guarded subrelation are exactly restrictions of the mixed observations. -/
theorem guarded_hull_exact {A C : Type} (R : A → Prop) (g : A → Bool) (b : Bool)
    (f : C → A → Bool) (μ : C → Bool) :
    (∃ xs : List A, weighted (fun _ => true) xs = true ∧
      (∀ a ∈ xs, R a) ∧ weighted g xs = b ∧
      ∀ i, weighted (f i) xs = μ i ∧ weighted (fun a => g a && f i a) xs = (b && μ i)) ↔
    (∃ xs : List A, weighted (fun _ => true) xs = true ∧
      (∀ a ∈ xs, R a ∧ g a = b) ∧ ∀ i, weighted (f i) xs = μ i) := by
  constructor
  · rintro ⟨xs,odd,good,guard,reads⟩
    refine ⟨xs.filter (fun a => g a == b),?_,?_,?_⟩
    · apply weighted_side (fun _ => true) g xs b true odd
      simpa only [Bool.and_true] using guard
    · intro a ha
      obtain ⟨in_,marked⟩ := List.mem_filter.mp ha
      exact ⟨good a in_,beq_iff_eq.mp marked⟩
    · intro i
      exact weighted_side (f i) g xs b (μ i) (reads i).1 (reads i).2
  · rintro ⟨xs,odd,good,reads⟩
    have fold (h : A → Bool) : weighted (fun a => g a && h a) xs = (b && weighted h xs) := by
      have equal : (xs.map (fun a => g a && h a)) = xs.map (fun a => b && h a) :=
        List.map_congr_left (fun a ha => by rw [(good a ha).2])
      calc
        _ = weighted (fun a => b && h a) xs := congrArg List.sum equal
        _ = _ := by
          cases b
          · exact weighted_false xs
          · simp only [Bool.true_and]
    refine ⟨xs,odd,fun a ha => (good a ha).1,?_,?_⟩
    · simpa only [Bool.and_true,odd] using fold (fun _ => true)
    · intro i
      exact ⟨reads i,by rw [fold,reads i]⟩

theorem quadratic_slice_from_cubic (R : Point → Prop) (p : Nat) (b : Bool) (m : Nat → Bool) :
    (∃ ws : Points, charge ws = true ∧ (∀ a ∈ ws, R a) ∧ weighted (fun a => a p) ws = b ∧
      ∀ q : Coord, moment ws q = m (pair q.1 q.2) ∧
        weighted (fun a => a p && (a q.1 && a q.2)) ws = (b && m (pair q.1 q.2))) ↔
    (∃ ws : Points, charge ws = true ∧ (∀ a ∈ ws, R a ∧ a p = b) ∧
      ∀ q : Coord, moment ws q = m (pair q.1 q.2)) :=
  guarded_hull_exact R (fun a => a p) b (fun (q : Coord) (a : Point) => a q.1 && a q.2)
    (fun q : Coord => m (pair q.1 q.2))

end CanonicalResidual.NAE.QuadraticMoments
