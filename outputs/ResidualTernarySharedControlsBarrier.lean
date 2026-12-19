import ResidualTernarySharedControls

/-! One shared variable between two distinct triple supports does not justify a shared control. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared

open Cslib.Logic.PL

def atLiteral (t : Triple) (i : Coordinate) : Literal Nat :=
  if i = 0 then t.1 else if i = 1 then t.2.1 else t.2.2

def name (t : Triple) (i : Coordinate) : Nat := (atLiteral t i).1

structure LinearPositive (f : Input) : Prop where
  positive : ∀ r ∈ f, ∀ i, (atLiteral r.1 i).2 = true
  distinct : ∀ r ∈ f, Function.Injective (name r.1)
  intersection : ∀ r ∈ f, ∀ s ∈ f, r ≠ s → ∀ i j k l,
    name r.1 i = name s.1 k → name r.1 j = name s.1 l → i = j

private theorem read_value (a : Nat → Bool) (t : Triple) (i : Coordinate) :
    reads (value a t) i = (atLiteral t i).eval a := by
  fin_cases i <;> rfl

private theorem read_positive (a : Nat → Bool) (t : Triple) (i : Coordinate)
    (positive : (atLiteral t i).2 = true) : reads (value a t) i = a (name t i) := by
  rw [read_value]
  simp [Literal.eval,name,positive]

private theorem read_injective : Function.Injective reads := by
  intro p q h
  obtain ⟨x,y,z⟩ := p
  obtain ⟨u,v,w⟩ := q
  have a : x = u := congrFun h 0
  have b : y = v := congrFun h 1
  have c : z = w := congrFun h 2
  subst u v w
  rfl

private theorem lit_mem (t : Triple) (i : Coordinate) : atLiteral t i ∈ literals t := by
  fin_cases i <;> simp [atLiteral,literals]

private theorem force_true_bit (i : Coordinate) (b : Bool) :
    ∃ p : Point, force p false true = true ∧ reads p i = b := by
  revert i b
  decide +kernel

private theorem force_phase (twist phase : Bool) : ∃ p : Point, force p twist phase = true := by
  revert twist phase
  decide +kernel

private theorem force_twisted (p : Point) (twist : Bool) (h : force p false true = true) :
    force p twist (!twist) = true := by
  cases twist <;> exact h

private theorem force_satisfies (p : Point) (twist bit : Bool) (h : force p twist bit = true) :
    holdsSource p = true := by
  obtain ⟨v,hv⟩ := (allowed_exact _ _).mp ((Bool.and_eq_true_iff.mp h).1)
  exact reflects _ _ _ _ v hv

private theorem outside_two {f : Input} (linear : LinearPositive f) {r s t : Row}
    (hr : r ∈ f) (hs : s ∈ f) (ht : t ∈ f) (tr : t ≠ r) (ts : t ≠ s) :
    ∃ i, (∀ j, name r.1 j ≠ name t.1 i) ∧ (∀ j, name s.1 j ≠ name t.1 i) := by
  let inScope (row : Row) (i : Coordinate) := ∃ j, name row.1 j = name t.1 i
  have once (row) (used : row ∈ f) (other : t ≠ row) {i j : Coordinate}
      (different : i ≠ j) : ¬ (inScope row i ∧ inScope row j) := by
    rintro ⟨⟨k,hk⟩,l,hl⟩
    exact different (linear.intersection t ht row used other i j k l hk.symm hl.symm)
  by_contra no
  have covered (i) : inScope r i ∨ inScope s i := by
    by_cases lr : inScope r i
    · exact Or.inl lr
    by_cases sr : inScope s i
    · exact Or.inr sr
    exact (no ⟨i,fun j hj => lr ⟨j,hj⟩,fun j hj => sr ⟨j,hj⟩⟩).elim
  have ne01 : (0 : Coordinate) ≠ 1 := by decide
  have ne02 : (0 : Coordinate) ≠ 2 := by decide
  have ne12 : (1 : Coordinate) ≠ 2 := by decide
  have r01 := once r hr tr ne01
  have r02 := once r hr tr ne02
  have s01 := once s hs ts ne01
  have s02 := once s hs ts ne02
  rcases covered 0 with left | right
  · have one := (covered 1).resolve_left (fun h => r01 ⟨left,h⟩)
    have two := (covered 2).resolve_left (fun h => r02 ⟨left,h⟩)
    exact once s hs ts ne12 ⟨one,two⟩
  · have one := (covered 1).resolve_right (fun h => s01 ⟨right,h⟩)
    have two := (covered 2).resolve_right (fun h => s02 ⟨right,h⟩)
    exact once r hr tr ne12 ⟨one,two⟩

theorem linear_conflict {f : Input} (linear : LinearPositive f) {r s : Row}
    (hr : r ∈ f) (hs : s ∈ f) (different : r ≠ s) :
    ∃ a : Nat → Bool, (source f).eval a = true ∧
      force (value a r.1) r.2.2 s.2.2 = true ∧ force (value a s.1) s.2.2 (!s.2.2) = true := by
  classical
  obtain ⟨p,first⟩ := force_phase r.2.2 s.2.2
  have pick : ∃ q : Point, force q false true = true ∧
      ∀ i j, name r.1 i = name s.1 j → reads p i = reads q j := by
    by_cases overlap : ∃ i j, name r.1 i = name s.1 j
    · obtain ⟨i,j,eq⟩ := overlap
      obtain ⟨q,hq,bit⟩ := force_true_bit j (reads p i)
      refine ⟨q,hq,?_⟩
      intro k l same
      have kis := linear.intersection r hr s hs different k i l j same eq
      subst k
      have ljs := (linear.distinct s hs) (same.symm.trans eq)
      subst l
      exact bit.symm
    · obtain ⟨q,hq⟩ := force_phase false true
      exact ⟨q,hq,fun i j h => (overlap ⟨i,j,h⟩).elim⟩
  obtain ⟨q,second,agree⟩ := pick
  let a (v : Nat) : Bool :=
    if h : ∃ i, name r.1 i = v then reads p (Classical.choose h)
    else if h : ∃ i, name s.1 i = v then reads q (Classical.choose h) else true
  have onLeft (i : Coordinate) : a (name r.1 i) = reads p i := by
    have take : ∃ j, name r.1 j = name r.1 i := ⟨i,rfl⟩
    have index := (linear.distinct r hr) (Classical.choose_spec take)
    simp only [a,dite_eq_left take,index]
  have onRight (i : Coordinate) : a (name s.1 i) = reads q i := by
    by_cases useLeft : ∃ j, name r.1 j = name s.1 i
    · simp only [a,dite_eq_left useLeft]
      exact agree _ _ (Classical.choose_spec useLeft)
    · have take : ∃ j, name s.1 j = name s.1 i := ⟨i,rfl⟩
      have index := (linear.distinct s hs) (Classical.choose_spec take)
      simp only [a,dite_eq_right useLeft,dite_eq_left take,index]
  have leftValue : value a r.1 = p := by
    apply read_injective
    funext i
    exact (read_positive a r.1 i (linear.positive r hr i)).trans (onLeft i)
  have rightValue : value a s.1 = q := by
    apply read_injective
    funext i
    exact (read_positive a s.1 i (linear.positive s hs i)).trans (onRight i)
  refine ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_,leftValue ▸ first,rightValue ▸ force_twisted _ _ second⟩
  intro c hc
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hc
  by_cases tr : t = r
  · subst t
    rw [source_eval,leftValue]
    exact force_satisfies _ _ _ first
  by_cases ts : t = s
  · subst t
    rw [source_eval,rightValue]
    exact force_satisfies _ _ _ second
  obtain ⟨i,leftOutside,rightOutside⟩ := outside_two linear hr hs ht tr ts
  have noL : ¬ ∃ j, name r.1 j = name t.1 i := fun ⟨j,h⟩ => leftOutside j h
  have noR : ¬ ∃ j, name s.1 j = name t.1 i := fun ⟨j,h⟩ => rightOutside j h
  have sat : a (name t.1 i) = true := by simp only [a,dite_eq_right noL,dite_eq_right noR]
  exact (Clause.eval_eq_true_iff ..).mpr ⟨atLiteral t.1 i,lit_mem t.1 i,
    sat.trans (linear.positive t ht i).symm⟩

def PreservesAll (f : Input) : Prop :=
  ∀ a, (source f).eval a = true → ∃ control, (specialize f control).eval a = true

theorem linear_injective {f : Input} (linear : LinearPositive f) (exact' : PreservesAll f) :
    ∀ r ∈ f, ∀ s ∈ f, r.2.1 = s.2.1 → r = s := by
  intro r hr s hs same
  by_contra different
  obtain ⟨a,sat,left,right⟩ := linear_conflict linear hr hs different
  have compatible := ((projection f a).mp (exact' a sat)).2
  cases bit : s.2.2
  · rw [bit] at left right
    exact compatible r hr s hs same left (by rw [bit]; exact right)
  · rw [bit] at left right
    exact compatible s hs r hr same.symm (by rw [bit]; exact right) left

theorem linear_control_lower_bound {f : Input} (linear : LinearPositive f) (exact' : PreservesAll f)
    (k : Nat) (fits : ∀ r ∈ f, r.2.1 < k) : f.toFinset.card ≤ k := by
  let group (r : Row) := r.2.1
  have inj : Set.InjOn group (↑f.toFinset : Set Row) := by
    intro r hr s hs eq
    exact linear_injective linear exact' r (List.mem_toFinset.mp hr) s (List.mem_toFinset.mp hs) eq
  have range : f.toFinset.image group ⊆ Finset.range k := by
    intro i hi
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (fits r (List.mem_toFinset.mp hr))
  calc
    f.toFinset.card = (f.toFinset.image group).card := (Finset.card_image_of_injOn inj).symm
    _ ≤ (Finset.range k).card := Finset.card_le_card range
    _ = k := Finset.card_range k

def petal (group : Nat → Nat) (twist : Nat → Bool) (j : Nat) : Row :=
  (((0,true),(2*j+1,true),(2*j+2,true)),(group j,twist j))

def sunflower (n : Nat) (group : Nat → Nat) (twist : Nat → Bool) : Input :=
  (List.range n).map (petal group twist)

private theorem petal_injective (group : Nat → Nat) (twist : Nat → Bool) :
    Function.Injective (petal group twist) := by
  intro i j eq
  have h := congrArg (fun r : Row => r.1.2.1.1) eq
  change 2*i+1 = 2*j+1 at h
  omega

private theorem petal_intersection (group : Nat → Nat) (twist : Nat → Bool) {j k : Nat} (sep : j ≠ k)
    {u v : Coordinate} (eq : name (petal group twist j).1 u = name (petal group twist k).1 v) :
    u = 0 := by
  fin_cases u <;> fin_cases v <;> simp [name,atLiteral,petal] at eq ⊢ <;> omega

theorem sunflower_linear (n : Nat) (group : Nat → Nat) (twist : Nat → Bool) :
    LinearPositive (sunflower n group twist) := by
  constructor
  · intro r hr i
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hr
    fin_cases i <;> rfl
  · intro r hr i j eq
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hr
    fin_cases i <;> fin_cases j <;> simp [name,atLiteral,petal] at eq ⊢
  · intro r hr s hs distinct i j k l h₁ h₂
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hr
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hs
    have diff : u ≠ v := fun h => distinct (congrArg (petal group twist) h)
    exact (petal_intersection group twist diff h₁).trans (petal_intersection group twist diff h₂).symm

theorem sunflower_common_name (n : Nat) (group : Nat → Nat) (twist : Nat → Bool) :
    ∀ r ∈ sunflower n group twist, name r.1 0 = 0 := by
  intro r hr
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hr
  rfl

theorem sunflower_controls (n k : Nat) (group : Nat → Nat) (twist : Nat → Bool)
    (preserves : PreservesAll (sunflower n group twist)) (fits : ∀ j < n, group j < k) : n ≤ k := by
  have bound := linear_control_lower_bound (sunflower_linear n group twist) preserves k (by
    intro r hr
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hr
    exact fits j (List.mem_range.mp hj))
  have names : (sunflower n group twist).toFinset = (Finset.range n).image (petal group twist) := by
    ext r
    simp [sunflower,List.mem_map]
  rwa [names,Finset.card_image_of_injective _ (petal_injective group twist),Finset.card_range] at bound

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared
