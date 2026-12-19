import ResidualNAEQuadraticCliqueSymmetricPairTernaryBridge

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts

open TernaryProfile (Spin)

set_option maxHeartbeats 950000

abbrev Classes := List Key × List Key
abbrev Rates := (Int × Int) × (Int × Int × Int)
abbrev Model := Classes × Rates
abbrev Counts := Nat × Nat

def linear (c : Counts) : Int := (c.1 : Int) - (c.2 : Int)

def active (c : Counts) : Int := (c.1 : Int) + (c.2 : Int)

def diagonal (m : Model) (p : Key) : Int :=
  if m.1.1.contains p then m.2.1.1 else m.2.1.2

def interaction (m : Model) (p q : Key) : Int :=
  if m.1.1.contains p then
    if m.1.1.contains q then m.2.2.1 else m.2.2.2.2
  else
    if m.1.1.contains q then m.2.2.2.2 else m.2.2.2.1

def score (m : Model) (a b : Counts) : Int :=
  (m.2.1.1-m.2.2.1)*active a + m.2.2.1*(linear a)^2 +
  (m.2.1.2-m.2.2.2.1)*active b + m.2.2.2.1*(linear b)^2 +
  2*m.2.2.2.2*linear a*linear b

def counts (xs : List Spin) : Counts := (xs.countP (· == 1),xs.countP (· == 2))

theorem counts_fit (xs : List Spin) : (counts xs).1+(counts xs).2 ≤ xs.length := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    fin_cases x <;> simp [counts] at ih ⊢ <;> omega

theorem spin_sum (xs : List Spin) : (xs.map TernaryProfile.signed).sum = linear (counts xs) := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    change TernaryProfile.signed x + (xs.map TernaryProfile.signed).sum = _
    rw [ih]
    fin_cases x <;> norm_num [counts,linear,TernaryProfile.signed,Nat.cast_add] <;> omega

theorem spin_square_sum (xs : List Spin) : (xs.map fun x => (TernaryProfile.signed x)^2).sum = active (counts xs) := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    change (TernaryProfile.signed x)^2 + (xs.map fun x => (TernaryProfile.signed x)^2).sum = _
    rw [ih]
    fin_cases x <;> norm_num [counts,active,TernaryProfile.signed,Nat.cast_add] <;> omega

private theorem sum_scale {α : Type} (f : α → Int) (c : Int) (xs : List α) :
    (xs.map fun x => c*f x).sum = c*(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,mul_add]

def pairSum {α : Type} (f : α → α → Int) (xs : List α) : Int :=
  ((pairs xs).map fun p => f p.1 p.2).sum

@[simp] private theorem pair_sum_nil {α : Type} (f : α → α → Int) : pairSum f [] = 0 := by
  simp [pairSum,pairs,tails]

private theorem pair_sum_cons {α : Type} (f : α → α → Int) (x : α) (xs : List α) :
    pairSum f (x::xs) = (xs.map (f x)).sum + pairSum f xs := by
  simp only [pairSum,pairs_cons,List.map_append,List.sum_append,List.map_map,Function.comp_def]

theorem pair_sum_perm {α : Type} {xs ys : List α} (perm : xs.Perm ys) (f : α → α → Int)
    (symm : ∀ x y, f x y = f y x) : pairSum f xs = pairSum f ys := by
  induction perm with
  | nil => rfl
  | cons x same ih => rw [pair_sum_cons,pair_sum_cons,(same.map _).sum_eq,ih]
  | swap x y xs => simp only [pair_sum_cons,List.map_cons,List.sum_cons,symm x y]; ring
  | trans x y a b => exact a.trans b

private theorem pair_sum_append {α : Type} (f : α → α → Int) (xs ys : List α) :
    pairSum f (xs++ys) = pairSum f xs + pairSum f ys +
      (xs.map (fun x => (ys.map (f x)).sum)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append,pair_sum_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]
    ring

theorem pair_square_int {α : Type} (z : α → Int) (xs : List α) :
    2*pairSum (fun x y => z x*z y) xs + (xs.map fun x => (z x)^2).sum =
      ((xs.map z).sum)^2 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [pair_sum_cons,sum_scale,List.map_cons,List.sum_cons]
    linear_combination ih

private theorem uniform_pairs {α : Type} (fs gs : α → α → Int) (xs : List α)
    (same : ∀ p ∈ pairs xs, fs p.1 p.2 = gs p.1 p.2) : pairSum fs xs = pairSum gs xs := by
  exact congrArg List.sum (List.map_congr_left same)

private theorem pair_rate_symm (m : Model) (p q : Key) :
    interaction m p q = interaction m q p := by
  unfold interaction
  cases m.1.1.contains p <;> cases m.1.1.contains q <;> rfl

private theorem uniform_inner (xs : List Key) (z : Key → Int) (b : Int) :
    pairSum (fun x y => 2*b*z x*z y) xs =
      b*(((xs.map z).sum)^2-(xs.map fun x => (z x)^2).sum) := by
  have eq : pairSum (fun x y => 2*b*z x*z y) xs = (2*b)*pairSum (fun x y => z x*z y) xs := by
    unfold pairSum
    simpa only [mul_assoc] using sum_scale (fun (p : Key × Key) => z p.1*z p.2) (2*b) (pairs xs)
  rw [eq]
  linear_combination b * pair_square_int z xs

theorem model_score (m : Model) (z : Key → Spin) (apart : m.1.1.Disjoint m.1.2) :
    (((m.1.1++m.1.2).map fun p => diagonal m p*(TernaryProfile.signed (z p))^2).sum) +
      pairSum (fun p q => 2*interaction m p q*TernaryProfile.signed (z p)*TernaryProfile.signed (z q)) (m.1.1++m.1.2) =
    score m (counts (m.1.1.map z)) (counts (m.1.2.map z)) := by
  let g : Key → Int := TernaryProfile.signed ∘ z
  have no (p : Key) (h : p ∈ m.1.2) : p ∉ m.1.1 :=
    fun a => List.disjoint_left.mp apart a h
  have leftDiag : (m.1.1.map fun p => diagonal m p*(g p)^2).sum =
      m.2.1.1*(m.1.1.map fun p => (g p)^2).sum := by
    rw [← sum_scale]
    exact congrArg List.sum (List.map_congr_left (fun p hp => by simp [diagonal,hp]))
  have rightDiag : (m.1.2.map fun p => diagonal m p*(g p)^2).sum =
      m.2.1.2*(m.1.2.map fun p => (g p)^2).sum := by
    rw [← sum_scale]
    exact congrArg List.sum (List.map_congr_left (fun p hp => by simp [diagonal,no p hp]))
  let f (p q : Key) := 2*interaction m p q*g p*g q
  have leftPair : pairSum f m.1.1 =
      m.2.2.1*(((m.1.1.map g).sum)^2-(m.1.1.map fun p => (g p)^2).sum) := by
    rw [← uniform_inner]
    apply uniform_pairs
    intro pq hp
    obtain ⟨p,q⟩ := pair_members hp
    simp [f,interaction,p,q]
  have rightPair : pairSum f m.1.2 =
      m.2.2.2.1*(((m.1.2.map g).sum)^2-(m.1.2.map fun p => (g p)^2).sum) := by
    rw [← uniform_inner]
    apply uniform_pairs
    intro pq hp
    obtain ⟨p,q⟩ := pair_members hp
    simp [f,interaction,no _ p,no _ q]
  have cross : (m.1.1.map fun p => (m.1.2.map (f p)).sum).sum =
      2*m.2.2.2.2*(m.1.1.map g).sum*(m.1.2.map g).sum := by
    have each (p : Key) (hp : p ∈ m.1.1) :
        (m.1.2.map (f p)).sum = (2*m.2.2.2.2*g p)*(m.1.2.map g).sum := by
      rw [← sum_scale]
      exact congrArg List.sum (List.map_congr_left (fun q hq => by simp [f,interaction,hp,no q hq]))
    rw [show (m.1.1.map fun p => (m.1.2.map (f p)).sum) =
      m.1.1.map (fun p => (2*m.2.2.2.2*g p)*(m.1.2.map g).sum) from List.map_congr_left each]
    calc
      _ = (m.1.1.map fun p => (2*m.2.2.2.2*(m.1.2.map g).sum)*g p).sum :=
        congrArg List.sum (List.map_congr_left (fun _ _ => by ring))
      _ = _ := by rw [sum_scale]; ring
  have sum (ys : List Key) : (ys.map g).sum = linear (counts (ys.map z)) := by
    simpa only [List.map_map,g] using spin_sum (ys.map z)
  have squares (ys : List Key) : (ys.map fun p => (g p)^2).sum = active (counts (ys.map z)) := by
    simpa only [List.map_map,Function.comp_def,g] using spin_square_sum (ys.map z)
  change (((m.1.1++m.1.2).map fun p => diagonal m p*(g p)^2).sum) + pairSum f _ = _
  rw [List.map_append,List.sum_append,leftDiag,rightDiag,pair_sum_append,leftPair,rightPair,cross,
    sum,sum,squares,squares]
  unfold score
  ring

theorem quadratic_score {m : Model} {ps : List Key}
    (perm : ps.Perm (m.1.1++m.1.2)) (apart : m.1.1.Disjoint m.1.2) (z : Key → Spin) :
    (ps.map fun p => diagonal m p*(TernaryProfile.signed (z p))^2).sum +
      pairSum (fun p q => 2*interaction m p q*TernaryProfile.signed (z p)*TernaryProfile.signed (z q)) ps =
    score m (counts (m.1.1.map z)) (counts (m.1.2.map z)) := by
  rw [(perm.map _).sum_eq,
    pair_sum_perm perm _ (fun p q => by rw [pair_rate_symm m p q]; ring)]
  exact model_score m z apart

#print axioms pair_sum_perm
#print axioms pair_square_int
#print axioms model_score
#print axioms quadratic_score

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts
