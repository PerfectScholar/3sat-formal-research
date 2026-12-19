import ResidualNAEQuadraticCliqueParityQuotientRun

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.ParityQuotient.OddTriples

open Iteration (Feasible)

set_option maxHeartbeats 5400000

def copies (v : Nat) : List Nat := [3*v,3*v+1,3*v+2]

def allocation (r : Coupling) (v : Nat) : Int :=
  (if v = r.1.1 then (r.2.natAbs : Int) else 0) +
  (if v = r.1.2 then (r.2.natAbs : Int) else 0)

/-- One unit of strict slack beyond the sum of incident absolute weights. -/
def diagonalWeight (es : List Coupling) (v : Nat) : Int :=
  1 + (es.map (fun r => allocation r v)).sum

def charge (es : List Coupling) (ns : List Nat) : Int :=
  (ns.map (diagonalWeight es)).sum

def internal (es : List Coupling) (ns : List Nat) : List Coupling :=
  ns.flatMap fun v => uniform (copies v) (diagonalWeight es v)

def across (es : List Coupling) : List Coupling :=
  es.flatMap fun r => TwoClasses.crossing (copies r.1.1) (copies r.1.2) r.2

def expandCore (e : Energy) : Energy :=
  let ns := liveNames e.2
  (e.1 - charge e.2 ns, internal e.2 ns ++ across e.2)

def expand (e : Energy) : Energy := expandCore (Budget.normalize e)

def lowerAssignment (a : Nat → Bool) (v : Nat) : Bool := decide (0 ≤ total a (copies v))

def upperAssignment (a : Nat → Bool) (u : Nat) : Bool :=
  if u % 3 = 0 then a (u / 3) else u % 3 == 1

def intSpin (b : Bool) : Int := if b then 1 else -1

theorem cast_spin (b : Bool) : (intSpin b : ℚ) = spin b := by
  cases b <;> norm_num [intSpin,spin]

theorem copy_owner {v u : Nat} (h : u ∈ copies v) : u / 3 = v := by
  simp only [copies,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h | h | h <;> omega

theorem lifted_sum (a : Nat → Bool) (v : Nat) : total (upperAssignment a) (copies v) = intSpin (a v) := by
  have head : upperAssignment a (3*v) = a v := by
    have h : 3*v/3 = v := by omega
    have m : 3*v%3 = 0 := by omega
    simp [upperAssignment,h,m]
  have middle : upperAssignment a (3*v+1) = true := by
    have m : (3*v+1)%3 = 1 := by omega
    simp [upperAssignment,m]
  have last : upperAssignment a (3*v+2) = false := by
    have m : (3*v+2)%3 = 2 := by omega
    simp [upperAssignment,m]
  cases h : a v <;> norm_num [total,TwoClasses.centered,copies,intSpin,head,middle,last,h]

theorem projected_sum (a : Nat → Bool) (v : Nat) :
    intSpin (lowerAssignment a v) = trim (total a (copies v)) := by
  have odd : total a (copies v) % 2 ≠ 0 := by
    simp only [total,TwoClasses.centered,copies,List.length_cons,List.length_nil]
    omega
  by_cases h : 0 ≤ total a (copies v)
  · simp [intSpin,lowerAssignment,trim,odd,h,show ¬ total a (copies v) < 0 by omega]
  · simp [intSpin,lowerAssignment,trim,odd,h,show total a (copies v) < 0 by omega]

private theorem sum_add {α : Type} (xs : List α) (f g : α → Int) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    ring

private theorem sum_one {ns : List Nat} (nd : ns.Nodup) {v : Nat} (live : v ∈ ns) (k : Int) :
    (ns.map fun x => if x = v then k else 0).sum = k := by
  induction ns with
  | nil => simp at live
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    by_cases h : x = v
    · subst x
      have empty : (xs.map fun x => if x = v then k else 0) = xs.map (fun _ => (0 : Int)) := by
        apply List.map_congr_left
        intro x hx
        have ne : x ≠ v := fun e => fresh (e ▸ hx)
        simp [ne]
      simp [empty]
    · have ht : v ∈ xs := (List.mem_cons.mp live).resolve_left (Ne.symm h)
      simp [h,ih tail ht]

private theorem allocation_sum {ns : List Nat} (nd : ns.Nodup) (r : Coupling)
    (u : r.1.1 ∈ ns) (v : r.1.2 ∈ ns) (f : Nat → Int) :
    (ns.map fun x => allocation r x * f x).sum = (r.2.natAbs : Int) * (f r.1.1 + f r.1.2) := by
  have each : (ns.map fun x => allocation r x * f x) = ns.map (fun x =>
      (if x = r.1.1 then (r.2.natAbs : Int) * f r.1.1 else 0) +
      (if x = r.1.2 then (r.2.natAbs : Int) * f r.1.2 else 0)) := by
    apply List.map_congr_left
    intro x _
    by_cases a : x = r.1.1 <;> by_cases b : x = r.1.2 <;> simp_all [allocation,add_mul]
  rw [each,sum_add,sum_one nd u,sum_one nd v,mul_add]

private theorem diagonal_spend (es : List Coupling) (ns : List Nat) (f : Nat → Int)
    (nd : ns.Nodup) (live : ∀ r ∈ es, r.1.1 ∈ ns ∧ r.1.2 ∈ ns) :
    (ns.map fun v => diagonalWeight es v * f v).sum =
      (ns.map f).sum + (es.map fun r => (r.2.natAbs : Int)*(f r.1.1+f r.1.2)).sum := by
  induction es with
  | nil => simp [diagonalWeight]
  | cons r es ih =>
    have head := live r List.mem_cons_self
    have shift : (ns.map fun v => diagonalWeight (r::es) v * f v) =
        ns.map (fun v => (diagonalWeight es v * f v) + (allocation r v * f v)) := by
      apply List.map_congr_left
      intro v _
      simp only [diagonalWeight,List.map_cons,List.sum_cons]
      ring
    rw [shift,sum_add,ih (fun p hp => live p (List.mem_cons_of_mem r hp)),allocation_sum nd r head.1 head.2]
    simp only [List.map_cons,List.sum_cons]
    ring

def squareScore (es : List Coupling) (ns : List Nat) (s : Nat → Int) : Int :=
  (ns.map fun v => diagonalWeight es v * (s v)^2).sum

def edgeScore (es : List Coupling) (s : Nat → Int) : Int :=
  (es.map fun r => 2*r.2*s r.1.1*s r.1.2).sum

def score (es : List Coupling) (ns : List Nat) (s : Nat → Int) : Int :=
  squareScore es ns s + edgeScore es s

theorem score_trim (es : List Coupling) (ns : List Nat) (s : Nat → Int)
    (nd : ns.Nodup) (live : ∀ r ∈ es, r.1.1 ∈ ns ∧ r.1.2 ∈ ns) :
    score es ns (trim ∘ s) ≤ score es ns s := by
  have nonnegative (xs : List Nat) : 0 ≤ (xs.map (gap ∘ s)).sum := by
    induction xs with
    | nil => simp
    | cons v vs ih => exact add_nonneg (gap_nonneg (s v)) ih
  have sumGap := nonnegative ns
  have influence : edgeScore es (trim ∘ s) ≤ edgeScore es s +
      (es.map fun r => (r.2.natAbs : Int)*(gap (s r.1.1)+gap (s r.1.2))).sum := by
    clear live
    induction es with
    | nil => simp [edgeScore]
    | cons r rs ih =>
      simp only [edgeScore,List.map_cons,List.sum_cons,Function.comp_apply] at ih ⊢
      have h := cross_bound r.2 (s r.1.1) (s r.1.2)
      linarith only [h,ih]
  have spend := diagonal_spend es ns (gap ∘ s) nd live
  have squares : squareScore es ns s = squareScore es ns (trim ∘ s) +
      (ns.map fun v => diagonalWeight es v * gap (s v)).sum := by
    unfold squareScore
    rw [← sum_add]
    apply congrArg List.sum
    exact List.map_congr_left (fun v _ => by simp only [gap,Function.comp_apply]; ring)
  simp only [Function.comp_apply] at spend
  unfold score
  linarith only [sumGap,influence,spend,squares]

private theorem append_cost (a : Nat → Bool) (es rs : List Coupling) :
    energyCost a (es ++ rs) = energyCost a es + energyCost a rs := by
  simp [energyCost]

private theorem internal_cost (es : List Coupling) (ns : List Nat) (a : Nat → Bool) :
    2*energyCost a (internal es ns) + 3*(charge es ns : ℚ) =
      (squareScore es ns (fun v => total a (copies v)) : ℚ) := by
  induction ns with
  | nil => norm_num [internal,charge,squareScore,energyCost]
  | cons v vs ih =>
    have step := uniform_square a (copies v) (diagonalWeight es v)
    rw [← cast_total] at step
    change 2*energyCost a (uniform (copies v) (diagonalWeight es v)) =
      (diagonalWeight es v : ℚ)*((total a (copies v) : ℚ)^2-3) at step
    simp only [internal,List.flatMap_cons,append_cost,charge,squareScore,List.map_cons,List.sum_cons,
      Int.cast_add,Int.cast_mul,Int.cast_pow] at ih ⊢
    linear_combination ih + step

private theorem across_cost (es : List Coupling) (a : Nat → Bool) :
    2*energyCost a (across es) = (edgeScore es (fun v => total a (copies v)) : ℚ) := by
  induction es with
  | nil => norm_num [across,edgeScore,energyCost]
  | cons r rs ih =>
    have step := TwoClasses.crossing_cost a (copies r.1.1) (copies r.1.2) r.2
    rw [← cast_total,← cast_total] at step
    simp only [across,List.flatMap_cons,append_cost,edgeScore,List.map_cons,List.sum_cons,
      Int.cast_add,Int.cast_mul,Int.cast_ofNat] at ih ⊢
    linear_combination ih + 2*step

theorem expanded_score (e : Energy) (a : Nat → Bool) :
    2*energyCost a (expandCore e).2 + 3*(charge e.2 (liveNames e.2) : ℚ) =
      (score e.2 (liveNames e.2) (fun v => total a (copies v)) : ℚ) := by
  simp only [expandCore,append_cost,score,Int.cast_add]
  linear_combination internal_cost e.2 (liveNames e.2) a + across_cost e.2 a

private theorem square_spin (es : List Coupling) (ns : List Nat) (a : Nat → Bool) :
    squareScore es ns (intSpin ∘ a) = charge es ns := by
  have unit (b : Bool) : intSpin b ^ 2 = 1 := by cases b <;> decide
  simp [squareScore,charge,unit]

private theorem edge_spin (es : List Coupling) (a : Nat → Bool) :
    (edgeScore es (intSpin ∘ a) : ℚ) = 2*energyCost a es := by
  induction es with
  | nil => norm_num [edgeScore,energyCost]
  | cons r rs ih =>
    simp only [edgeScore,energyCost,List.map_cons,List.sum_cons,Int.cast_add,Int.cast_mul,
      Int.cast_ofNat,Function.comp_apply,cast_spin,couplingCost,product] at ih ⊢
    linear_combination ih

private theorem projection_eq (e : Energy) (a : Nat → Bool) :
    (score e.2 (liveNames e.2) (trim ∘ fun v => total a (copies v)) : ℚ) =
      (charge e.2 (liveNames e.2) : ℚ) + 2*energyCost (lowerAssignment a) e.2 := by
  have shape : (trim ∘ fun v => total a (copies v)) = intSpin ∘ lowerAssignment a :=
    funext (fun v => (projected_sum a v).symm)
  rw [shape,score,Int.cast_add,square_spin,edge_spin]

theorem upper_cost (e : Energy) (a : Nat → Bool) :
    energyCost (upperAssignment a) (expandCore e).2 =
      energyCost a e.2 - (charge e.2 (liveNames e.2) : ℚ) := by
  have read := expanded_score e (upperAssignment a)
  have shape : (fun v => total (upperAssignment a) (copies v)) = intSpin ∘ a :=
    funext (lifted_sum a)
  rw [shape,score,Int.cast_add,square_spin,edge_spin] at read
  linarith only [read]

theorem lower_cost (e : Energy) (a : Nat → Bool) :
    energyCost (lowerAssignment a) e.2 - (charge e.2 (liveNames e.2) : ℚ) ≤
      energyCost a (expandCore e).2 := by
  have leInt := score_trim e.2 (liveNames e.2) (fun v => total a (copies v)) (Iteration.live_nodup _)
    (fun r m => ⟨Iteration.live_hit.mpr ⟨r,m,Or.inl rfl⟩,Iteration.live_hit.mpr ⟨r,m,Or.inr rfl⟩⟩)
  have leRat : ((score e.2 (liveNames e.2) (trim ∘ fun v => total a (copies v)) : Int) : ℚ) ≤
      (score e.2 (liveNames e.2) (fun v => total a (copies v)) : ℚ) := by exact_mod_cast leInt
  rw [projection_eq,← expanded_score] at leRat
  linarith only [leRat]

theorem expand_core_exact (e : Energy) : Feasible (expandCore e) ↔ Feasible e := by
  constructor
  · rintro ⟨a,h⟩
    refine ⟨lowerAssignment a,?_⟩
    have le := lower_cost e a
    change energyCost a (expandCore e).2 ≤ ((e.1 - charge e.2 (liveNames e.2) : Int) : ℚ) at h
    push_cast at h
    exact le_trans (sub_le_iff_le_add.mp (le.trans h)) (by ring_nf; exact le_rfl)
  · rintro ⟨a,h⟩
    refine ⟨upperAssignment a,?_⟩
    change energyCost (upperAssignment a) (expandCore e).2 ≤
      ((e.1 - charge e.2 (liveNames e.2) : Int) : ℚ)
    rw [upper_cost,Int.cast_sub]
    exact sub_le_sub_right h _

theorem expand_exact (e : Energy) : Feasible (expand e) ↔ Feasible e :=
  (expand_core_exact _).trans (Budget.normalize_feasible e)

theorem expanded_size (e : Energy) : (expandCore e).2.length =
    3*(liveNames e.2).length + 9*e.2.length := by
  have inLen (ns : List Nat) : (internal e.2 ns).length = 3*ns.length := by
    induction ns with
    | nil => rfl
    | cons v vs ih =>
      simp only [internal,List.flatMap_cons,List.length_append] at ih ⊢
      change 3 + (internal e.2 vs).length = 3*(v::vs).length
      simp only [internal,ih,List.length_cons]
      omega
  have crossLen (es : List Coupling) : (across es).length = 9*es.length := by
    induction es with
    | nil => rfl
    | cons r rs ih =>
      simp only [across,List.flatMap_cons,List.length_append] at ih ⊢
      change 9+(across rs).length = 9*(r::rs).length
      simp only [across,ih,List.length_cons]
      omega
  simp only [expandCore,List.length_append,inLen,crossLen]

#print axioms score_trim
#print axioms lower_cost
#print axioms upper_cost
#print axioms expand_exact
#print axioms expanded_size

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.ParityQuotient.OddTriples
