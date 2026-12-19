import ResidualNAEQuadraticCliqueSymmetricPairModel

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation

open Cslib.Complexity
open Iteration (Feasible)

set_option maxHeartbeats 2800000

def valueVertex (i : Nat) : Nat := 3*i+1
def plusVertex (i : Nat) : Nat := 3*i+2
def minusVertex (i : Nat) : Nat := 3*i+3

def items (xs : List Nat) : List VertexWeight := indexed (0::0::xs)

def Ternary (s : Nat → Int) : Prop := ∀ i, s i = -1 ∨ s i = 0 ∨ s i = 1

def localCost (r x y z : Int) : Int := 2*(y^2+z^2-(r+x)*y-(r-x)*z)

def signedSum (ws : List VertexWeight) (s : Nat → Int) : Int :=
  (ws.map (fun p => (p.2 : Int)*s (valueVertex p.1))).sum

def localCosts (ws : List VertexWeight) (s : Nat → Int) : Int :=
  (ws.map (fun p => s (valueVertex p.1)^2 +
    localCost (s 0) (s (valueVertex p.1)) (s (plusVertex p.1)) (s (minusVertex p.1)))).sum

def activeCount (ws : List VertexWeight) (s : Nat → Int) : Int :=
  (ws.map (fun p => s (valueVertex p.1)^2)).sum

def cost (ws : List VertexWeight) (s : Nat → Int) : Int :=
  (signedSum ws s)^2 + ((ws.length : Int)-1)*(s 0)^2 + localCosts ws s

theorem local_bound {s : Nat → Int} (ternary : Ternary s) (i : Nat) :
    -2*(s 0)^2*(s (valueVertex i))^2 ≤
      localCost (s 0) (s (valueVertex i)) (s (plusVertex i)) (s (minusVertex i)) := by
  rcases ternary 0 with r | r | r <;>
    rcases ternary (valueVertex i) with x | x | x <;>
    rcases ternary (plusVertex i) with y | y | y <;>
    rcases ternary (minusVertex i) with z | z | z <;>
    norm_num [r,x,y,z,localCost]

theorem count_le (ws : List VertexWeight) {s : Nat → Int} (ternary : Ternary s) :
    activeCount ws s ≤ ws.length := by
  induction ws with
  | nil => simp [activeCount]
  | cons p tail ih =>
    have h : s (valueVertex p.1)^2 ≤ 1 := by
      rcases ternary (valueVertex p.1) with v | v | v <;> norm_num [v]
    change s (valueVertex p.1)^2 + activeCount tail s ≤ ((p :: tail).length : Int)
    simp only [List.length_cons,Int.natCast_succ]
    omega

theorem count_lt {ws : List VertexWeight} {s : Nat → Int} (ternary : Ternary s)
    {p : VertexWeight} (hp : p ∈ ws) (zero : s (valueVertex p.1) = 0) :
    activeCount ws s < ws.length := by
  induction ws with
  | nil => simp at hp
  | cons q tail ih =>
    change s (valueVertex q.1)^2 + activeCount tail s < ((q :: tail).length : Int)
    simp only [List.length_cons,Int.natCast_succ]
    rcases List.mem_cons.mp hp with rfl | use
    · have high := count_le tail ternary
      simp only [zero,zero_pow (by decide : (2 : Nat) ≠ 0),zero_add]
      omega
    · have h : s (valueVertex q.1)^2 ≤ 1 := by
        rcases ternary (valueVertex q.1) with v | v | v <;> norm_num [v]
      have low := ih use
      omega

theorem costs_bound (ws : List VertexWeight) {s : Nat → Int} (ternary : Ternary s)
    (r : (s 0)^2 = 0 ∨ (s 0)^2 = 1) :
    (if (s 0)^2 = 0 then activeCount ws s else -activeCount ws s) ≤ localCosts ws s := by
  rcases r with r | r
  · simp only [r,ite_true]
    induction ws with
    | nil => simp [activeCount,localCosts]
    | cons p tail ih =>
      have low := local_bound ternary p.1
      rw [r] at low
      change s (valueVertex p.1)^2 + activeCount tail s ≤
        s (valueVertex p.1)^2 + _ + localCosts tail s
      omega
  · simp only [r,Int.one_ne_zero,ite_false]
    induction ws with
    | nil => simp [activeCount,localCosts]
    | cons p tail ih =>
      have low := local_bound ternary p.1
      rw [r,mul_one] at low
      change -(s (valueVertex p.1)^2 + activeCount tail s) ≤
        s (valueVertex p.1)^2 + _ + localCosts tail s
      omega

theorem negative_forces_balance {ws : List VertexWeight} {s : Nat → Int} (ternary : Ternary s)
    (neg : cost ws s < 0) : signedSum ws s = 0 ∧ ∀ p ∈ ws, s (valueVertex p.1) ≠ 0 := by
  have r : (s 0)^2 = 0 ∨ (s 0)^2 = 1 := by
    rcases ternary 0 with h | h | h <;> norm_num [h]
  have budget := costs_bound ws ternary r
  have square := sq_nonneg (signedSum ws s)
  unfold cost at neg
  have on : (s 0)^2 = 1 := by
    rcases r with off | on
    · simp only [off,mul_zero,add_zero] at neg
      simp only [off,ite_true] at budget
      have nz : 0 ≤ activeCount ws s :=
        List.sum_nonneg (fun v hv => by
          obtain ⟨p,_,rfl⟩ := List.mem_map.mp hv
          exact sq_nonneg _)
      omega
    · exact on
  simp only [on,Int.one_ne_zero,ite_false] at budget
  simp only [on,mul_one] at neg
  have upper := count_le ws ternary
  have sqzero : (signedSum ws s)^2 = 0 := by omega
  rw [pow_two] at sqzero
  refine ⟨(mul_eq_zero.mp sqzero).elim id id,?_⟩
  intro p hp zero
  have small := count_lt ternary hp zero
  omega

private theorem signed_zero_partition (xs : List Nat) :
    (∃ a : Nat → Bool, signed a (indexed xs) = 0) ↔ xs ∈ Partition := by
  rw [← partition_energy_iff]
  constructor
  · rintro ⟨a,ha⟩
    have eq := weighted_square a (indexed xs)
    rw [ha] at eq
    refine ⟨a,?_⟩
    change energyCost a (weightedRows (indexed xs)) ≤ ((-(diagonal (indexed xs) : Int)) : ℚ)
    push_cast
    linarith
  · rintro ⟨a,ha⟩
    have eq := weighted_square a (indexed xs)
    change energyCost a (weightedRows (indexed xs)) ≤ ((-(diagonal (indexed xs) : Int)) : ℚ) at ha
    push_cast at ha
    exact ⟨a,by nlinarith only [sq_nonneg (signed a (indexed xs)),eq,ha]⟩

theorem zero_cons_partition (xs : List Nat) : 0 :: xs ∈ Partition ↔ xs ∈ Partition := by
  simp only [mem_Partition_iff_sublist,List.sum_cons,Nat.zero_add]
  constructor
  · rintro ⟨ys,sub,eq⟩
    rcases List.sublist_cons_iff.mp sub with inner | ⟨tail,shape,inner⟩
    · exact ⟨ys,inner,eq⟩
    · subst ys
      exact ⟨tail,inner,by simpa using eq⟩
  · rintro ⟨ys,sub,eq⟩
    exact ⟨ys,sub.cons 0,eq⟩

private theorem signed_read (ws : List VertexWeight) (s : Nat → Int) (a : Nat → Bool)
    (h : ∀ p ∈ ws, s (valueVertex p.1) = integerSpin (a p.1)) :
    (signedSum ws s : ℚ) = signed a ws := by
  simp only [signedSum,signed,Int.cast_list_sum,List.map_map,Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  rw [h p hp,Int.cast_mul]
  cases a p.1 <;> simp [integerSpin,spin]

def witness (a : Nat → Bool) (v : Nat) : Int :=
  if v = 0 then 1 else
    let bit := a ((v-1)/3)
    if v % 3 = 1 then integerSpin bit
    else if v % 3 = 2 then (if bit then 1 else 0)
    else (if bit then 0 else 1)

theorem witness_ternary (a : Nat → Bool) : Ternary (witness a) := by
  intro v
  unfold witness
  split
  · exact .inr (.inr rfl)
  · dsimp only
    split
    · cases a ((v-1)/3) <;> simp [integerSpin]
    · split <;> cases a ((v-1)/3) <;> simp

theorem sample (a : Nat → Bool) (i : Nat) :
    witness a (valueVertex i) = integerSpin (a i) ∧
    witness a (plusVertex i) = (if a i then 1 else 0) ∧
    witness a (minusVertex i) = (if a i then 0 else 1) := by
  have value := show valueVertex i ≠ 0 ∧ (valueVertex i-1)/3 = i ∧ valueVertex i % 3 = 1 by
    unfold valueVertex
    omega
  have plus := show plusVertex i ≠ 0 ∧ (plusVertex i-1)/3 = i ∧ plusVertex i % 3 = 2 by
    unfold plusVertex
    omega
  have minus := show minusVertex i ≠ 0 ∧ (minusVertex i-1)/3 = i ∧ minusVertex i % 3 = 0 by
    unfold minusVertex
    omega
  simp [witness,value.1,value.2.1,value.2.2,plus.1,plus.2.1,plus.2.2,minus.1,minus.2.1,minus.2.2]

theorem witness_local_costs (ws : List VertexWeight) (a : Nat → Bool) :
    localCosts ws (witness a) = -(ws.length : Int) := by
  let s := witness a
  have atZero : s 0 = 1 := rfl
  have perItem (p : VertexWeight) : s (valueVertex p.1)^2 +
      localCost (s 0) (s (valueVertex p.1)) (s (plusVertex p.1)) (s (minusVertex p.1)) = -1 := by
    obtain ⟨x,y,z⟩ := sample a p.1
    change s (valueVertex p.1) = _ at x
    change s (plusVertex p.1) = _ at y
    change s (minusVertex p.1) = _ at z
    rw [atZero,x,y,z]
    cases a p.1 <;> norm_num [integerSpin,localCost]
  unfold localCosts
  rw [show ws.map _ = ws.map (fun _ => (-1 : Int)) from List.map_congr_left (fun p _ => perItem p)]
  simp

private theorem witness_cost (ws : List VertexWeight) (a : Nat → Bool)
    (zero : signed a ws = 0) : cost ws (witness a) = -1 := by
  have read := signed_read ws (witness a) a (fun p _ => (sample a p.1).1)
  rw [zero] at read
  have h₀ : signedSum ws (witness a) = 0 := by exact_mod_cast read
  have atZero : witness a 0 = 1 := rfl
  change (signedSum ws (witness a))^2 + ((ws.length : Int)-1)*(witness a 0)^2 + localCosts ws (witness a) = -1
  simp [h₀,atZero,witness_local_costs]
  ring

theorem negative_cost_iff_partition (xs : List Nat) :
    (∃ s, Ternary s ∧ cost (items xs) s < 0) ↔ xs ∈ Partition := by
  rw [← zero_cons_partition xs,← zero_cons_partition (0::xs),← signed_zero_partition]
  constructor
  · rintro ⟨s,ternary,neg⟩
    obtain ⟨sumZero,active⟩ := negative_forces_balance ternary neg
    let a := fun i => s (valueVertex i) == 1
    have eq (p : VertexWeight) (hp : p ∈ items xs) :
        s (valueVertex p.1) = integerSpin (a p.1) := by
      rcases ternary (valueVertex p.1) with h | h | h
      · simp [a,h,integerSpin]
      · exact (active p hp h).elim
      · simp [a,h,integerSpin]
    have read := signed_read (items xs) s a eq
    rw [sumZero] at read
    refine ⟨a,?_⟩
    change signed a (items xs) = 0
    exact read.symm
  · rintro ⟨a,zero⟩
    exact ⟨witness a,witness_ternary a,by rw [witness_cost (items xs) a zero]; decide⟩

#print axioms local_bound
#print axioms negative_forces_balance
#print axioms negative_cost_iff_partition
#print axioms zero_cons_partition

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation
