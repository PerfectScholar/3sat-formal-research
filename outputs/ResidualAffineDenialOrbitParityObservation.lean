
import ResidualAffineClauseVolume

/-! Complementing one unobserved coordinate transports all observations between
opposite terminal parities, including signed joint observations of denials. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.ParityObservation

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineClauseVolume (Bits worlds extend mem_worlds)

set_option maxRecDepth 14500
set_option maxHeartbeats 2400000
attribute [local simp] Bool.zero_eq_false

def data (i : Nat) : Nat := 2*i

def accum (i : Nat) : Nat := 2*i+1

def guardL (n : Nat) : Nat := data (n+1)

def guardR (n : Nat) : Nat := data (n+2)

def start : Eqn := ⟨[accum 0],false⟩

def gate (i : Nat) : Eqn := ⟨[accum (i+1),accum i,data i],false⟩

def terminal (n : Nat) (b : Bool) : Eqn := ⟨[accum n],b⟩

def board (n : Nat) (b : Bool) : Equations :=
  start :: ((List.range n).map gate ++ [terminal n b])

def prefixParity (a : Nat → Bool) (i : Nat) : Bool :=
  ((List.range i).map a).sum

theorem prefix_succ (a : Nat → Bool) (i : Nat) :
    prefixParity a (i+1) = prefixParity a i + a i := by
  simp [prefixParity,List.range_succ]

theorem board_exact (n : Nat) (b : Bool) (a : Assignment) :
    (board n b).Holds a ↔ a (accum 0) = false ∧
      (∀ i < n, a (accum (i+1)) = a (accum i) + a (data i)) ∧
      a (accum n) = b := by
  have solveGate (r s t : Bool) : r+(s+t) = false ↔ r = s+t := by
    cases r <;> cases s <;> cases t <;> decide
  simp only [board,AffineSystem.Holds,List.forall_mem_cons,List.forall_mem_append,
    List.forall_mem_map,List.mem_range]
  have lastBit (r : Bool) : r + false = r := by cases r <;> rfl
  simp [start,gate,terminal,AffineEquation.Holds,lastBit,solveGate]

theorem terminal_value {n : Nat} {b : Bool} {a : Assignment}
    (ok : (board n b).Holds a) : prefixParity (a ∘ data) n = b := by
  obtain ⟨ini,step,last⟩ := (board_exact n b a).mp ok
  have invariant : ∀ i ≤ n, a (accum i) = prefixParity (a ∘ data) i := by
    intro i hi
    induction i with
    | zero => simpa [prefixParity] using ini
    | succ i ih =>
      rw [step i (by omega),ih (by omega),prefix_succ]
      rfl
  rw [← invariant n le_rfl,last]

def lift (a : Nat → Bool) : Assignment := fun v =>
  if v % 2 = 0 then a (v/2) else prefixParity a (v/2)

@[simp] theorem lift_data (a : Nat → Bool) (i : Nat) : lift a (data i) = a i := by
  have even : (2*i) % 2 = 0 := by omega
  have half : (2*i) / 2 = i := by omega
  simp [lift,data,even,half]

@[simp] theorem lift_accum (a : Nat → Bool) (i : Nat) : lift a (accum i) = prefixParity a i := by
  have half : (2*i+1) / 2 = i := by omega
  simp [lift,accum,half]

theorem lift_holds (a : Nat → Bool) (n : Nat) :
    (board n (prefixParity a n)).Holds (lift a) := by
  rw [board_exact]
  simp [prefixParity,List.range_succ]

def direction (n k : Nat) : Assignment := fun v =>
  if v % 2 = 0 then v/2 == k else decide (k < v/2 ∧ v/2 ≤ n)

@[simp] theorem direction_data (n k i : Nat) : direction n k (data i) = (i == k) := by
  have even : (2*i) % 2 = 0 := by omega
  have half : (2*i) / 2 = i := by omega
  simp [direction,data,even,half]

@[simp] theorem direction_accum (n k i : Nat) :
    direction n k (accum i) = decide (k < i ∧ i ≤ n) := by
  have half : (2*i+1) / 2 = i := by omega
  simp [direction,accum,half]

theorem direction_gate {n k i : Nat} (hi : i < n) :
    direction n k (accum (i+1)) = direction n k (accum i) + direction n k (data i) := by
  rw [direction_accum,direction_accum,direction_data]
  have hi0 : i ≤ n := by omega
  have hi1 : i+1 ≤ n := by omega
  rcases lt_trichotomy i k with before | rfl | after
  · have nk0 : ¬ k < i := by omega
    have nk1 : ¬ k < i+1 := by omega
    simp [hi0,hi1,nk0,nk1,ne_of_lt before]
  · simp [hi0,hi1]
  · have hk : k < i+1 := by omega
    simp [hi0,hi1,after,hk,ne_of_gt after]

def translate (n k : Nat) (a : Assignment) : Assignment :=
  fun v => a v + direction n k v

theorem translate_twice (n k : Nat) (a : Assignment) :
    translate n k (translate n k a) = a := by
  funext v
  unfold translate
  cases a v <;> cases direction n k v <;> rfl

theorem translate_board {n k : Nat} (hk : k < n) {b : Bool} {a : Assignment}
    (ok : (board n b).Holds a) : (board n (!b)).Holds (translate n k a) := by
  obtain ⟨ini,step,last⟩ := (board_exact n b a).mp ok
  apply (board_exact ..).mpr
  refine ⟨?_,?_,?_⟩
  · simp [translate,ini]
  · intro i hi
    simp only [translate,step i hi,direction_gate hi]
    ac_rfl
  · simp [translate,direction_accum,hk,last]
    cases b <;> rfl

def scope (n : Nat) : Finset Nat := Finset.range (2*n+5)

def transport {n : Nat} (k : Nat) (a : Bits (scope n)) : Bits (scope n) :=
  fun v => a v + direction n k v

theorem transport_twice {n : Nat} (k : Nat) (a : Bits (scope n)) :
    transport k (transport k a) = a := by
  funext v
  unfold transport
  cases a v <;> cases direction n k v <;> rfl

theorem extend_transport {n k : Nat} (hk : k < n) (a : Bits (scope n)) :
    extend (scope n) (transport k a) = translate n k (extend (scope n) a) := by
  funext v
  by_cases inside : v ∈ scope n
  · simp [extend,inside,transport,translate]
  · have outer : 2*n+5 ≤ v := by simpa [scope,Finset.mem_range] using inside
    have huge : n < v/2 := by omega
    have off : direction n k v = false := by
      have nk0 : v/2 ≠ k := by omega
      simp [direction,nk0,Nat.not_le_of_lt huge]
    simp [extend,inside,translate,off]

def Observes (n : Nat) (xs : Finset Nat) (p : Assignment → Prop) : Prop :=
  ∀ a b : Assignment, (∀ i ∈ xs, a (data i) = b (data i)) →
    a (guardL n) = b (guardL n) → a (guardR n) = b (guardR n) → (p a ↔ p b)

theorem translate_preserves {n k : Nat} (hk : k < n) {xs : Finset Nat} (hidden : k ∉ xs)
    {p : Assignment → Prop} (obs : Observes n xs p) (a : Assignment) :
    p a ↔ p (translate n k a) := by
  apply obs
  · intro i hi
    have ne : i ≠ k := fun eq => hidden (eq ▸ hi)
    simp [translate,ne]
  · have ne : n+1 ≠ k := by omega
    simp [translate,guardL,ne]
  · have ne : n+2 ≠ k := by omega
    simp [translate,guardR,ne]

noncomputable def samples (n : Nat) (b : Bool) (p : Assignment → Prop) : Finset (Bits (scope n)) := by
  classical
  exact (worlds (scope n) (board n b)).filter fun a => p (extend (scope n) a)

noncomputable def count (n : Nat) (b : Bool) (p : Assignment → Prop) : Nat :=
  (samples n b p).card

theorem mem_samples {n : Nat} {b : Bool} {p : Assignment → Prop} {a : Bits (scope n)} :
    a ∈ samples n b p ↔ (board n b).Holds (extend (scope n) a) ∧ p (extend (scope n) a) := by
  classical
  simp [samples,mem_worlds]

theorem proper_counts_equal {n k : Nat} (hk : k < n) {xs : Finset Nat} (hidden : k ∉ xs)
    (b : Bool) {p : Assignment → Prop} (obs : Observes n xs p) :
    count n b p = count n (!b) p := by
  classical
  unfold count samples
  have sends (b : Bool) (a : Bits (scope n))
      (used : a ∈ (worlds (scope n) (board n b)).filter fun x => p (extend (scope n) x)) :
      transport k a ∈ (worlds (scope n) (board n (!b))).filter fun x => p (extend (scope n) x) := by
    obtain ⟨fit,h⟩ := Finset.mem_filter.mp used
    simp only [Finset.mem_filter,mem_worlds,extend_transport hk]
    exact ⟨translate_board hk (mem_worlds.mp fit),(translate_preserves hk hidden obs _).mp h⟩
  apply Finset.card_bij (fun a _ => transport k a)
  · exact sends b
  · intro a _ c _ eq
    simpa only [transport_twice] using congrArg (transport k) eq
  · intro a ha
    have back := sends (!b) a ha
    exact ⟨transport k a,by simpa only [Bool.not_not] using back,transport_twice k a⟩

abbrev Test := Nat × Bool × Bool × Bool

def detects (n : Nat) (t : Test) (a : Assignment) : Bool :=
  !a (data t.1) && (a (guardL n) == t.2.1) && (a (guardR n) == t.2.2.1)

def agrees (n : Nat) (ts : List Test) (a : Assignment) : Prop :=
  ∀ t ∈ ts, detects n t a = t.2.2.2

def visible (ts : List Test) : Finset Nat := (ts.map Prod.fst).toFinset

theorem agrees_observes (n : Nat) (ts : List Test) : Observes n (visible ts) (agrees n ts) := by
  intro a b read left right
  have seen (t : Test) (ht : t ∈ ts) : detects n t a = detects n t b := by
    have h : t.1 ∈ visible ts := List.mem_toFinset.mpr (List.mem_map_of_mem ht)
    simp [detects,read _ h,left,right]
  exact ⟨fun h t ht => (seen t ht).symm.trans (h t ht),fun h t ht => (seen t ht).trans (h t ht)⟩

theorem test_counts_equal (n : Nat) (b : Bool) (ts : List Test)
    (proper : (visible ts).card < n) :
    count n b (agrees n ts) = count n (!b) (agrees n ts) := by
  by_cases all : ∀ k < n, k ∈ visible ts
  · have covers : Finset.range n ⊆ visible ts := fun _ hi => all _ (Finset.mem_range.mp hi)
    have lb := Finset.card_le_card covers
    rw [Finset.card_range] at lb
    omega
  · push Not at all
    obtain ⟨k,hk,missing⟩ := all
    exact proper_counts_equal hk missing b (agrees_observes n ts)

theorem conditional_counts_equal (n : Nat) (b : Bool) (fixed tests : List Test)
    (small : (visible (fixed ++ tests)).card < n) :
    count n b (agrees n fixed) = count n (!b) (agrees n fixed) ∧
      count n b (agrees n (fixed ++ tests)) = count n (!b) (agrees n (fixed ++ tests)) := by
  have sub : visible fixed ⊆ visible (fixed ++ tests) := by
    intro i hi
    simp only [visible,List.map_append,List.mem_toFinset,List.mem_append] at hi ⊢
    exact Or.inl hi
  exact ⟨test_counts_equal n b fixed (lt_of_le_of_lt (Finset.card_le_card sub) small),
    test_counts_equal n b (fixed ++ tests) small⟩

noncomputable def replies (n k : Nat) (b : Bool) (ts : List Test) : Nat :=
  if (visible ts).card ≤ k then count n b (agrees n ts) else 0

theorem replies_equal {n k : Nat} (order : k < n) (b : Bool) :
    replies n k b = replies n k (!b) := by
  funext ts
  by_cases small : (visible ts).card ≤ k
  · simp only [replies,small,ite_true]
    exact test_counts_equal n b ts (lt_of_le_of_lt small order)
  · simp [replies,small]

#print axioms terminal_value
#print axioms proper_counts_equal
#print axioms conditional_counts_equal
#print axioms replies_equal
end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.ParityObservation
