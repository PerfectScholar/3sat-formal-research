import AffineConditionalHitting
import ResidualScopePairLiftCertificate

/-! An explicit two-CNF shows the cost of reusing witnesses on a non-affine source. -/
namespace BooleanWitnessAlgebra.Conditional

open Finset
open Cslib.Logic.PL

variable {J P : Type} [Fintype J] [DecidableEq J] [Fintype P] [DecidableEq P]

def AtMostOne (s : Finset (J × P)) : Prop :=
  ∀ j a b, (j,a) ∈ s → (j,b) ∈ s → a = b

def graph (f : J → P) : Finset (J × P) := Finset.univ.image fun j => (j,f j)

omit [Fintype P] in
theorem graph_mem (f : J → P) (j : J) (p : P) : (j,p) ∈ graph f ↔ p = f j := by
  simp [graph,Prod.mk.injEq,eq_comm]

omit [Fintype P] in
theorem graph_injective : Function.Injective (graph (J := J) (P := P)) := by
  intro f g same
  funext j
  have member : (j,f j) ∈ graph g := same ▸ (graph_mem f j (f j)).mpr rfl
  exact (graph_mem g j (f j)).mp member

private def graphPositions (f : J → P) : J ↪ (J × P) := ⟨fun j => (j,f j),fun _ _ h => congrArg Prod.fst h⟩

omit [Fintype P] in
private theorem graph_unique (f : J → P) {s : Finset (J × P)} (good : AtMostOne s)
    (has : ∀ j, (j,f j) ∈ s) : graph f = s := by
  ext x
  rcases x with ⟨j,p⟩
  rw [graph_mem]
  exact ⟨fun eq => eq.symm ▸ has j,fun h => good j p (f j) h (has j)⟩

omit [Fintype P] in
private theorem graph_good (f : J → P) : AtMostOne (graph f) := by
  intro j a b ha hb
  exact ((graph_mem _ _ _).mp ha).trans ((graph_mem _ _ _).mp hb).symm

/-- One positive pin in every block singles out that entire choice. -/
theorem oneHot_bank_card {k : Nat} {bank : Finset (Finset (J × P))}
    (size : Fintype.card J ≤ k+1) (sub : (bank : Set (Finset (J × P))) ⊆ {s | AtMostOne s})
    (ready : ReusableOn k (bank : Set (Finset (J × P))) {s | AtMostOne s}) :
    (Fintype.card P) ^ Fintype.card J ≤ bank.card := by
  have hits := (reusable_iff_hits sub).mp ready
  have all : ((Finset.univ : Finset (J → P)).image graph) ⊆ bank := by
    intro z included
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp included
    let place := graphPositions f
    let key : Finset J := Finset.univ
    have values : project place (graph f) = key := by
      ext j
      simp only [project,key,Finset.mem_filter,Finset.mem_univ,true_and]
      exact iff_true_intro ((graph_mem f j (f j)).mpr rfl)
    obtain ⟨s,kept,held⟩ :=
      hits (pins place key) (by simpa using size)
        ⟨graph f,graph_good f,(pins_exact ..).mpr values⟩
    have eq := (pins_exact ..).mp held
    have yes (j : J) : (j,f j) ∈ s := by
      have found : j ∈ project place s := by simp [eq,key]
      exact (Finset.mem_filter.mp found).2
    exact graph_unique f (sub kept) yes ▸ kept
  have compared := Finset.card_le_card all
  rw [Finset.card_image_of_injective _ graph_injective,Finset.card_univ,Fintype.card_fun] at compared
  exact compared

def exclusionRows (r m : Nat) : CNF (Fin r × Fin m) :=
  (List.finRange r).flatMap fun j =>
    (List.finRange m).flatMap fun a =>
      ((List.finRange m).filter (· != a)).map fun b => [(⟨j,a⟩,false),(⟨j,b⟩,false)]

theorem exclusionRows_exact (r m : Nat) (s : Finset (Fin r × Fin m)) :
    (exclusionRows r m).eval (fun v => decide (v ∈ s)) = true ↔ AtMostOne s := by
  constructor
  · intro model j a b ha hb
    by_contra different
    have found : b ∈ (List.finRange m).filter (· != a) :=
      List.mem_filter.mpr ⟨by simp,by simpa using Ne.symm different⟩
    have row : ([(⟨j,a⟩,false),(⟨j,b⟩,false)] : Clause (Fin r × Fin m)) ∈ exclusionRows r m := by
      apply List.mem_flatMap.mpr
      refine ⟨j,by simp,?_⟩
      apply List.mem_flatMap.mpr
      exact ⟨a,by simp,List.mem_map_of_mem found⟩
    have hit := (CNF.eval_eq_true_iff ..).mp model _ row
    obtain ⟨l,atRow,bit⟩ := (Clause.eval_eq_true_iff ..).mp hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at atRow
    rcases atRow with rfl | rfl
    · simp [ha] at bit
    · simp [hb] at bit
  · intro good
    apply (CNF.eval_eq_true_iff ..).mpr
    intro row source
    obtain ⟨j,_,on⟩ := List.mem_flatMap.mp source
    obtain ⟨a,_,inPair⟩ := List.mem_flatMap.mp on
    obtain ⟨b,kept,rfl⟩ := List.mem_map.mp inPair
    have different : b ≠ a := by simpa using (List.mem_filter.mp kept).2
    apply (Clause.eval_eq_true_iff ..).mpr
    by_cases ha : (j,a) ∈ s
    · have hb : (j,b) ∉ s := fun hit => different ((good j a b ha hit).symm)
      exact ⟨(⟨j,b⟩,false),by simp,by simp [hb]⟩
    · exact ⟨(⟨j,a⟩,false),by simp,by simp [ha]⟩

theorem exclusionRows_size (r m : Nat) :
    (exclusionRows r m).length ≤ r*m*m ∧ ∀ row ∈ exclusionRows r m, row.length = 2 := by
  constructor
  · have flat {A B : Type} (xs : List A) (f : A → List B) (k : Nat)
        (bound : ∀ a ∈ xs, (f a).length ≤ k) : (xs.flatMap f).length ≤ xs.length*k := by
      induction xs with
      | nil => simp
      | cons a xs ih =>
        simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,one_mul]
        have head := bound a List.mem_cons_self
        have tail := ih (fun b hb => bound b (List.mem_cons_of_mem _ hb))
        omega
    unfold exclusionRows
    have boundedBlock (j : Fin r) :
        ((List.finRange m).flatMap fun a =>
          ((List.finRange m).filter (· != a)).map fun b =>
            ([(⟨j,a⟩,false),(⟨j,b⟩,false)] : Clause (Fin r × Fin m))).length ≤ m*m := by
      have bound (a : Fin m) :
          (((List.finRange m).filter (· != a)).map fun b =>
            ([(⟨j,a⟩,false),(⟨j,b⟩,false)] : Clause (Fin r × Fin m))).length ≤ m := by
        simpa only [List.length_map,List.length_finRange] using
          (List.length_filter_le (p := (· != a)) (List.finRange m))
      simpa only [List.length_finRange] using flat (List.finRange m) _ m (fun a _ => bound a)
    have global := flat (List.finRange r) _ (m*m) (fun j _ => boundedBlock j)
    simpa [Nat.mul_assoc] using global
  · intro row source
    obtain ⟨j,_,on⟩ := List.mem_flatMap.mp source
    obtain ⟨a,_,inPair⟩ := List.mem_flatMap.mp on
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp inPair
    rfl

def exclusionModels (r m : Nat) : Set (Finset (Fin r × Fin m)) :=
  {s | (exclusionRows r m).eval (fun v => decide (v ∈ s)) = true}

theorem logarithmic_exclusion_lower (t : Nat) {bank : Finset (Finset (Fin (t+1) × Fin (2^t)))}
    (sub : (bank : Set _) ⊆ exclusionModels (t+1) (2^t))
    (ready : ReusableOn t (bank : Set _) (exclusionModels (t+1) (2^t))) :
    2 ^ (t * (t+1)) ≤ bank.card := by
  have eq : exclusionModels (t+1) (2^t) = {s | AtMostOne s} :=
    Set.ext (exclusionRows_exact (t+1) (2^t))
  rw [eq] at sub ready
  have bound := oneHot_bank_card (by simp : Fintype.card (Fin (t+1)) ≤ t+1) sub ready
  simpa only [Fintype.card_fin,← pow_mul] using bound

theorem logarithmic_exclusion_exceeds_degree (d t : Nat) (pos : 0 < t) (large : 4*d < t+1)
    {bank : Finset (Finset (Fin (t+1) × Fin (2^t)))}
    (sub : (bank : Set _) ⊆ exclusionModels (t+1) (2^t))
    (ready : ReusableOn t (bank : Set _) (exclusionModels (t+1) (2^t))) :
    ((exclusionRows (t+1) (2^t)).length + 1) ^ d < bank.card := by
  have linear_le_power (j : Nat) : j+1 ≤ 2^j := by
    induction j with
    | zero => decide
    | succ j ih =>
      rw [pow_succ]
      omega
  have count := (exclusionRows_size (t+1) (2^t)).1
  have rows : (exclusionRows (t+1) (2^t)).length ≤ 2^(t+t*2) := by
    rw [pow_add,pow_mul,pow_two]
    exact count.trans (by simpa [Nat.mul_assoc] using Nat.mul_le_mul_right (2^t*2^t) (linear_le_power t))
  have plusOne : (exclusionRows (t+1) (2^t)).length + 1 ≤ 2^(t+t*2+1) := by
    have nonzero : 0 < (2 : Nat)^(t+t*2) := by positivity
    rw [pow_succ]
    omega
  have exponent : (t+t*2+1)*d < t*(t+1) := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_right d (show t+t*2+1 ≤ t*4 by omega))
    rw [Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left large pos
  calc
    _ ≤ (2^(t+t*2+1))^d := Nat.pow_le_pow_left plusOne _
    _ = 2^((t+t*2+1)*d) := (pow_mul ..).symm
    _ < 2^(t*(t+1)) := Nat.pow_lt_pow_right (by decide) exponent
    _ ≤ bank.card := logarithmic_exclusion_lower t sub ready

end BooleanWitnessAlgebra.Conditional
