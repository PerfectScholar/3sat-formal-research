import ResidualOrdinaryBalancedPairBackdoor

namespace CanonicalResidual.OrdinaryBalancedPairBackdoor

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.NAE.LowOccurrence (Formula)
open OrdinaryBalancedBackdoor (Packet size separate restrictSection part_positive part_small side_mass)
open CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.BalancedSections
  (Section Token value ask op sectionCode cutCode boards cutBoards)

set_option maxRecDepth 23000
set_option maxHeartbeats 9500000

private theorem split_sum {α : Type} (p : α → Bool) (w : α → Nat) (xs : List α) :
    ((xs.filter p).map w).sum + ((xs.filter (fun x => !p x)).map w).sum = (xs.map w).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [h] <;> omega

theorem share_mass (a b : Section) :
    ((pairBoards (share a b)).map size).sum ≤ ((boards a).map size).sum + ((boards b).map size).sum := by
  cases a with
  | none => cases b <;> simp [share,pairBoards,boards]
  | some xs =>
    cases b with
    | none => simp [share,pairBoards,boards]
    | some ys =>
      simp only [share,pairBoards,boards,Option.getD_some,List.map_append,List.sum_append]
      rw [split_sum]
      apply Nat.add_le_add_left
      have sub := split_sum (fun y => xs.contains y) size ys
      exact (Nat.le_add_left _ _).trans (Nat.le_of_eq sub)

def budget (p : Packet) : Nat := 16 * max 1 (size p * size p * size p)

def tokenWeight : Token → Nat
  | .inl b => budget b
  | .inr _ => 1

def mass (xs : List Token) : Nat := (xs.map tokenWeight).sum

theorem mass_append (xs ys : List Token) : mass (xs ++ ys) = mass xs + mass ys := by
  simp only [mass,List.map_append,List.sum_append]

theorem length_le_mass (xs : List Token) : xs.length ≤ mass xs := by
  induction xs with
  | nil => rfl
  | cons t ts ih =>
    have pos : 1 ≤ tokenWeight t := by
      cases t
      · simp [tokenWeight,budget]; omega
      · exact le_rfl
    change ts.length+1 ≤ tokenWeight t + mass ts
    omega

private theorem section_mass (side : Section) :
    mass (sectionCode side) = 1 + ((boards side).map (fun b => budget b + 1)).sum := by
  have sum (xs : List Packet) : mass (xs.flatMap (fun b => [ask b,op false])) =
      (xs.map (fun b => budget b + 1)).sum := by
    induction xs with
    | nil => rfl
    | cons b bs ih =>
      rw [List.flatMap_cons,mass_append,ih]
      simp [mass,ask,op,tokenWeight]
  cases side with
  | none => rfl
  | some bs =>
    change mass ([value (some true)] ++ bs.flatMap (fun b => [ask b,op false])) = _
    rw [mass_append,sum]
    rfl

private theorem pair_code_mass (p : PairPlan) :
    mass (pairCode p) ≤ 5 + ((pairBoards p).map (fun b => budget b + 1)).sum := by
  cases p with
  | inr side => simp only [pairCode,section_mass,pairBoards]; omega
  | inl factor =>
    obtain ⟨a,b,c⟩ := factor
    simp only [pairCode,pairBoards,cutCode,mass_append,section_mass,boards,Option.getD_some,List.map_append,List.sum_append]
    have one : mass [op true] = 1 := rfl
    have zero : mass [op false] = 1 := rfl
    omega

private theorem plan_code_mass (p : Plan) :
    mass (planCode p) ≤ 11 + ((planBoards p).map (fun b => budget b + 1)).sum := by
  cases p with
  | inl a =>
    have h := pair_code_mass a
    simp only [planCode,planBoards]
    omega
  | inr pair =>
    obtain ⟨a,b⟩ := pair
    have ha := pair_code_mass a
    have hb := pair_code_mass b
    have one : mass [op true] = 1 := rfl
    simp only [planCode,planBoards,mass_append,List.map_append,List.sum_append]
    omega

private theorem weighted {xs : List Packet} {cap : Nat}
    (inside : ∀ b ∈ xs, 0 < size b ∧ size b ≤ cap) :
    (xs.map (fun b => budget b + 1)).sum ≤ (16*(cap*cap)+1)*(xs.map size).sum := by
  rw [← List.sum_map_mul_left]
  apply List.sum_le_sum
  intro b hb
  obtain ⟨pos,bound⟩ := inside b hb
  have large : 1 ≤ size b*size b*size b := Nat.mul_le_mul (Nat.mul_le_mul pos pos) pos
  have product := Nat.mul_le_mul_left (16*size b) (Nat.mul_le_mul bound bound)
  calc
    budget b+1 = (16*size b)*(size b*size b)+1 := by rw [budget,max_eq_right large]; ring
    _ ≤ (16*size b)*(cap*cap)+size b := Nat.add_le_add product pos
    _ = (16*(cap*cap)+1)*size b := by ring

def rootBudget (f : Formula) : Nat :=
  20 * max 1 (f.distinctVars.length*f.distinctVars.length*f.distinctVars.length)

theorem root_mass (f : Formula) : mass (sectionCode (separate f)) ≤ rootBudget f := by
  let n := f.distinctVars.length
  have weights := weighted (cap := n) (fun b (h : b ∈ boards (separate f)) => ⟨part_positive h,part_small h⟩)
  have bound := weights.trans (Nat.mul_le_mul_left _ (side_mass f))
  rw [section_mass]
  change _ ≤ 20 * max 1 (n*n*n)
  by_cases z : n = 0
  · simp [z] at bound ⊢; omega
  · have pos : 1 ≤ n := by omega
    have square : n ≤ n*n := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left n (show 1 ≤ n from pos)
    have cube : n*n ≤ n*n*n := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (n*n) pos
    have large : 1 ≤ n*n*n := by omega
    rw [max_eq_right large]
    change _ ≤ (16*(n*n)+1)*n at bound
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc 16 (n*n) n] at bound
    omega

private theorem first_shrinks {p : Packet} {u : Nat} (live : u ∈ p.2.distinctVars) (a : Bool) :
    (p.2.restrict u a).distinctVars.length ≤ size p-1 := by
  have strict := CNF.numVars_restrict_lt (b := a) (CNF.mem_distinctVars.mp live)
  change (p.2.restrict u a).distinctVars.length ≤ p.2.distinctVars.length - 1
  rw [CNF.length_distinctVars,CNF.length_distinctVars]
  omega

private theorem second_shrinks {p : Packet} {u : Nat} (live : u ∈ p.2.distinctVars) (v : Nat) (a b : Bool) :
    ((p.2.restrict u a).restrict v b).distinctVars.length ≤ size p-1 := by
  apply Nat.le_trans _ (first_shrinks live a)
  rw [CNF.length_distinctVars,CNF.length_distinctVars]
  exact CNF.numVars_restrict_le ..

private theorem plan_bounds {p : Packet} {plan : Plan} (picked : choosePlan p = some plan) :
    0 < size p ∧ (∀ b ∈ planBoards plan,0 < size b ∧ size b ≤ size p/2) ∧
      ((planBoards plan).map size).sum ≤ 4*(size p-1) := by
  rcases choose_cases picked with ⟨v,hit,rfl⟩ | ⟨ends,hit,rfl⟩
  · obtain ⟨live,half⟩ := OrdinaryBalancedBackdoor.choose_exact hit
    refine ⟨List.length_pos_of_mem live,?_,?_⟩
    · intro b hb
      rcases share_members hb with ha | ha
      · have bound := half b (List.mem_append_left _ ha)
        exact ⟨part_positive ha,by omega⟩
      · have bound := half b (List.mem_append_right _ ha)
        exact ⟨part_positive ha,by omega⟩
    · have left := (side_mass (p.2.restrict v false)).trans (first_shrinks live false)
      have right := (side_mass (p.2.restrict v true)).trans (first_shrinks live true)
      have shared := share_mass (restrictSection p v false) (restrictSection p v true)
      change ((pairBoards (share (restrictSection p v false) (restrictSection p v true))).map size).sum ≤ _
      exact shared.trans (by change _ ≤ _ at left right; unfold restrictSection; omega)
  · obtain ⟨live,_,_,half⟩ := choosePair_spec hit
    have pos (a : Bool) {b : Packet} (h : b ∈ pairBoards (pairAt p ends.1 ends.2 a)) : 0 < size b :=
      (share_members h).elim part_positive part_positive
    refine ⟨List.length_pos_of_mem live,?_,?_⟩
    · intro b hb
      have bound := half b hb
      exact ⟨(List.mem_append.mp hb).elim (pos false) (pos true),by omega⟩
    · have one (a t : Bool) := (side_mass ((p.2.restrict ends.1 a).restrict ends.2 t)).trans
          (second_shrinks live ends.2 a t)
      have cap (a : Bool) : ((pairBoards (pairAt p ends.1 ends.2 a)).map size).sum ≤ 2*(size p-1) := by
        have left := one a false
        have right := one a true
        apply (share_mass (secondSide p ends.1 ends.2 a false) (secondSide p ends.1 ends.2 a true)).trans
        unfold secondSide
        omega
      simp only [twoPlan,planBoards,List.map_append,List.sum_append]
      have left := cap false
      have right := cap true
      omega

theorem plan_mass_of_halves {p : Packet} {plan : Plan} (pos : 0 < size p)
    (inside : ∀ b ∈ planBoards plan,0 < size b ∧ size b ≤ size p/2)
    (total : ((planBoards plan).map size).sum ≤ 4*(size p-1)) :
    mass (planCode plan) ≤ budget p := by
  let n := size p
  have limit := (weighted inside).trans (Nat.mul_le_mul_left _ total)
  have bound := (plan_code_mass plan).trans (Nat.add_le_add_left limit 11)
  change _ ≤ 11 + (16*(n/2*(n/2))+1)*(4*(n-1)) at bound
  have half : 2*(n/2) ≤ n := by omega
  have sq := Nat.mul_le_mul half half
  have quad : 4*(n/2*(n/2)) ≤ n*n := by
    convert sq using 1
    ring
  have fit : (16*(n/2*(n/2))+1)*4 ≤ 16*(n*n)+4 := by
    calc
      _ = 16*(4*(n/2*(n/2)))+4 := by ring
      _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left 16 quad) 4
  have square : n ≤ n*n := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left n (show 1 ≤ n from pos)
  have margin : 11+4*(n-1) ≤ 16*(n*n) := by omega
  have step : n-1+1 = n := by omega
  calc
    _ ≤ 11 + ((16*(n/2*(n/2))+1)*4)*(n-1) := by simpa only [Nat.mul_assoc] using bound
    _ ≤ 11 + (16*(n*n)+4)*(n-1) := Nat.add_le_add_left (Nat.mul_le_mul_right _ fit) _
    _ ≤ 16*(n*n)*(n-1) + 16*(n*n) := by rw [Nat.add_mul]; omega
    _ = 16*(n*n*n) := by rw [← Nat.mul_succ,show (n-1).succ = n from step,Nat.mul_assoc]
    _ ≤ budget p := Nat.mul_le_mul_left _ (le_max_right ..)

theorem chosen_mass {p : Packet} {plan : Plan} (picked : choosePlan p = some plan) :
    mass (planCode plan) ≤ budget p := by
  obtain ⟨pos,inside,total⟩ := plan_bounds picked
  exact plan_mass_of_halves pos inside total

#print axioms share_mass
#print axioms root_mass
#print axioms chosen_mass

end CanonicalResidual.OrdinaryBalancedPairBackdoor
