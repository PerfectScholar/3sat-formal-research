import ResidualCyclicWindowRelativeBinaryArmGuardRepair

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)

set_option maxRecDepth 15000
set_option maxHeartbeats 2900000

def oddPair (u v : Nat) : AffineEquation Nat := ⟨[u,v],true⟩

theorem odd_exact (a : Nat → Bool) (u v : Nat) : (oddPair u v).Holds a ↔ a u = !a v := by
  cases hu : a u <;> cases hv : a v <;> simp [oddPair,AffineEquation.Holds,hu,hv] <;> decide

def familyRows (n : Nat) : Rows :=
  (List.range n).flatMap fun i =>
    [oddPair (2*i) (2*i+1),oddPair (2*n+2*i) (2*n+(2*i+1))]

def family (n : Nat) : State := (familyRows n,board (2*n))

theorem familyRows_exact (n : Nat) (a : Nat → Bool) :
    (familyRows n).Holds a ↔ ∀ i < n,
      a (2*i) = !a (2*i+1) ∧ a (2*n+2*i) = !a (2*n+(2*i+1)) := by
  constructor
  · intro h i hi
    have inList := List.mem_range.mpr hi
    have first : oddPair (2*i) (2*i+1) ∈ familyRows n := List.mem_flatMap.mpr ⟨i,inList,by simp⟩
    have second : oddPair (2*n+2*i) (2*n+(2*i+1)) ∈ familyRows n := List.mem_flatMap.mpr ⟨i,inList,by simp⟩
    exact ⟨(odd_exact ..).mp (h _ first),(odd_exact ..).mp (h _ second)⟩
  · intro h e used
    obtain ⟨i,hi,hit⟩ := List.mem_flatMap.mp used
    have present := h i (List.mem_range.mp hi)
    rcases List.mem_pair.mp hit with rfl | rfl
    · exact (odd_exact ..).mpr present.1
    · exact (odd_exact ..).mpr present.2

theorem small_kernel_complete {ns : List Nat} {K : Rows}
    (simple : ∀ e ∈ K,e.rhs = false ∧ e.vars.length ≤ 2 ∧ ∀ v ∈ e.vars,v ∈ ns) :
    complete ns K = true := by
  unfold complete
  apply (Implication.implies_exact ..).mpr
  intro d valid e used
  obtain ⟨rhs,width,scope⟩ := simple e used
  have laws := (envelope_exact ns K d).mp valid
  obtain ⟨vs,b⟩ := e
  change b = false at rhs
  subst b
  rcases vs with _ | ⟨v,_ | ⟨w,_ | ⟨u,tail⟩⟩⟩
  · rfl
  · have yes : frozen K v = true := (frozen_exact K v).mpr fun a ha => (pin_exact a v false).mp (ha _ used)
    exact (pin_exact d v false).mpr (laws.1 v (scope v (by simp)) yes)
  · have yes : linked K v w = true := (linked_exact K v w).mpr fun a ha => (tie_exact a v w).mp (ha _ used)
    exact (tie_exact d v w).mpr (laws.2 v (scope v (by simp)) w (scope w (by simp)) yes)
  · simp at width

theorem family_complete (n : Nat) :
    complete (targetNames (2*n)) (kernel (targetNames (2*n)) (familyRows n)) = true := by
  apply small_kernel_complete
  intro e used
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
  have width : r.vars.length ≤ 2 := by
    obtain ⟨i,_,seen⟩ := List.mem_flatMap.mp hr
    rcases List.mem_pair.mp seen with rfl | rfl <;> simp [oddPair]
  exact ⟨rfl,(List.length_filter_le _ _).trans width,fun v hv => by simpa using (List.mem_filter.mp hv).2⟩

theorem family_lift (n : Nat) (a : Nat → Bool) (rows : (familyRows n).Holds a) :
    ∃ b,Cofactor.AgreesOutside (targetNames (2*n)) b a ∧ (familyRows n).Holds b ∧ (board (2*n)).eval b = true := by
  let k := 2*n
  let b (v : Nat) := if v ∈ targetNames k then a (v-k) else a v
  have outside (v : Nat) (hv : v < k) : b v = a v := by
    have h : v ∉ targetNames k := fun hh => by have lo := ((targetNames_exact k v).mp hh).1; omega
    simp [b,h]
  have target (v : Nat) (hv : v < k) : b (k+v) = a v := by
    have h : k+v ∈ targetNames k := (targetNames_exact ..).mpr (by omega)
    simp [b,h]
  refine ⟨b,fun v hv => by exact ite_eq_right hv,(familyRows_exact n b).mpr ?_,(board_exact k b).mpr ?_⟩
  · intro i hi
    have first : 2*i < k := by dsimp [k]; omega
    have second : 2*i+1 < k := by dsimp [k]; omega
    have rule := ((familyRows_exact n a).mp rows i hi).1
    refine ⟨?_,?_⟩
    · rw [outside _ first,outside _ second]
      exact rule
    · change b (k+2*i) = !b (k+(2*i+1))
      rw [target _ first,target _ second]
      exact rule
  · intro i hi h
    exact (target i hi).trans ((outside i hi).symm.trans h)

theorem family_admitted (n : Nat) : admitted (2*n) (familyRows n) = true :=
  (admission_exact (family_complete n)).mpr (family_lift n)

theorem family_live (n : Nat) : XORSAT.Satisfiable (familyRows n) := by
  let a (v : Nat) : Bool := decide (v % 2 = 1)
  refine ⟨a,(familyRows_exact n a).mpr ?_⟩
  intro i _
  have h0 : (2*i)%2 = 0 := by omega
  have h1 : (2*i+1)%2 = 1 := by omega
  have h2 : (2*n+2*i)%2 = 0 := by omega
  have h3 : (2*n+(2*i+1))%2 = 1 := by omega
  simp [a,h0,h1,h2,h3]

theorem family_not_all_targets {n : Nat} (hn : 0 < n) : saturation (2*n) (familyRows n) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨a,ha⟩ := family_live n
  obtain ⟨b,_,rows,pins⟩ := (saturation_exact (2*n) (familyRows n)).mp yes a ha
  have ht := (targetRows_exact _ _).mp pins
  have v0 : 2*n ∈ targetNames (2*n) := (targetNames_exact ..).mpr (by omega)
  have v1 : 2*n+1 ∈ targetNames (2*n) := (targetNames_exact ..).mpr (by omega)
  have first := ((familyRows_exact n b).mp rows 0 hn).2
  simp only [Nat.mul_zero,Nat.add_zero,ht _ v0,ht _ v1,Bool.not_true] at first
  exact Bool.false_ne_true first.symm

theorem family_decides (n : Nat) : attempt (family n) = some true := by
  have count : (board (2*n)).length = 2*n := by simp [board]
  have solved := (XORSAT.solve_eq_true_iff _).mpr (family_live n)
  simp [attempt,family,count,family_admitted,solved]

/-- A triple constraint invisible to the unary and binary kernel catalogue. -/
def tripleRows : Rows :=
  [pin 0 true,pin 1 true,pin 2 true,⟨[3,4,5],false⟩]

theorem triple_unsat : ¬ Satisfiable (tripleRows,board 3) := by
  rintro ⟨a,rows,ordinary⟩
  have guard (i : Nat) (hi : i < 3) : a i = true := by
    have terms : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases terms with rfl | rfl | rfl
    · exact (pin_exact a 0 true).mp (rows _ (by simp [tripleRows]))
    · exact (pin_exact a 1 true).mp (rows _ (by simp [tripleRows]))
    · exact (pin_exact a 2 true).mp (rows _ (by simp [tripleRows]))
  have a3 := (board_exact 3 a).mp ordinary 0 (by decide) (guard 0 (by decide))
  have a4 := (board_exact 3 a).mp ordinary 1 (by decide) (guard 1 (by decide))
  have a5 := (board_exact 3 a).mp ordinary 2 (by decide) (guard 2 (by decide))
  have conflict := rows ⟨[3,4,5],false⟩ (by simp [tripleRows])
  change a 3 = true at a3
  change a 4 = true at a4
  change a 5 = true at a5
  simp only [AffineEquation.Holds,List.map_cons,List.map_nil,a3,a4,a5] at conflict
  exact (show ¬ ((([true,true,true] : List Bool).sum) = false) by decide +kernel) conflict

theorem triple_pairs_extend (i j : Fin 3) :
    ∃ a : Nat → Bool,tripleRows.Holds a ∧ a (3+i.val) = true ∧ a (3+j.val) = true := by
  have small : ∀ i j : Fin 3, ∃ x : Fin 3 → Bool, x i = true ∧ x j = true ∧
      ([x 0,x 1,x 2] : List Bool).sum = false := by decide +kernel
  obtain ⟨x,xi,xj,parity⟩ := small i j
  let a (v : Nat) := if h : v-3 < 3 then
    if 3 ≤ v then x ⟨v-3,h⟩ else true else false
  have read (q : Fin 3) : a (3+q.val) = x q := by simp [a,q.isLt]
  refine ⟨a,?_,(read i).trans xi,(read j).trans xj⟩
  have v3 : a 3 = x 0 := read 0
  have v4 : a 4 = x 1 := read 1
  have v5 : a 5 = x 2 := read 2
  intro e listed
  simp only [tripleRows,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl
  · exact (pin_exact a 0 true).mpr rfl
  · exact (pin_exact a 1 true).mpr rfl
  · exact (pin_exact a 2 true).mpr rfl
  · simpa only [AffineEquation.Holds,List.map_cons,List.map_nil,v3,v4,v5] using parity

#eval ([2,8] : List Nat).map fun n =>
  (n,saturation (2*n) (familyRows n),admitted (2*n) (familyRows n),attempt (family n))
#eval let K := kernel (targetNames 3) tripleRows
  (safe 3 K tripleRows,complete (targetNames 3) K,attempt (tripleRows,board 3))

#print axioms family_complete
#print axioms family_lift
#print axioms family_admitted
#print axioms family_not_all_targets
#print axioms family_decides
#print axioms triple_unsat
#print axioms triple_pairs_extend

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.Controls
