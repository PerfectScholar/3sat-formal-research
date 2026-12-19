import ResidualScopeGuardWitnessPropagation
import ResidualScopeGuardWitnessObligationsBounds
import ResidualPrivateXORProjectionLower

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation

open Cslib.Logic.PL
open CanonicalResidual.PhaseJoin.PrivateXORProjection (GroupTrue product_clause_lower)
open scoped BigOperators

namespace Chain

def carry (i : Nat) : Nat := 4 * i
def gate (i : Nat) : Nat := 4 * i + 1
def left (i : Nat) : Nat := 4 * i + 2
def right (i : Nat) : Nat := 4 * i + 3

def scope (n : Nat) : List Nat := (List.range (n+1)).map carry ++ (List.range n).map gate

def rows (i : Nat) : CNF Nat :=
  [[(carry i,false),(gate i,true),(carry (i+1),true)],[(gate i,false),(left i,true)],[(gate i,false),(right i,true)]]

def source (n : Nat) : CNF Nat := [[(carry 0,true)],[(carry n,false)]] ++ (List.range n).flatMap rows

def groups (n : Nat) (i : Fin n) : Finset Nat := {left i.val,right i.val}

private theorem carry_mem {n i : Nat} (h : i ≤ n) : carry i ∈ scope n :=
  List.mem_append_left _ (List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩)

private theorem gate_mem {n i : Nat} (h : i < n) : gate i ∈ scope n :=
  List.mem_append_right _ (List.mem_map.mpr ⟨i,List.mem_range.mpr h,rfl⟩)

private theorem outside {n i : Nat} {v : Nat} (name : v = left i ∨ v = right i) : v ∉ scope n := by
  intro h
  rcases List.mem_append.mp h with one | next
  · obtain ⟨k,_,eq⟩ := List.mem_map.mp one
    rcases name with e | e <;> simp only [carry,left,right] at e eq <;> omega
  · obtain ⟨k,_,eq⟩ := List.mem_map.mp next
    rcases name with e | e <;> simp only [gate,left,right] at e eq <;> omega

private theorem rows_used {n i : Nat} (bound : i < n) {r : Clause Nat} (used : r ∈ rows i) : r ∈ source n :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr bound,used⟩)

theorem source_size (n : Nat) : (source n).length = 3*n+2 := by
  have flat (z : List Nat) : (z.flatMap rows).length = 3*z.length := by
    induction z with
    | nil => simp
    | cons i rest ih =>
      simp [List.flatMap_cons,rows,ih,Nat.mul_succ,Nat.add_comm]
      omega
  simp [source,flat,Nat.add_comm]
  omega

theorem source_width (n : Nat) : ∀ r ∈ source n, r.length ≤ 3 := by
  intro r used
  rcases List.mem_append.mp used with endPoint | rest
  · simp at endPoint
    rcases endPoint with rfl | rfl <;> simp
  · obtain ⟨i,_,inRows⟩ := List.mem_flatMap.mp rest
    simp [rows] at inRows
    rcases inRows with rfl | rfl | rfl <;> simp

theorem source_compiles (n : Nat) : compile (source n,scope n) = some ((source n).map (part (scope n))) := by
  apply compile_of_local
  intro r used
  rcases List.mem_append.mp used with endPoint | rest
  · simp at endPoint
    rcases endPoint with rfl | rfl
    · simp [localOK,part,carry_mem (by omega : 0 ≤ n)]
    · simp [localOK,part,carry_mem (Nat.le_refl n)]
  · obtain ⟨i,mem,inRows⟩ := List.mem_flatMap.mp rest
    have hi : i < n := List.mem_range.mp mem
    have c := carry_mem (Nat.le_of_lt hi)
    have g := gate_mem hi
    have succ := carry_mem (by omega : i+1 ≤ n)
    have lo : left i ∉ scope n := outside (.inl rfl)
    have ro : right i ∉ scope n := outside (.inr rfl)
    simp [rows] at inRows
    rcases inRows with rfl | rfl | rfl
    · simp [localOK,part,c,g,succ]
    · simp [localOK,part,g,lo]
    · simp [localOK,part,g,ro]

theorem source_projection (n : Nat) (a : Nat → Bool) :
    (∃ b : Nat → Bool, (∀ v, v ∉ scope n → b v = a v) ∧ (source n).eval b = true) ↔
      ∃ i : Fin n, GroupTrue (groups n i) a := by
  constructor
  · rintro ⟨b,agree,model⟩
    by_contra missed
    have opens : b (carry 0) = true := by
      have h := (CNF.eval_eq_true_iff ..).mp model [(carry 0,true)] (by simp [source])
      simpa [Clause.eval_cons,Clause.eval_nil] using h
    have ends : b (carry n) = false := by
      have h := (CNF.eval_eq_true_iff ..).mp model [(carry n,false)] (by simp [source])
      simpa [Clause.eval_cons,Clause.eval_nil] using h
    have propagate (k : Nat) (hk : k ≤ n) : b (carry k) = true := by
      induction k with
      | zero => exact opens
      | succ k ih =>
        have low : k < n := by omega
        have on := ih (Nat.le_of_lt low)
        have bad : b (gate k) = false := by
          apply Bool.eq_false_iff.mpr
          intro high
          have lh := (CNF.eval_eq_true_iff ..).mp model [(gate k,false),(left k,true)] (rows_used low (by simp [rows]))
          have rh := (CNF.eval_eq_true_iff ..).mp model [(gate k,false),(right k,true)] (rows_used low (by simp [rows]))
          have l : a (left k) = true := by simpa [Clause.eval_cons,Clause.eval_nil,high,agree _ (outside (.inl rfl))] using lh
          have r : a (right k) = true := by simpa [Clause.eval_cons,Clause.eval_nil,high,agree _ (outside (.inr rfl))] using rh
          apply missed
          refine ⟨⟨k,low⟩,?_⟩
          intro v hv
          simp only [groups,Finset.mem_insert,Finset.mem_singleton] at hv
          rcases hv with rfl | rfl <;> assumption
        have link := (CNF.eval_eq_true_iff ..).mp model _ (rows_used low
          (show [(carry k,false),(gate k,true),(carry (k+1),true)] ∈ rows k by simp [rows]))
        simpa [Clause.eval_cons,Clause.eval_nil,on,bad] using link
    have impossible := propagate n le_rfl
    simp [ends] at impossible
  · rintro ⟨i,pair⟩
    let b (v : Nat) : Bool := if v ∈ scope n then
      if v % 4 = 0 then decide (v / 4 ≤ i.val) else decide (v / 4 = i.val)
      else a v
    have atCarry (k : Nat) (h : k ≤ n) : b (carry k) = decide (k ≤ i.val) := by
      have phase : carry k % 4 = 0 := by unfold carry; omega
      have index : carry k / 4 = k := by unfold carry; omega
      simp [b,carry_mem h,phase,index]
    have atGate (k : Nat) (h : k < n) : b (gate k) = decide (k = i.val) := by
      have phase : gate k % 4 ≠ 0 := by unfold gate; omega
      have index : gate k / 4 = k := by unfold gate; omega
      simp [b,gate_mem h,phase,index]
    refine ⟨b,fun v off => by simp [b,off],(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r used
    rcases List.mem_append.mp used with endPoint | rest
    · simp at endPoint
      rcases endPoint with rfl | rfl
      · simp [Clause.eval_cons,Clause.eval_nil,atCarry 0 (by omega)]
      · simp [Clause.eval_cons,Clause.eval_nil,atCarry n le_rfl,Nat.not_le_of_lt i.isLt]
    · obtain ⟨k,here,inRows⟩ := List.mem_flatMap.mp rest
      have kl : k < n := List.mem_range.mp here
      have l := atCarry k kl.le
      have m := atGate k kl
      have t := atCarry (k+1) (by omega)
      have atLeft : b (left k) = a (left k) := by simp [b,show left k ∉ scope n from outside (.inl rfl)]
      have atRight : b (right k) = a (right k) := by simp [b,show right k ∉ scope n from outside (.inr rfl)]
      simp [rows] at inRows
      rcases inRows with rfl | rfl | rfl
      · simp only [Clause.eval_cons,Clause.eval_nil,Bool.or_false,Literal.eval_eq_true_iff, Bool.or_eq_true]
        by_cases order : i.val < k
        · exact Or.inl (by simp [l,Nat.not_le_of_lt order])
        · by_cases kEq : k = i.val
          · exact Or.inr (Or.inl (m.trans (decide_eq_true kEq)))
          · exact Or.inr (Or.inr (by simp [t,show k+1 ≤ i.val by omega]))
      · by_cases kEq : k = i.val
        · have g : b (left k) = true := by rw [atLeft,kEq]; exact pair _ (by simp [groups])
          simp [Clause.eval_cons,Clause.eval_nil,g]
        · simp [Clause.eval_cons,Clause.eval_nil,m,kEq]
      · by_cases kEq : k = i.val
        · have g : b (right k) = true := by rw [atRight,kEq]; exact pair _ (by simp [groups])
          simp [Clause.eval_cons,Clause.eval_nil,g]
        · simp [Clause.eval_cons,Clause.eval_nil,m,kEq]

private theorem disjoint_groups (n : Nat) (i j : Fin n) (ne : i ≠ j) : Disjoint (groups n i) (groups n j) := by
  apply Finset.disjoint_left.mpr
  intro v h g
  simp only [groups,Finset.mem_insert,Finset.mem_singleton] at h g
  have d : i.val ≠ j.val := fun same => ne (Fin.ext same)
  rcases h with h | h <;> rcases g with g | g <;> simp [left,right] at h g <;> omega

theorem exponential_lower (n : Nat) (f : CNF Nat)
    (represents : ∀ a : Nat → Bool, f.eval a = true ↔ ∃ b : Nat → Bool,
      (∀ v, v ∉ scope n → b v = a v) ∧ (source n).eval b = true) : 2^n ≤ f.length := by
  have each (i : Fin n) : (groups n i).card = 2 := by
    have ne : left i.val ≠ right i.val := by simp [left,right]
    simp [groups,ne]
  have lower := product_clause_lower (groups n) f (disjoint_groups n)
    (fun a => (represents a).trans (source_projection n a))
  simpa [each] using lower

theorem width_lower (n : Nat) (f : CNF Nat)
    (represents : ∀ a : Nat → Bool, f.eval a = true ↔ ∃ b : Nat → Bool,
      (∀ v, v ∉ scope n → b v = a v) ∧ (source n).eval b = true) : ∃ r ∈ f, n ≤ r.length := by
  classical
  let critical (v : Nat) : Bool := v % 4 != 2
  have fails (i : Fin n) : critical (left i.val) = false := by unfold critical left; simp
  have passes (i : Fin n) : critical (right i.val) = true := by unfold critical right; simp
  have smaller (i : Fin n) : left i.val ≠ right i.val := by simp [left,right]
  have rejects : f.eval critical ≠ true := by
    intro yes
    obtain ⟨i,all⟩ := (source_projection n _).mp ((represents _).mp yes)
    have chosen := all (left i.val) (by simp [groups])
    simp [fails i] at chosen
  obtain ⟨r,used,bad⟩ : ∃ r ∈ f, r.eval critical ≠ true := by
    by_contra! missing
    exact rejects ((CNF.eval_eq_true_iff ..).mpr missing)
  have mustContain (i : Fin n) : (left i.val,true) ∈ r := by
    let after := Function.update critical (left i.val) true
    have fixed : GroupTrue (groups n i) after := by
      intro v hv
      simp only [groups,Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · simp [after]
      · change Function.update critical (left i.val) true (right i.val) = true
        rw [Function.update_of_ne (Ne.symm (smaller i)),passes i]
    have accept := (represents _).mpr ((source_projection n _).mpr ⟨i,fixed⟩)
    obtain ⟨⟨v,b⟩,seen,yes⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp accept _ used)
    by_cases eq : v = left i.val
    · subst v
      have same : b = true := by simpa [after] using yes.symm
      subst b
      exact seen
    · exact (bad ((Clause.eval_eq_true_iff ..).mpr ⟨(v,b),seen,by simpa only [after,Function.update_of_ne eq] using yes⟩)).elim
  let idx (i : Fin n) : ↥r.toFinset := ⟨(left i.val,true),List.mem_toFinset.mpr (mustContain i)⟩
  have inj : Function.Injective idx := by
    intro i j eq
    have equality : left i.val = left j.val := congrArg (fun x => x.val.1) eq
    apply Fin.ext
    unfold left at equality
    omega
  have bound : n ≤ r.toFinset.card := by simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective idx inj
  exact ⟨r,used,bound.trans (List.toFinset_card_le _)⟩

theorem prior_declines (n : Nat) (large : 3 < n) : Obligations.project (source n,scope n) = none := by
  cases h : Obligations.project (source n,scope n) with
  | none => rfl
  | some f =>
    obtain ⟨r,hr,need⟩ := width_lower n f (Obligations.project_exact h)
    exact (Nat.not_le_of_lt large (need.trans ((Obligations.project_shape h).1 r hr))).elim

theorem board_separation (n : Nat) : ∃ cs, compile (source n,scope n) = some cs ∧ cs.length = 3*n+2 ∧
    ∀ f : CNF Nat, (∀ a : Nat → Bool, f.eval a = eval cs a) → 2^n ≤ f.length := by
  refine ⟨_,source_compiles n,by simp [source_size],?_⟩
  intro f same
  exact exponential_lower n f fun a => by rw [same a]; exact projection_exact (source_compiles n) a

end Chain

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation
