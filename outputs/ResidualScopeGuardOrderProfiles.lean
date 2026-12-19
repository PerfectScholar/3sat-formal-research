import ResidualScopeGuardOrderCore

/-! Proper-set feasibility and every implication comparison coincide across the two cycles. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardOrder

open Cslib.Logic.PL Cslib.Complexity

abbrev Index := Bool × Nat

def indices (n : Nat) : List Index :=
  (List.range (n+2)).map (false,·) ++ (List.range (n+2)).map (true,·)

def guards (twist : Bool) (n : Nat) (s : List Index) : CNF Nat :=
  s.map fun p => edge twist p.1 n p.2

def compatible (twist : Bool) (n : Nat) (s : List Index) : Bool := TwoSAT.solve (guards twist n s)

def transfers (twist : Bool) (n : Nat) (s t : List Index) : Bool :=
  JointPivot.implies (guards twist n s,guards twist n t)

def valid (n : Nat) (s : List Index) : Bool := s.all fun p => decide (p.2 < n+2)

def feasibleTable (twist : Bool) (n k : Nat) (s : List Index) : Bool :=
  if (decide (s.length ≤ k)) && valid n s then compatible twist n s else false

def entailmentTable (twist : Bool) (n : Nat) (s t : List Index) : Bool :=
  if valid n s && valid n t then transfers twist n s t else false

theorem indices_mem {n : Nat} {p : Index} : p ∈ indices n ↔ p.2 < n+2 := by
  rcases p with ⟨s,i⟩
  cases s <;> simp [indices,List.mem_map]

theorem indices_length (n : Nat) : (indices n).length = 2*(n+2) := by
  simp [indices]
  omega

theorem indices_nodup (n : Nat) : (indices n).Nodup := by
  rw [indices,List.nodup_append]
  refine ⟨?_,?_,?_⟩
  · exact List.Nodup.map (fun _ _ h => congrArg Prod.snd h) List.nodup_range
  · exact List.Nodup.map (fun _ _ h => congrArg Prod.snd h) List.nodup_range
  · intro p first q second eq
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp first
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp second
    exact Bool.false_ne_true (congrArg Prod.fst eq)

theorem guards_width (twist : Bool) (n : Nat) (s : List Index) :
    ∀ r ∈ guards twist n s, (r : Clause Nat).length = 2 := by
  intro r used
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp used
  rfl

private theorem guards_eval (twist : Bool) (n : Nat) (s : List Index) (a : Nat → Bool) :
    (guards twist n s).eval a = true ↔ ∀ p ∈ s, (edge twist p.1 n p.2).eval a = true :=
  CNF.eval_map_eq_true_iff a s _

private theorem binary (twist : Bool) (n : Nat) (s : List Index) :
    ∀ r ∈ guards twist n s, (r : Clause Nat).length ≤ 2 :=
  fun r h => (guards_width twist n s r h).le

theorem guards_sat {n : Nat} {s : List Index} (sub : s ⊆ indices n) (twist : Bool) :
    (guards twist n s).Satisfiable ↔ twist = false ∨ ¬ indices n ⊆ s := by
  cases twist
  · exact ⟨fun _ => Or.inl rfl,fun _ => ⟨fun _ => true,
      (guards_eval false n s _).mpr (fun p _ => all_good n p.2 p.1)⟩⟩
  · constructor
    · rintro ⟨a,good⟩
      refine Or.inr fun complete => no_all_bad n a (fun side i hi => ?_)
      exact (guards_eval true n s a).mp good _ (complete ((indices_mem (p := (side,i))).mpr hi))
    · rintro (impossible | missing)
      · contradiction
      · classical
        have out : ∃ p ∈ indices n, p ∉ s := by
          by_contra! none
          exact missing none
        obtain ⟨p,known,absent⟩ := out
        refine ⟨witness true p.1 p.2,(guards_eval true n s _).mpr ?_⟩
        intro q used
        exact (witness_exact (indices_mem.mp known) (indices_mem.mp (sub used)) true p.1 q.1).mpr
          (fun eq => absent ((show q = p from eq) ▸ used))

theorem compatible_exact {n : Nat} {s : List Index} (sub : s ⊆ indices n) (twist : Bool) :
    compatible twist n s = true ↔ twist = false ∨ ¬ indices n ⊆ s :=
  (TwoSAT.solve_eq_true_iff_mem _).trans ((and_iff_right (binary twist n s)).trans (guards_sat sub twist))

theorem transfers_exact {n : Nat} {s t : List Index} (sub : s ⊆ indices n) (allowed : t ⊆ indices n)
    (twist : Bool) : transfers twist n s t = true ↔ t ⊆ s := by
  rw [transfers,JointPivot.implies_spec _ _ (binary twist n s)]
  constructor
  · intro logical p pt
    by_contra absent
    let a := witness twist p.1 p.2
    have yes : (guards twist n s).eval a = true := (guards_eval twist n s a).mpr (fun q seen =>
      (witness_exact (indices_mem.mp (allowed pt)) (indices_mem.mp (sub seen)) twist p.1 q.1).mpr
        (fun eq => absent ((show q = p from eq) ▸ seen)))
    have hit := (guards_eval twist n t a).mp (logical a yes) p pt
    exact (witness_exact (indices_mem.mp (allowed pt)) (indices_mem.mp (allowed pt)) twist p.1 p.1).mp hit rfl
  · intro contained a yes
    exact (guards_eval twist n t a).mpr (fun p used => (guards_eval twist n s a).mp yes p (contained used))

theorem valid_exact (n : Nat) (s : List Index) : valid n s = true ↔ s ⊆ indices n := by
  simp only [valid,List.all_eq_true,decide_eq_true_eq,List.subset_def,indices_mem]

theorem same_feasible_table {n k : Nat} (cap : k < 2*(n+2)) :
    feasibleTable true n k = feasibleTable false n k := by
  funext s
  unfold feasibleTable
  split
  · rename_i admitted
    rw [Bool.and_eq_true] at admitted
    obtain ⟨size,listed⟩ := admitted
    have good := (valid_exact n s).mp listed
    have missing : ¬ indices n ⊆ s := by
      intro incl
      have count := (indices_nodup n).length_le_of_subset incl
      rw [indices_length] at count
      have le := of_decide_eq_true size
      omega
    rw [(compatible_exact good true).mpr (Or.inr missing), (compatible_exact good false).mpr (Or.inl rfl)]
  · rfl

theorem same_entailment_table (n : Nat) : entailmentTable true n = entailmentTable false n := by
  funext s t
  unfold entailmentTable
  split
  · rename_i test
    rw [Bool.and_eq_true] at test
    obtain ⟨ss,tt⟩ := test
    exact Bool.eq_iff_iff.mpr ((transfers_exact ((valid_exact n s).mp ss) ((valid_exact n t).mp tt) true).trans
      (transfers_exact ((valid_exact n s).mp ss) ((valid_exact n t).mp tt) false).symm)
  · rfl

end CanonicalResidual.PinSummary.ExteriorScope.GuardOrder
