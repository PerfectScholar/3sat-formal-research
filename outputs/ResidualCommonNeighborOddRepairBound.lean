import ResidualCommonNeighborOddCycle

namespace CanonicalResidual.SettledCutBarriers.CommonNeighbors

open Cslib.Logic.PL
open CanonicalResidual.NAE.LowOccurrence (Formula)

set_option maxRecDepth 22500
set_option maxHeartbeats 15000000

private def patterned (i : Nat) : Bool := decide (i%4 = 1 ∨ i%4 = 2)

private theorem mod_small_wrap {n v : Nat} (lo : n ≤ v) (hi : v < n+n) :
    v%n = v-n := by
  rw [Nat.mod_eq_sub_mod lo,Nat.mod_eq_of_lt (by omega)]

theorem odd_circulant_sat {n : Nat} (wide : 14 ≤ n) (odd : n%4 = 1) :
    (circulant n).Satisfiable := by
  refine ⟨patterned,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro r used
  obtain ⟨i,hi,b,rfl⟩ := root_triple used
  by_cases inside : i+3<n
  · rw [Nat.mod_eq_of_lt (by omega : i+1<n),Nat.mod_eq_of_lt inside]
    cases b <;> (simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,patterned]; omega)
  · have seam : i+3=n ∨ i+2=n ∨ i+1=n := by omega
    rcases seam with last | last | last
    · rw [Nat.mod_eq_of_lt (by omega : i+1<n),last,Nat.mod_self]
      have first : i%4 = 2 := by omega
      have second : (i+1)%4 = 3 := by omega
      cases b <;> simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,patterned,first,second]
    · rw [Nat.mod_eq_of_lt (by omega : i+1<n),
        mod_small_wrap (by omega : n ≤ i+3) (by omega : i+3<n+n),show i+3-n=1 by omega]
      have first : i%4 = 3 := by omega
      have second : (i+1)%4 = 0 := by omega
      cases b <;> simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,patterned,first,second]
    · rw [last,Nat.mod_self,mod_small_wrap (by omega : n ≤ i+3) (by omega : i+3<n+n),
        show i+3-n=2 by omega]
      cases b <;> simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,patterned]

theorem odd_circulant_obstruction {n : Nat} (wide : 14 ≤ n) (odd : n%4 = 1) :
    (circulant n).Satisfiable ∧ probe (circulant n) = none ∧
      ∀ tags : List Tag,(∀ t ∈ tags,t.1<n) →
        (∃ t : Tag,t.1<n ∧ t ∉ tags) → CNF.Satisfiable (tags.map (demand n)) := by
  refine ⟨odd_circulant_sat wide odd,odd_cycle_probe_none wide (by omega),?_⟩
  intro tags live missing
  obtain ⟨t,inside,absent⟩ := missing
  exact proper_demand_subset_sat (by omega) (by omega) live t inside absent

def defect (n : Nat) (a : Nat → Bool) (i : Nat) : Prop := a i = a ((i+1)%n)

private theorem defect_before_gap {n : Nat} {a : Nat → Bool} (model : (circulant n).eval a = true)
    {i : Nat} (hi : i<n) (next : ¬ defect n a ((i+1)%n)) (later : ¬ defect n a ((i+2)%n)) :
    ¬ defect n a i := by
  intro same
  have on := (CNF.eval_eq_true_iff ..).mp model _ (sourceRow_mem (t := (i,!a i)) hi)
  change a i = a ((i+1)%n) at same
  change a ((i+1)%n) ≠ a ((((i+1)%n)+1)%n) at next
  change a ((i+2)%n) ≠ a ((((i+2)%n)+1)%n) at later
  rw [Nat.mod_add_mod,Nat.add_assoc] at next later
  cases zi : a i <;> cases z1 : a ((i+1)%n) <;> cases z2 : a ((i+2)%n) <;> cases z3 : a ((i+3)%n) <;>
    simp_all [sourceRow,Clause.eval_cons,Clause.eval_nil,Literal.eval]

private theorem defect_or_next {n : Nat} {a : Nat → Bool} (pos : 0 < n) (odd : n%2 = 1)
    (model : (circulant n).eval a = true) {i : Nat} (hi : i < n) :
    defect n a i ∨ defect n a ((i+1)%n) := by
  classical
  by_contra absent
  have zero := not_or.mp absent
  let walk (k : Nat) := (i+k)%n
  have step (k : Nat) : (walk k+1)%n = walk (k+1) := by
    simp [walk,Nat.mod_add_mod,Nat.add_assoc]
  have jump (k : Nat) : (walk k+2)%n = walk (k+2) := by
    simp [walk,Nat.mod_add_mod,Nat.add_assoc]
  have backward (k : Nat) (later : ¬ defect n a (walk (k+1))) (last : ¬ defect n a (walk (k+2))) :
      ¬ defect n a (walk k) := by
    apply defect_before_gap model (Nat.mod_lt _ pos)
    · rwa [step]
    · rwa [jump]
  have periodic (k : Nat) : walk (n+k) = walk k := by
    unfold walk
    rw [show i+(n+k) = (i+k)+n by omega,Nat.add_mod_right]
  have tail (d : Nat) (cap : d ≤ n) :
      ¬ defect n a (walk (n-d)) ∧ ¬ defect n a (walk (n-d+1)) := by
    induction d with
    | zero => simpa [periodic,walk,Nat.mod_eq_of_lt hi] using zero
    | succ d ih =>
      have prior := ih (by omega)
      have one : n-(d+1)+1 = n-d := by omega
      have two : n-(d+1)+2 = n-d+1 := by omega
      have first : ¬ defect n a (walk (n-(d+1)+1)) := one.symm ▸ prior.1
      have second : ¬ defect n a (walk (n-(d+1)+2)) := two.symm ▸ prior.2
      exact ⟨backward (n-(d+1)) first second,first⟩
  have none (v : Nat) (live : v<n) : ¬ defect n a v := by
    let k := (v+(n-i))%n
    have small : k<n := Nat.mod_lt _ pos
    have destination : walk k = v := by
      unfold walk k
      rw [Nat.add_mod_mod,show i+(v+(n-i))=v+n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt live]
    have blocked := (tail (n-k) (by omega)).1
    rw [show n-(n-k)=k by omega,destination] at blocked
    exact blocked
  apply no_odd_stride_coloring (n := n) (stride := 1) (length := n) pos odd (by simp)
  refine ⟨a,fun v live => ?_⟩
  have gap := none v live
  unfold defect at gap
  cases first : a v <;> cases second : a ((v+1)%n) <;> simp_all

def demands (n : Nat) : Finset Tag := (Finset.range n).product {false,true}

theorem bounded_demands_satisfiable {n : Nat} (pos : 0 < n) (odd : n%2 = 1)
    {tags : List Tag} (indices : ∀ t ∈ tags,t.1<n) (small : tags.length < 2*n) :
    CNF.Satisfiable (tags.map (demand n)) := by
  have missing : ∃ t : Tag,t.1<n ∧ t ∉ tags := by
    by_contra complete
    have inclusion : demands n ⊆ tags.toFinset := by
      intro t ht
      obtain ⟨range,_⟩ := Finset.mem_product.mp ht
      exact List.mem_toFinset.mpr (Classical.byContradiction (fun no => complete ⟨t,Finset.mem_range.mp range,no⟩))
    have count := Finset.card_le_card inclusion
    have size : (demands n).card = 2*n := by simp [demands,Finset.card_product,Nat.mul_comm]
    have cap := List.toFinset_card_le tags
    omega
  obtain ⟨cut,live,absent⟩ := missing
  exact proper_demand_subset_sat pos odd indices cut live absent

theorem linear_omissions {n : Nat} (pos : 0 < n) (odd : n%2 = 1) {a : Nat → Bool}
    (model : (circulant n).eval a = true) (kept : Finset Tag)
    (pass : ∀ t ∈ kept,(demand n t).eval a = true) :
    n ≤ 2*(demands n \ kept).card := by
  classical
  let bad := (Finset.range n).filter (defect n a)
  let good := Finset.range n \ bad
  have inRange : bad ⊆ Finset.range n := Finset.filter_subset ..
  have total : good.card + bad.card = n := by
    change (Finset.range n \ bad).card + bad.card = n
    rw [Finset.card_sdiff_add_card_eq_card inRange,Finset.card_range]
  have good_le_bad : good.card ≤ bad.card := by
    apply Finset.card_le_card_of_injOn (fun v : Nat => (v+1)%n)
    · intro v member
      have ⟨inside,clean⟩ := Finset.mem_sdiff.mp member
      have hv := Finset.mem_range.mp inside
      have no : ¬ defect n a v := fun h => clean (Finset.mem_filter.mpr ⟨inside,h⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ pos),
        (defect_or_next pos odd model hv).resolve_left no⟩
    · intro u hu v hv equal
      have ul := Finset.mem_range.mp (Finset.mem_sdiff.mp hu).1
      have vl := Finset.mem_range.mp (Finset.mem_sdiff.mp hv).1
      have modEq : u+1 ≡ v+1 [MOD n] := equal
      simpa only [Nat.ModEq,Nat.mod_eq_of_lt ul,Nat.mod_eq_of_lt vl] using Nat.ModEq.add_right_cancel' 1 modEq
  have defect_le_drops : bad.card ≤ (demands n \ kept).card := by
    apply Finset.card_le_card_of_injOn (fun i : Nat => (i,!a i))
    · intro i hi
      obtain ⟨listed,repeated⟩ := Finset.mem_filter.mp hi
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_product.mpr ⟨listed,by cases a i <;> simp⟩,?_⟩
      intro included
      have violated := pass (i,!a i) included
      unfold defect at repeated
      cases h : a i <;> simp_all [demand,Clause.eval_cons,Clause.eval_nil,Literal.eval]
    · intro i _ j _ eq
      exact congrArg Prod.fst eq
  omega

#print axioms odd_circulant_sat
#print axioms odd_circulant_obstruction
#print axioms bounded_demands_satisfiable
#print axioms linear_omissions

end CanonicalResidual.SettledCutBarriers.CommonNeighbors
