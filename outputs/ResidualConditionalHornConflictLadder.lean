import ResidualConditionalHornFeedbackLoop

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Ladder

open Cslib.Logic.PL

set_option maxRecDepth 19500
set_option maxHeartbeats 2800000

def ports (n : Nat) : Names := (List.range n).map (fun i => 2*i)

def carry (i : Nat) : Nat := 2*i+1

def link (i : Nat) : Row := [(carry i,false),(2*i,false),(carry (i+1),true)]

/-- Propagate a conjunction of the even input names through odd auxiliary names. -/
def source (n : Nat) : Rows :=
  [(carry 0,true)] :: ((List.range n).map link ++ [[(carry n,false)]])

theorem source_horn_width (n : Nat) : (source n).IsHorn ∧ WidthThree (source n) := by
  have rows (r : Row) (used : r ∈ source n) : r.IsHorn ∧ r.length ≤ 3 := by
    rcases List.mem_cons.mp used with rfl | other
    · simp [Clause.IsHorn]
    · rcases List.mem_append.mp other with middle | final
      · obtain ⟨i,_,rfl⟩ := List.mem_map.mp middle
        simp [Clause.IsHorn,link]
      · obtain rfl := List.mem_singleton.mp final
        simp [Clause.IsHorn]
  exact ⟨fun r hr => (rows r hr).1,fun r hr => (rows r hr).2⟩

def lift (a : Nat → Bool) (v : Nat) : Bool :=
  if v % 2 = 0 then a (2*(v/2)) else (List.range (v/2)).all (fun i => a (2*i))

private theorem lift_input (a : Nat → Bool) (i : Nat) : lift a (2*i) = a (2*i) := by
  have rem : (2*i)%2 = 0 := by omega
  have div : (2*i)/2 = i := by omega
  simp [lift,rem,div]

private theorem lift_carry (a : Nat → Bool) (i : Nat) :
    lift a (carry i) = (List.range i).all (fun j => a (2*j)) := by
  have rem : (carry i)%2 = 1 := by unfold carry; omega
  have div : (carry i)/2 = i := by unfold carry; omega
  simp [lift,rem,div]

theorem projection_exact (n : Nat) (a : Nat → Bool) :
    Extends (source n) (ports n) a ↔ ∃ i < n,a (2*i) = false := by
  constructor
  · rintro ⟨b,checked,agrees⟩
    by_contra! all
    have test := (CNF.eval_eq_true_iff ..).mp checked
    have pin (i : Nat) (hi : i < n) : b (2*i) = true := by
      have seen : 2*i ∈ ports n := List.mem_map_of_mem (List.mem_range.mpr hi)
      exact (agrees _ seen).trans (Bool.eq_true_of_not_eq_false (all i hi))
    have carried (i : Nat) (hi : i ≤ n) : b (carry i) = true := by
      induction i with
      | zero => simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval] using test _ List.mem_cons_self
      | succ i ih =>
        have row : link i ∈ source n := List.mem_cons_of_mem _ (List.mem_append_left _
          (List.mem_map_of_mem (List.mem_range.mpr hi)))
        have result := test _ row
        simpa [link,Clause.eval_cons,Clause.eval_nil,Literal.eval,ih (by omega),pin i hi] using result
    have final : [(carry n,false)] ∈ source n :=
      List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
    have rejected := test _ final
    simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,carried n le_rfl] at rejected
  · rintro ⟨i,hi,off⟩
    refine ⟨lift a,(CNF.eval_eq_true_iff ..).mpr ?_,?_⟩
    · intro r used
      rcases List.mem_cons.mp used with rfl | other
      · simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,lift_carry]
      · rcases List.mem_append.mp other with middle | final
        · obtain ⟨j,_,rfl⟩ := List.mem_map.mp middle
          have step : lift a (carry (j+1)) = (lift a (carry j) && a (2*j)) := by
            rw [lift_carry,lift_carry,List.range_succ,List.all_append]
            simp
          rw [link]
          simp only [Clause.eval_cons,Clause.eval_nil,Literal.eval,lift_input,step]
          cases u : lift a (carry j) <;> cases v : a (2*j) <;> simp_all
        · obtain rfl := List.mem_singleton.mp final
          have empty : lift a (carry n) = false := by
            rw [lift_carry]
            apply Bool.eq_false_of_not_eq_true
            intro yes
            exact Bool.noConfusion (off.symm.trans (List.all_eq_true.mp yes i (List.mem_range.mpr hi)))
          simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,empty]
    · intro v used
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp used
      exact lift_input a j

def allTrue (n : Nat) : List Lit := readPins (ports n) (fun _ => true)

theorem full_conflict (n : Nat) : ¬ Feasible (source n) (allTrue n) := by
  rintro ⟨a,keeps,model⟩
  obtain ⟨i,hi,off⟩ := (projection_exact n (fun _ => true)).mp ⟨a,model,fun v used =>
    keeps (v,true) (List.mem_map_of_mem used)⟩
  cases off

theorem deletion_extends {n : Nat} {l : Lit} (seen : l ∈ allTrue n) :
    Feasible (source n) (without (allTrue n) l) := by
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp seen
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
  let a : Nat → Bool := fun v => v != 2*i
  obtain ⟨b,model,agree⟩ := (projection_exact n a).mpr ⟨i,List.mem_range.mp hi,by simp [a]⟩
  refine ⟨b,?_,model⟩
  intro l used
  obtain ⟨source,other⟩ := mem_without.mp used
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp source
  apply (agree v hv).trans
  have apart : v ≠ 2*i := fun eq => other (by simp [eq])
  simp [a,apart]

theorem infeasible_subset_has_all_ports {n : Nat} {pins : List Lit}
    (sub : pins ⊆ allTrue n) (no : ¬ Feasible (source n) pins) : allTrue n ⊆ pins := by
  intro l seen
  by_contra missing
  obtain ⟨a,keeps,model⟩ := deletion_extends seen
  exact no ⟨a,fun k hk => keeps k (mem_without.mpr ⟨sub hk,fun eq => missing (eq ▸ hk)⟩),model⟩

theorem infeasible_subset_length {n : Nat} {pins : List Lit}
    (sub : pins ⊆ allTrue n) (no : ¬ Feasible (source n) pins) : n ≤ pins.length := by
  have portDistinct : (ports n).Nodup := by
    apply List.Nodup.map
    · intro a b equal
      change 2*a = 2*b at equal
      omega
    · exact List.nodup_range
  have distinct : (allTrue n).Nodup := by
    apply List.Nodup.map
    · intro a b eq; exact congrArg Prod.fst eq
    · exact portDistinct
  simpa [allTrue,readPins,ports] using distinct.length_le_of_subset (infeasible_subset_has_all_ports sub no)

theorem source_size (n : Nat) : (source n).length = n + 2 := by
  simp [source]

theorem equivalent_cnf_has_wide_clause {n : Nat} {g : Rows}
    (exactProjection : ∀ a,g.eval a = true ↔ Extends (source n) (ports n) a) :
    ∃ r ∈ g,n ≤ r.length := by
  let full : Nat → Bool := fun _ => true
  have rejected : ¬ g.eval full = true := by
    intro yes
    obtain ⟨i,_,off⟩ := (projection_exact n full).mp ((exactProjection full).mp yes)
    cases off
  have badRow : ∃ r ∈ g,r.eval full ≠ true := by
    by_contra! no
    exact rejected ((CNF.eval_eq_true_iff ..).mpr no)
  obtain ⟨r,used,off⟩ := badRow
  have entire : ports n ⊆ r.map Prod.fst := by
    intro v seen
    by_contra absent
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp seen
    let a : Nat → Bool := fun v => v != 2*i
    have yes := (exactProjection a).mpr ((projection_exact n a).mpr
      ⟨i,List.mem_range.mp hi,by simp [a]⟩)
    have same : r.eval a = r.eval full := by
      apply Clause.eval_congr
      intro l live
      have diff : l.1 ≠ 2*i := fun eq => absent (eq ▸ List.mem_map_of_mem live)
      simp [a,full,diff]
    exact off (same ▸ (CNF.eval_eq_true_iff ..).mp yes r used)
  have nd : (ports n).Nodup := by
    apply List.Nodup.map
    · intro a b equal
      change 2*a = 2*b at equal
      omega
    · exact List.nodup_range
  exact ⟨r,used,by simpa [ports] using nd.length_le_of_subset entire⟩

#print axioms source_size
#print axioms equivalent_cnf_has_wide_clause
#print axioms source_horn_width
#print axioms projection_exact
#print axioms full_conflict
#print axioms deletion_extends
#print axioms infeasible_subset_length

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Ladder
