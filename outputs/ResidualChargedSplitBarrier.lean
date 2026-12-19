import ResidualChargedSplits
import ResidualResolution

/-! Two distinct connected children of size n-1 defeat every fixed power budget. -/
namespace CanonicalResidual.ChargedSplits

open BatchSeparators (childMenu residual)
open scoped BigOperators

private theorem successor_power_bound (m d : Nat) : (m+1)^d*(m-d) ≤ m^(d+1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    by_cases fits : d+1 ≤ m
    · let rest := m-(d+1)
      have same : m-d = rest+1 := by dsimp [rest]; omega
      have small : rest ≤ m := Nat.sub_le ..
      have step : (m+1)*rest ≤ m*(m-d) := by
        rw [same,Nat.mul_succ,Nat.add_mul,Nat.one_mul]
        exact Nat.add_le_add_left small _
      calc
        _ = (m+1)^d*((m+1)*rest) := by rw [pow_succ,Nat.mul_assoc]
        _ ≤ (m+1)^d*(m*(m-d)) := Nat.mul_le_mul_left _ step
        _ = ((m+1)^d*(m-d))*m := by ring
        _ ≤ m^(d+1)*m := Nat.mul_le_mul_right _ ih
        _ = _ := rfl
    · have empty : m-(d+1) = 0 := by omega
      simp [empty]

theorem two_powers_exceed {m d : Nat} (large : 2*d < m) : (m+1)^d < 2*m^d := by
  by_contra low
  have half : m < 2*(m-d) := by omega
  have positive : 0 < m^d := Nat.pow_pos (by omega)
  have index : m^d*m < m^d*(2*(m-d)) := Nat.mul_lt_mul_of_pos_left half positive
  have demand : (2*m^d)*(m-d) ≤ (m+1)^d*(m-d) := Nat.mul_le_mul_right _ (Nat.le_of_not_gt low)
  have previous := successor_power_bound m d
  rw [pow_succ] at previous
  rw [show m^d*(2*(m-d)) = (2*m^d)*(m-d) by ring] at index
  exact (Nat.not_lt_of_ge (demand.trans previous)) index

theorem two_children_charge_le {weight price : Key → Nat} {f g h : Key} {D : Finset Nat}
    (left : g ∈ childMenu f D) (right : h ∈ childMenu f D) (different : g ≠ h)
    (paid : Affordable weight price f D) : price f + weight g + weight h ≤ weight f := by
  have both : ({g,h} : Finset Key) ⊆ childMenu f D := by
    intro key here
    rcases Finset.mem_insert.mp here with rfl | tail
    · exact left
    · obtain rfl := Finset.mem_singleton.mp tail
      exact right
  have sum := Finset.sum_le_sum_of_subset (f := weight) both
  rw [Finset.sum_insert (by simpa using different),Finset.sum_singleton] at sum
  unfold Affordable at paid
  omega

theorem oversized_children {f g h : Key} {D : Finset Nat} {degree m : Nat}
    (parent : (vars f).card = m+1) (first : (vars g).card = m) (second : (vars h).card = m)
    (left : g ∈ childMenu f D) (right : h ∈ childMenu f D) (different : g ≠ h)
    (large : 2*degree < m) : ¬ Affordable (powerWeight degree) (fun _ => 1) f D := by
  intro paid
  have sum := two_children_charge_le left right different paid
  have enough : 1 ≤ m^degree := Nat.succ_le_of_lt (Nat.pow_pos (by omega))
  have enoughParent : 1 ≤ (m+1)^degree := Nat.succ_le_of_lt (Nat.pow_pos (by omega))
  simp only [powerWeight,parent,first,second,max_eq_right enough,max_eq_right enoughParent] at sum
  have tooMuch := two_powers_exceed large
  omega

/-! The input uses name 0 as a switch and paired ternary clauses sharing names 1 and 2. -/
namespace Example

def wing (i : Nat) (b : Bool) : Row := {(1,b),(2,b),(i+3,b)}

def backbone (n : Nat) : Key := (Finset.range n).biUnion fun i => {wing i false,wing i true}

def binary (b : Bool) : Row := {(1,true),(2,!b)}

def gates : Key := {{(0,true),(1,true),(2,true)},{(0,false),(1,true),(2,false)}}

def input (n : Nat) : Key := backbone n ∪ gates

def branch (n : Nat) (b : Bool) : Key := insert (binary b) (backbone n)

private theorem mem_backbone {n : Nat} {r : Row} : r ∈ backbone n ↔ ∃ i < n, ∃ b : Bool, r = wing i b := by
  simp only [backbone,Finset.mem_biUnion,Finset.mem_range,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨i,hi,h | h⟩
    · exact ⟨i,hi,false,h⟩
    · exact ⟨i,hi,true,h⟩
  · rintro ⟨i,hi,b,rfl⟩
    cases b
    · exact ⟨i,hi,Or.inl rfl⟩
    · exact ⟨i,hi,Or.inr rfl⟩

private theorem wing_size (i : Nat) (b : Bool) : (wing i b).card = 3 := by
  simp [wing,Finset.card_insert_of_notMem]

private theorem binary_size (b : Bool) : (binary b).card = 2 := by simp [binary,Finset.card_insert_of_notMem]

private def support (n : Nat) : Finset Nat := insert 1 (insert 2 ((Finset.range n).image (·+3)))

private theorem support_card (n : Nat) : (support n).card = n+2 := by
  have high (x : Nat) (h : x ∈ (Finset.range n).image (·+3)) : 3 ≤ x := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    omega
  have no2 : 2 ∉ (Finset.range n).image (·+3) := fun h => by have := high 2 h; omega
  have no1 : 1 ∉ insert 2 ((Finset.range n).image (·+3)) := by
    intro h
    rcases Finset.mem_insert.mp h with impossible | h
    · omega
    · have := high 1 h
      omega
  unfold support
  rw [Finset.card_insert_of_notMem no1,Finset.card_insert_of_notMem no2,
    Finset.card_image_of_injective _ (show Function.Injective (· + 3 : Nat → Nat) from fun _ _ eq => Nat.add_right_cancel eq),
    Finset.card_range]

private theorem wing_support {i n : Nat} (listed : i < n) {v : Nat} {b s : Bool}
    (lit : (v,s) ∈ wing i b) : v ∈ support n := by
  simp only [wing,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at lit
  rcases lit with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr listed,rfl⟩))

private theorem vars_backbone {n : Nat} (positive : 0 < n) : vars (backbone n) = support n := by
  ext v
  constructor
  · intro seen
    obtain ⟨r,listed,s,lit⟩ := mem_vars.mp seen
    obtain ⟨i,hi,b,rfl⟩ := mem_backbone.mp listed
    exact wing_support hi lit
  · intro seen
    have lift (i : Nat) (hi : i < n) {w : Nat} (lit : (w,true) ∈ wing i true) : w ∈ vars (backbone n) :=
      mem_vars.mpr ⟨_,mem_backbone.mpr ⟨i,hi,true,rfl⟩,true,lit⟩
    rcases Finset.mem_insert.mp seen with rfl | tail
    · exact lift 0 positive (by simp [wing])
    rcases Finset.mem_insert.mp tail with rfl | extra
    · exact lift 0 positive (by simp [wing])
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp extra
      exact lift i (Finset.mem_range.mp hi) (by simp [wing])

theorem branch_vars {n : Nat} (positive : 0 < n) (b : Bool) : vars (branch n b) = support n := by
  ext v
  constructor
  · intro seen
    obtain ⟨r,present,s,lit⟩ := mem_vars.mp seen
    rcases Finset.mem_insert.mp present with rfl | old
    · simp only [binary,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at lit
      rcases lit with ⟨rfl,_⟩ | ⟨rfl,_⟩
      · exact Finset.mem_insert_self ..
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
    · rw [← vars_backbone positive]
      exact mem_vars.mpr ⟨r,old,s,lit⟩
  · intro included
    rw [← vars_backbone positive] at included
    exact BatchSeparators.active_mono (fun _ h => Finset.mem_insert_of_mem h) included

theorem input_vars {n : Nat} (positive : 0 < n) : vars (input n) = insert 0 (support n) := by
  ext v
  constructor
  · intro seen
    obtain ⟨r,listed,s,lit⟩ := mem_vars.mp seen
    rcases Finset.mem_union.mp listed with base | arm
    · apply Finset.mem_insert_of_mem
      rw [← vars_backbone positive]
      exact mem_vars.mpr ⟨r,base,s,lit⟩
    · simp only [gates,Finset.mem_insert,Finset.mem_singleton] at arm
      rcases arm with rfl | rfl <;>
        simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at lit <;>
        rcases lit with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp [support]
  · intro listed
    rcases Finset.mem_insert.mp listed with rfl | elsewhere
    · exact mem_vars.mpr ⟨_,Finset.mem_union_right _ (show ({(0,true),(1,true),(2,true)} : Row) ∈ gates by simp [gates]),true,by simp⟩
    · rw [← vars_backbone positive] at elsewhere
      exact BatchSeparators.active_mono (fun _ h => Finset.mem_union_left _ h) elsewhere

private theorem zero_off_support (n : Nat) : 0 ∉ support n := by
  simp [support,Finset.mem_image]

private theorem backbone_no_pivot {n : Nat} {r : Row} (listed : r ∈ backbone n) (b : Bool) :
    (0,b) ∉ r := by
  obtain ⟨i,hi,s,rfl⟩ := mem_backbone.mp listed
  exact fun seen => zero_off_support n (wing_support hi seen)

private theorem untouched_input (n : Nat) : untouched (input n) 0 = backbone n := by
  have old : untouched (backbone n) 0 = backbone n :=
    Finset.filter_true_of_mem (fun _ listed => ⟨backbone_no_pivot listed true,backbone_no_pivot listed false⟩)
  have noGate : untouched gates 0 = ∅ := by decide
  unfold untouched input
  rw [Finset.filter_union]
  change untouched (backbone n) 0 ∪ untouched gates 0 = backbone n
  simp only [old,noGate,Finset.union_empty]

private theorem side_input (n : Nat) (b : Bool) : side (input n) 0 b = {binary (!b)} := by
  have empty : (backbone n).filter (fun r => (0,b) ∈ r ∧ (0,!b) ∉ r) = ∅ :=
    Finset.filter_false_of_mem (fun _ listed found => backbone_no_pivot listed b found.1)
  have gateSide : side gates 0 b = {binary (!b)} := by cases b <;> decide
  unfold side input
  rw [Finset.filter_union,empty,Finset.empty_union]
  exact gateSide

theorem project_input (n : Nat) : project (input n) 0 = backbone n := by
  have noNew : resolvents (input n) 0 = ∅ := by
    unfold resolvents
    rw [side_input n true,side_input n false]
    decide
  simp only [project,untouched_input,noNew,Finset.union_empty]

theorem eliminate_input (n : Nat) : eliminate (input n) 0 = backbone n := by
  unfold eliminate
  rw [project_input]
  apply Finset.filter_true_of_mem
  intro r listed ⟨q,other,proper⟩
  obtain ⟨i,_,s,rfl⟩ := mem_backbone.mp listed
  obtain ⟨j,_,t,rfl⟩ := mem_backbone.mp other
  have smaller := Finset.card_lt_card proper
  rw [wing_size,wing_size] at smaller
  omega

private theorem restrict_input (n : Nat) (b : Bool) : restrict (input n) 0 b = branch n b := by
  have away : 0 ∉ vars (backbone n) := by
    intro seen
    obtain ⟨r,hr,s,lit⟩ := mem_vars.mp seen
    obtain ⟨i,hi,sign,rfl⟩ := mem_backbone.mp hr
    exact zero_off_support n (wing_support hi lit)
  have pinned : restrict gates 0 b = {binary b} := by cases b <;> decide
  rw [input,restrict_union,restrict_absent _ _ _ away,pinned]
  ext r
  simp [branch,or_comm]

private theorem binary_not_backbone (n : Nat) (b : Bool) : binary b ∉ backbone n := by
  intro seen
  obtain ⟨i,_,s,same⟩ := mem_backbone.mp seen
  have cards := congrArg Finset.card same
  rw [binary_size,wing_size] at cards
  omega

theorem branches_distinct (n : Nat) : branch n false ≠ branch n true := by
  intro same
  have original : binary false ∈ branch n false := Finset.mem_insert_self ..
  have later : binary false ∈ branch n true := same ▸ original
  exact (Finset.mem_insert.mp later).elim (by decide : binary false ≠ binary true) (binary_not_backbone _ _)

theorem branch_no_units (n : Nat) (b : Bool) : ∀ r ∈ branch n b, 2 ≤ r.card := by
  intro r listed
  rcases Finset.mem_insert.mp listed with rfl | base
  · rw [binary_size]
  · obtain ⟨i,_,s,rfl⟩ := mem_backbone.mp base
    rw [wing_size]
    decide

def flipRow (r : Row) : Row := r.image fun l => (l.1,!l.2)

private theorem flip_card (r : Row) : (flipRow r).card = r.card := by
  unfold flipRow
  apply Finset.card_image_of_injective
  rintro ⟨x,b⟩ ⟨y,c⟩ equality
  obtain ⟨same,sign⟩ := Prod.mk.inj equality
  change x = y at same
  change (!b) = (!c) at sign
  subst y
  cases b <;> cases c <;> simp_all

theorem global_flip_does_not_merge (n : Nat) : (branch n false).image flipRow ≠ branch n true := by
  intro equal
  have seen : binary true ∈ (branch n false).image flipRow := equal.symm ▸ Finset.mem_insert_self ..
  obtain ⟨r,old,flipped⟩ := Finset.mem_image.mp seen
  rcases Finset.mem_insert.mp old with rfl | base
  · exact (by decide : flipRow (binary false) ≠ binary true) flipped
  · obtain ⟨i,_,s,rfl⟩ := mem_backbone.mp base
    have size := congrArg Finset.card flipped
    rw [flip_card,wing_size,binary_size] at size
    omega

private theorem shared_name (n : Nat) (b : Bool) {r : Row} (listed : r ∈ branch n b) :
    ∃ s : Bool, (1,s) ∈ r := by
  rcases Finset.mem_insert.mp listed with rfl | base
  · exact ⟨true,by simp [binary]⟩
  · obtain ⟨i,_,c,rfl⟩ := mem_backbone.mp base
    exact ⟨c,by simp [wing]⟩

private theorem no_empty (n : Nat) (b : Bool) : (∅ : Row) ∉ branch n b := by
  intro found
  obtain ⟨s,impossible⟩ := shared_name n b found
  exact Finset.notMem_empty _ impossible

private theorem component_of_shared {f : Key} {v : Nat} (active : v ∈ vars f)
    (all : ∀ r ∈ f, ∃ s : Bool, (v,s) ∈ r) : vars f ∈ Components.blocks f := by
  let region := Separator.component f ∅ v
  have inRegion : v ∈ region := Separator.component_seed _ _ _
  have listed : region ∈ Components.blocks f := Finset.mem_image.mpr ⟨v,active,rfl⟩
  have full : vars f = region := by
    apply Finset.Subset.antisymm ?_ (Components.block_within listed)
    intro w here
    obtain ⟨r,known,c,lit⟩ := mem_vars.mp here
    obtain ⟨s,on⟩ := all r known
    rw [← Components.vars_part listed]
    exact mem_vars.mpr ⟨r,mem_touched.mpr ⟨known,(v,s),on,inRegion⟩,c,lit⟩
  exact full.symm ▸ listed

private theorem full_part {f : Key} {v : Nat} (active : v ∈ vars f)
    (all : ∀ r ∈ f, ∃ s : Bool, (v,s) ∈ r) : Components.part f (vars f) = f := by
  ext r
  refine ⟨fun h => (mem_touched.mp h).1,fun h => ?_⟩
  obtain ⟨s,lit⟩ := all r h
  exact mem_touched.mpr ⟨h,(v,s),lit,active⟩

theorem branch_in_menu (n : Nat) (b : Bool) : branch n b ∈ childMenu (input n) {0} := by
  let bits : Finset Nat := if b then {0} else ∅
  have child : residual (input n) {0} bits = branch n b :=
    (BatchSeparators.residual_single (input n) 0 b).trans (restrict_input n b)
  have legal : bits ∈ BatchSeparators.legalBoundaryPhases (input n) {0} := by
    apply BatchSeparators.mem_legalBoundaryPhases.mpr
    refine ⟨Finset.mem_powerset.mpr ?_,?_⟩
    · cases b <;> simp [bits]
    · rw [child]
      exact no_empty n b
  have hub : 1 ∈ vars (branch n b) := mem_vars.mpr
    ⟨binary b,Finset.mem_insert_self ..,true,by simp [binary]⟩
  have listed : vars (branch n b) ∈ Components.blocks (branch n b) :=
    component_of_shared hub (fun _ => shared_name n b)
  unfold childMenu
  refine Finset.mem_biUnion.mpr ⟨BatchSeparators.phaseChildren (input n) {0} bits,Finset.mem_image.mpr ⟨bits,legal,rfl⟩,?_⟩
  unfold BatchSeparators.phaseChildren
  dsimp only [id_eq]
  rw [child]
  exact Finset.mem_image.mpr ⟨_,listed,full_part hub (fun _ => shared_name n b)⟩

theorem input_card {n : Nat} (positive : 0 < n) : (vars (input n)).card = n+2+1 := by
  rw [input_vars positive,Finset.card_insert_of_notMem (zero_off_support n),support_card]

theorem branch_card {n : Nat} (positive : 0 < n) (b : Bool) : (vars (branch n b)).card = n+2 := by
  rw [branch_vars positive,support_card]

theorem power_budget_fails {n degree : Nat} (positive : 0 < n) (large : 2*degree < n+2) :
    ¬ Affordable (powerWeight degree) (fun _ => 1) (input n) {0} :=
  oversized_children (input_card positive) (branch_card positive false) (branch_card positive true)
    (branch_in_menu n false) (branch_in_menu n true) (branches_distinct n) large

theorem cardinality_budget_recurrence (weight : Nat → Nat) {n : Nat} (positive : 0 < n)
    (paid : Affordable (fun f => weight (vars f).card) (fun _ => 1) (input n) {0}) :
    1+2*weight (n+2) ≤ weight (n+3) := by
  have bound := two_children_charge_le (branch_in_menu n false) (branch_in_menu n true) (branches_distinct n) paid
  simp only [input_card positive,branch_card positive] at bound
  rw [show n+2+1 = n+3 by omega] at bound
  omega

theorem uniform_cardinality_budget_exponential (weight : Nat → Nat)
    (pays : ∀ n, 0 < n → Affordable (fun f => weight (vars f).card) (fun _ => 1) (input n) {0})
    (j : Nat) : 2^j ≤ weight (j+4) := by
  induction j with
  | zero =>
    have step := cardinality_budget_recurrence weight (by decide : 0 < 1) (pays 1 (by decide))
    change 1 + 2 * weight 3 ≤ weight 4 at step
    change 1 ≤ weight 4
    omega
  | succ j ih =>
    have positive : 0 < j+2 := by omega
    have step := cardinality_budget_recurrence weight positive (pays (j+2) positive)
    rw [show j+2+2 = j+4 by omega, show j+2+3 = j+1+4 by omega] at step
    rw [pow_succ,Nat.mul_comm (2^j) 2]
    exact (Nat.mul_le_mul_left _ ih).trans (by omega)

end Example
end CanonicalResidual.ChargedSplits

#print axioms CanonicalResidual.ChargedSplits.two_powers_exceed
#print axioms CanonicalResidual.ChargedSplits.Example.branch_in_menu
#print axioms CanonicalResidual.ChargedSplits.Example.global_flip_does_not_merge
#print axioms CanonicalResidual.ChargedSplits.Example.power_budget_fails
#print axioms CanonicalResidual.ChargedSplits.Example.uniform_cardinality_budget_exponential
#print axioms CanonicalResidual.ChargedSplits.Example.eliminate_input
