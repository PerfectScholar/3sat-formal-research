import ResidualPhaseRelativeBorderObstruction

/-! Tautological width-three clauses can fuse semantically independent pairs. -/
namespace CanonicalResidual.ProjectionWidth.RelativeBorder.Obstruction

open Cslib.Logic.PL Cslib.Complexity
open HullSplit (row repeated)
open TwoTerminal (localRows)

def padding (n : Nat) : CNF Nat :=
  (List.range (3*n)).flatMap fun u => (List.range (3*n)).map (link u)

def padded (n : Nat) : CNF Nat := repeated n ++ padding n

theorem mem_repeated {n : Nat} {r : Clause Nat} :
    r ∈ repeated n ↔ ∃ i < n, ∃ bit : Bool, r = row i bit := by
  constructor
  · intro used
    obtain ⟨i,hi,hered⟩ := List.mem_flatMap.mp used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hered
    exact hered.elim (fun eq => ⟨i,List.mem_range.mp hi,true,eq⟩) (fun eq => ⟨i,List.mem_range.mp hi,false,eq⟩)
  · rintro ⟨i,hi,bit,rfl⟩
    exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,by cases bit <;> simp⟩

private theorem mem_padding {n : Nat} {r : Clause Nat} :
    r ∈ padding n ↔ ∃ u < 3*n, ∃ v < 3*n, r = link u v := by
  simp only [padding,List.mem_flatMap,List.mem_range,List.mem_map]
  constructor <;> rintro ⟨u,hu,v,hv,eq⟩ <;> exact ⟨u,hu,v,hv,eq.symm⟩

theorem padded_link {n u v : Nat} (hu : u < 3*n) (hv : v < 3*n) : link u v ∈ padded n :=
  List.mem_append_right _ (mem_padding.mpr ⟨u,hu,v,hv,rfl⟩)

theorem padded_width (n : Nat) : ∀ r ∈ padded n, r.length = 3 := by
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · obtain ⟨i,_,b,rfl⟩ := mem_repeated.mp h
    rfl
  · obtain ⟨u,_,v,_,rfl⟩ := mem_padding.mp h
    rfl

theorem padded_names {n v : Nat} : v ∈ (padded n).distinctVars ↔ v < 3*n := by
  constructor
  · intro hv
    obtain ⟨r,hr,bit,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp hv)
    rcases List.mem_append.mp hr with base | connected
    · obtain ⟨i,hi,b,rfl⟩ := mem_repeated.mp base
      have grp := row_group hl
      change v / 3 = i at grp
      omega
    · obtain ⟨u,hu,w,hw,rfl⟩ := mem_padding.mp connected
      simp only [link,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hl
      rcases hl with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> assumption
  · intro h
    exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨_,padded_link h h,true,List.mem_cons_self⟩)

theorem padded_sat (n : Nat) : (padded n).Satisfiable := by
  obtain ⟨a,yes⟩ := (HullSplit.solve_exact (HullSplit.repeated_solved n)).mp rfl
  refine ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · exact (CNF.eval_eq_true_iff ..).mp yes r h
  · obtain ⟨u,_,v,_,rfl⟩ := mem_padding.mp h
    exact taut_eval (link_taut u v) a

theorem padded_protected {n i : Nat} (hi : i < n) : Protected i (padded n) := by
  refine ⟨List.mem_append_left _ (mem_repeated.mpr ⟨i,hi,true,rfl⟩),
    List.mem_append_left _ (mem_repeated.mpr ⟨i,hi,false,rfl⟩),?_⟩
  intro r hr
  rintro ⟨l,hl,inside⟩
  rcases List.mem_append.mp hr with fromBase | fromPad
  · obtain ⟨j,_,b,rfl⟩ := mem_repeated.mp fromBase
    have same := (row_group hl).symm.trans inside
    subst j
    cases b <;> simp
  · obtain ⟨u,_,v,_,rfl⟩ := mem_padding.mp fromPad
    exact Or.inr (Or.inr (link_taut u v))

theorem padded_pending {n : Nat} (many : 2 ≤ n) : HullSplit.solve (padded n) = none :=
  protected_whole_pending (padded_sat n) (show 0 ≠ 1 by decide)
    (padded_protected (by omega)) (padded_protected (by omega))
    (fun _ hu _ hv => padded_link (padded_names.mp hu) (padded_names.mp hv))

theorem kept_row_list {g : CNF Nat} {r : Clause Nat} (used : r ∈ g) {pins : Clause Nat}
    (free : ∀ l ∈ r, l.1 ∉ pins.map Prod.fst) : r ∈ g.restrictList pins := by
  induction pins generalizing g with
  | nil => exact used
  | cons head rest ih =>
    apply ih (kept_row used (fun l hl eq => free l hl (List.mem_cons.mpr (.inl eq))) head.2)
    exact fun l hl seen => free l hl (List.mem_cons_of_mem _ seen)

theorem Protected.restrictList {g : CNF Nat} {i : Nat} (h : Protected i g) (pins : Clause Nat)
    (away : ∀ l ∈ pins, l.1/3 ≠ i) : Protected i (g.restrictList pins) := by
  induction pins generalizing g with
  | nil => exact h
  | cons head rest ih =>
    exact ih (h.restrict (away head List.mem_cons_self) head.2) (fun l hl => away l (List.mem_cons_of_mem _ hl))

theorem two_unused {n : Nat} (pins : Clause Nat) (enough : pins.length + 2 ≤ n) :
    ∃ i < n, ∃ j < n, i ≠ j ∧ (∀ l ∈ pins, l.1/3 ≠ i) ∧ ∀ l ∈ pins, l.1/3 ≠ j := by
  let used := (pins.map fun l => l.1/3).toFinset
  let free := Finset.range n \ used
  have small : used.card ≤ pins.length := by
    unfold used
    exact (List.toFinset_card_le _).trans_eq (List.length_map ..)
  have cover : Finset.range n ⊆ free ∪ used := by
    intro v hv
    by_cases h : v ∈ used
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv,h⟩)
  have count : n ≤ free.card + used.card := by
    simpa only [Finset.card_range] using (Finset.card_le_card cover).trans (Finset.card_union_le free used)
  obtain ⟨i,hi,j,hj,diff⟩ := Finset.one_lt_card.mp (show 1 < free.card by omega)
  obtain ⟨ri,fi⟩ := Finset.mem_sdiff.mp hi
  obtain ⟨rj,fj⟩ := Finset.mem_sdiff.mp hj
  refine ⟨i,Finset.mem_range.mp ri,j,Finset.mem_range.mp rj,diff,?_,?_⟩ <;> intro l hl eq
  · exact fi (List.mem_toFinset.mpr (eq ▸ List.mem_map_of_mem hl))
  · exact fj (List.mem_toFinset.mpr (eq ▸ List.mem_map_of_mem hl))

theorem variable_untouched {pins : Clause Nat} {i v : Nat} (away : ∀ l ∈ pins, l.1/3 ≠ i)
    (group : v/3 = i) : v ∉ pins.map Prod.fst := by
  intro h
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp h
  exact away l hl group

theorem padded_slice_pending {n : Nat} (pins : Clause Nat) (enough : pins.length + 2 ≤ n)
    (inside : List Nat) (covers : ∀ v < 3*n, v ∉ pins.map Prod.fst → v ∈ inside)
    (sat : ((localRows (padded n) inside).restrictList pins).Satisfiable) :
    HullSplit.solve ((localRows (padded n) inside).restrictList pins) = none := by
  obtain ⟨i,hi,j,hj,diff,awayI,awayJ⟩ := two_unused pins enough
  let g := localRows (padded n) inside
  have still (k : Nat) (bound : k < n) (away : ∀ l ∈ pins, l.1/3 ≠ k) : Protected k (g.restrictList pins) := by
    have full := padded_protected bound
    have seed : 3*k ∈ inside := covers _ (by omega) (variable_untouched away (by omega))
    have first {b : Bool} (r : row k b ∈ padded n) : row k b ∈ g :=
      TwoTerminal.mem_local.mpr ⟨r,(3*k,b),List.mem_cons_self,seed⟩
    have base : Protected k g := ⟨first full.pos,first full.neg,
      fun r hr => full.touch r (TwoTerminal.mem_local.mp hr).1⟩
    exact base.restrictList pins away
  have remains {v : Nat} (used : v ∈ (g.restrictList pins).distinctVars) : v < 3*n ∧ v ∉ pins.map Prod.fst := by
    have vars := (CNF.vars_restrictList_subset g pins) (List.mem_toFinset.mpr (CNF.mem_distinctVars.mp used))
    obtain ⟨live,off⟩ := Finset.mem_sdiff.mp vars
    obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (List.mem_toFinset.mp live)
    exact ⟨padded_names.mp (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,(TwoTerminal.mem_local.mp hr).1,b,hl⟩)),
      fun h => off (List.mem_toFinset.mpr h)⟩
  apply protected_whole_pending sat diff (still i hi awayI) (still j hj awayJ)
  intro u hu v hv
  obtain ⟨hu,unmarked⟩ := remains hu
  obtain ⟨hv,vmarked⟩ := remains hv
  have base : link u v ∈ g := TwoTerminal.mem_local.mpr
    ⟨padded_link hu hv,(u,true),List.mem_cons_self,covers u hu unmarked⟩
  apply kept_row_list base
  intro l hl
  simp only [link,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl <;> assumption

def strip (f : CNF Nat) : CNF Nat := f.filter Unate.consistent

private theorem remove_taut {r : Clause Nat} (dropped : Unate.consistent r = false) : Tautological r := by
  have hasPair : (r.any fun l => r.contains (Unate.flip l)) = true := by
    change (!(r.any fun l => r.contains (Unate.flip l))) = false at dropped
    cases h : r.any (fun l => r.contains (Unate.flip l))
    · rw [h] at dropped
      contradiction
    · rfl
  obtain ⟨⟨v,b⟩,used,more⟩ := List.any_eq_true.mp hasPair
  have rest := List.contains_iff_mem.mp more
  cases b
  · exact ⟨v,rest,used⟩
  · exact ⟨v,used,rest⟩

theorem strip_eval (f : CNF Nat) (a : Nat → Bool) : (strip f).eval a = f.eval a := by
  rw [Bool.eq_iff_iff,CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  constructor
  · intro yes r hr
    cases h : Unate.consistent r
    · exact taut_eval (remove_taut h) a
    · exact yes r (List.mem_filter.mpr ⟨hr,h⟩)
  · exact fun yes r hr => yes r (List.mem_filter.mp hr).1

theorem strip_padded (n : Nat) : strip (padded n) = repeated n := by
  unfold strip padded
  rw [List.filter_append]
  have base : (repeated n).filter Unate.consistent = repeated n := by
    apply List.filter_eq_self.mpr
    intro r hr
    obtain ⟨i,_,b,rfl⟩ := mem_repeated.mp hr
    cases b <;> simp [Unate.consistent,Unate.flip,row]
  have gone : (padding n).filter Unate.consistent = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r hr
    obtain ⟨used,kept⟩ := List.mem_filter.mp hr
    obtain ⟨u,_,v,_,rfl⟩ := mem_padding.mp used
    have no := (Unate.consistent_spec _).mp kept (u,true) (by simp [link])
    exact no (by simp [link,Unate.flip])
  rw [base,gone,List.append_nil]

theorem strip_solves_padded (n : Nat) : HullSplit.solve (strip (padded n)) = some true := by
  rw [strip_padded]
  exact HullSplit.repeated_solved n

open Turing.MultiTapeTM ComputableInPolyTime in
theorem strip_poly : ComputableInPolyTime strip encCNF encCNF := filter Unate.consistent_poly

end CanonicalResidual.ProjectionWidth.RelativeBorder.Obstruction
