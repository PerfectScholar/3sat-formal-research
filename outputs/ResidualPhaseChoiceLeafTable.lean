import ResidualPhaseChoiceLeafExact

namespace CanonicalResidual.ProjectionWidth.ChoiceLeaf

open Cslib.Logic.PL
open ChoicePath (compatible across)
open BinaryAffine (Lit blocked summary)

def Within (alphabet : List Lit) (rows : CNF Nat) : Prop :=
  ∀ r ∈ rows, r ⊆ alphabet

private theorem find_congr {α : Type} {xs : List α} {p q : α → Bool} (agree : ∀ a ∈ xs, p a = q a) :
    xs.find? p = xs.find? q := by
  induction xs with
  | nil => rfl
  | cons a tail ih =>
    simp only [List.find?_cons,agree a List.mem_cons_self]
    rw [ih (fun b hb => agree b (List.mem_cons_of_mem _ hb))]

private theorem within_advance {table : CNF Nat} {alphabet : List Lit} {rows : CNF Nat}
    (known : Within alphabet rows) : Within alphabet (advance table rows) := by
  unfold advance
  split
  · exact known
  · cases h : pick table rows
    · exact known
    · intro r hr l hl
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
      exact known s (List.mem_filter.mp hs).1 ((restrict_sublist ..).subset hl)

/-- Preprocessing may use any table that agrees on the empty, single, and paired
    pin sets of the live alphabet. Contraction cannot introduce new literals. -/
theorem run_congr {left right : CNF Nat} {alphabet : List Lit} {rows : CNF Nat}
    (initial : Within alphabet rows)
    (agree : ∀ ls : List Lit, ls.length ≤ 2 → ls ⊆ alphabet → blocked left ls = blocked right ls) :
    run left rows = run right rows := by
  have single (a : Lit) (ha : a ∈ alphabet) : feasible left a = feasible right a := by
    simp only [feasible,agree [a] (Nat.le_succ 1) (by simpa [List.subset_def] using ha)]
  have pair (a b : Lit) (ha : a ∈ alphabet) (hb : b ∈ alphabet) : compatible left a b = compatible right a b := by
    simp only [compatible,agree [a,b] le_rfl (by simp [List.subset_def,ha,hb])]
  have two (p s : Clause Nat) (hp : p ⊆ alphabet) (hs : s ⊆ alphabet) : across left p s = across right p s := by
    apply Bool.eq_iff_iff.mpr
    simp only [across,List.all_eq_true]
    exact ⟨fun h a ha b hb => (pair a b (hp ha) (hs hb)) ▸ h a ha b hb,
      fun h a ha b hb => (pair a b (hp ha) (hs hb)).symm ▸ h a ha b hb⟩
  have stepEq (f : CNF Nat) (scope : Within alphabet f) : advance left f = advance right f := by
    have elig (r : Clause Nat) (hr : r ∈ f) : eligible left f r = eligible right f r := by
      have same : neighbors left r (others r f) = neighbors right r (others r f) := List.filter_congr (fun s hs => by
        rw [two r s (scope r hr) (scope s (List.mem_filter.mp hs).1)])
      simp only [eligible,same]
    have samePick : pick left f = pick right f := find_congr elig
    unfold advance
    rw [← samePick]
    split
    · rfl
    · cases found : pick left f with
      | none => rfl
      | some r =>
        have hr : r ∈ f := List.mem_of_find?_eq_some found
        change contract left f r = contract right f r
        apply List.map_congr_left
        intro s hs
        have sScope := scope s (List.mem_filter.mp hs).1
        unfold restrictRow
        rw [two r s (scope r hr) sScope]
        split
        · rfl
        · apply List.filter_congr
          intro b hb
          apply Bool.eq_iff_iff.mpr
          simp only [List.any_eq_true]
          exact ⟨fun ⟨a,ha,h⟩ => ⟨a,ha,(pair a b (scope r hr ha) (sScope hb)) ▸ h⟩,
            fun ⟨a,ha,h⟩ => ⟨a,ha,(pair a b (scope r hr ha) (sScope hb)).symm ▸ h⟩⟩
  have tr : trim left rows = trim right rows := List.map_congr_left (fun r hr =>
    List.filter_congr (fun l hl => single l (initial r hr hl)))
  have trimmed : Within alphabet (trim left rows) := by
    intro r hr l hl
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    exact initial s hs (List.mem_filter.mp hl).1
  have iterate (n : Nat) : Within alphabet ((advance left)^[n] (trim left rows)) ∧
      (advance left)^[n] (trim left rows) = (advance right)^[n] (trim left rows) := by
    induction n with
    | zero => exact ⟨trimmed,rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact ⟨within_advance ih.1,(stepEq _ ih.1).trans (congrArg _ ih.2)⟩
  unfold run sweep
  rw [agree [] (Nat.zero_le _) (List.nil_subset _),← tr,(iterate (trim left rows).length).2]

theorem negative_pairs_blocked {base : CNF Nat} {names pins : List Lit}
    (shape : ∀ r ∈ base, ∃ u v : Nat, r = [(u,false),(v,false)])
    (visible : ∀ l ∈ pins, Unate.flip l ∈ names) (positive : ∀ l ∈ pins, l.2 = true) :
    blocked (summary base names) pins = blocked base pins := by
  have width : ∀ r ∈ base, r.length ≤ 2 := by
    intro r used
    obtain ⟨u,v,rfl⟩ := shape r used
    exact le_rfl
  have check := BinaryAffine.summary_blocks_iff width visible
  cases raw : blocked base pins
  · apply (ChoicePath.unblocked_iff width visible).mpr
    let a (u : Nat) := pins.contains (u,true)
    have models : base.eval a = true := (CNF.eval_eq_true_iff ..).mpr (fun r used => by
      obtain ⟨u,v,rfl⟩ := shape r used
      cases hu : a u <;> cases hv : a v <;> simp [Clause.eval_cons,Literal.eval,hu,hv]
      have keptU : (u,true) ∈ pins := List.contains_iff_mem.mp hu
      have keptV : (v,true) ∈ pins := List.contains_iff_mem.mp hv
      have forbidden : blocked base pins = true := List.any_eq_true.mpr
        ⟨[(u,false),(v,false)],used,by simpa [Unate.flip] using And.intro keptU keptV⟩
      exact Bool.false_ne_true (raw.symm.trans forbidden))
    refine ⟨a,models,fun l hl => ?_⟩
    have bit := positive l hl
    obtain ⟨u,s⟩ := l
    change s = true at bit
    subst s
    exact List.contains_iff_mem.mpr hl
  · apply check.mpr
    rintro ⟨a,yes,fit⟩
    obtain ⟨r,used,test⟩ := List.any_eq_true.mp raw
    obtain ⟨u,v,rfl⟩ := shape r used
    have hu : a u = true := fit (u,true) (List.contains_iff_mem.mp (List.all_eq_true.mp test (u,false) (by simp)))
    have hv : a v = true := fit (v,true) (List.contains_iff_mem.mp (List.all_eq_true.mp test (v,false) (by simp)))
    have denies : Clause.eval a [(u,false),(v,false)] = false := by simp [Clause.eval_cons,Literal.eval,hu,hv]
    exact Bool.false_ne_true (denies.symm.trans ((CNF.eval_eq_true_iff ..).mp yes _ used))

end CanonicalResidual.ProjectionWidth.ChoiceLeaf

#print axioms CanonicalResidual.ProjectionWidth.ChoiceLeaf.run_congr
#print axioms CanonicalResidual.ProjectionWidth.ChoiceLeaf.negative_pairs_blocked
