import ResidualSemanticSupportChoiceMatchingLayout

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass

open CanonicalResidual.SemanticSupport

set_option maxRecDepth 14000
set_option maxHeartbeats 2600000

abbrev VariableMenus := List (List Nat)

def OccurrenceMatchable (rows : VariableMenus) : Prop :=
  ∃ pick : Fin rows.length → Nat, Function.Injective pick ∧ ∀ i, pick i ∈ rows[i.val]

def occurrenceMenus (rows : VariableMenus) : ChoiceMatching.Lists :=
  rows.map (List.map fun v => (0,v,false))

def occurrenceMatch (rows : VariableMenus) : Bool :=
  ChoiceMatching.decideMatch (occurrenceMenus rows)

theorem occurrence_match_exact (rows : VariableMenus) :
    occurrenceMatch rows = true ↔ OccurrenceMatchable rows := by
  rw [occurrenceMatch,ChoiceMatching.decideMatch_exact]
  let ms := occurrenceMenus rows
  have size : ms.length = rows.length := by simp [ms,occurrenceMenus]
  have read (i : Fin rows.length) : ms[(Fin.cast size.symm i).val] = rows[i.val].map (fun v => (0,v,false)) := by
    change (occurrenceMenus rows)[i.val]'(size.symm ▸ i.isLt) = _
    simp [occurrenceMenus]
  constructor
  · rintro ⟨pick,injective,fit⟩
    let v (i : Fin rows.length) := (pick (Fin.cast size.symm i)).2.1
    have used (i : Fin rows.length) : v i ∈ rows[i.val] ∧ (0,v i,false) = pick (Fin.cast size.symm i) := by
      have h := fit (Fin.cast size.symm i)
      rw [read] at h
      obtain ⟨x,hx,eq⟩ := List.mem_map.mp h
      have value : x = v i := congrArg (fun p : ChoiceMatching.Choice => p.2.1) eq
      exact ⟨value ▸ hx,value ▸ eq⟩
    refine ⟨v,?_,fun i => (used i).1⟩
    intro i j same
    have sameChoice : pick (Fin.cast size.symm i) = pick (Fin.cast size.symm j) := by
      rw [← (used i).2,← (used j).2,same]
    exact Fin.ext (congrArg (fun k : Fin ms.length => k.val) (injective sameChoice))
  · rintro ⟨pick,injective,fit⟩
    let choose (i : Fin ms.length) : ChoiceMatching.Choice := (0,pick (Fin.cast size i),false)
    refine ⟨choose,?_,?_⟩
    · intro i j same
      exact Fin.ext (congrArg (fun k : Fin rows.length => k.val)
        (injective (congrArg (fun p : ChoiceMatching.Choice => p.2.1) same)))
    · intro i
      let j : Fin rows.length := Fin.cast size i
      have eq : Fin.cast size.symm j = i := Fin.ext rfl
      rw [← eq,read]
      exact List.mem_map.mpr ⟨pick j,fit j,rfl⟩

def RealizesMenus (a : Nat → Bool) (b : Bool) (rows : VariableMenus) : Prop :=
  ∀ r ∈ rows, ∃ v ∈ r,a v = b

private theorem separate_menu_indices {rows : VariableMenus} (disjoint : rows.flatten.Nodup)
    {i j : Fin rows.length} {v : Nat} (first : v ∈ rows[i.val]) (second : v ∈ rows[j.val]) : i = j := by
  have apart := (List.nodup_flatten.mp disjoint).2
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with lt | eq | gt
  · exact False.elim (List.disjoint_left.mp (apart.rel_getElem_of_lt i.isLt j.isLt lt) first second)
  · exact eq
  · exact False.elim (List.disjoint_left.mp (apart.rel_getElem_of_lt j.isLt i.isLt gt) second first)

theorem occurrence_matchable_iff {neg pos : VariableMenus}
    (dn : neg.flatten.Nodup) (dp : pos.flatten.Nodup) :
    OccurrenceMatchable (neg ++ pos) ↔ ∃ a : Nat → Bool,RealizesMenus a false neg ∧ RealizesMenus a true pos := by
  classical
  let lhs (i : Fin neg.length) : Fin (neg ++ pos).length := ⟨i.val,by simp; omega⟩
  let rhs (i : Fin pos.length) : Fin (neg ++ pos).length := ⟨neg.length + i.val,by simp⟩
  have readL (i : Fin neg.length) : (neg ++ pos)[(lhs i).val] = neg[i.val] :=
    List.getElem_append_left i.isLt
  have readR (i : Fin pos.length) : (neg ++ pos)[(rhs i).val] = pos[i.val] := by
    simp [rhs]
  constructor
  · rintro ⟨select,injective,fit⟩
    let a (v : Nat) : Bool := decide (∃ i : Fin pos.length, select (rhs i) = v)
    refine ⟨a,?_,?_⟩
    · intro r used
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp used
      let ix : Fin neg.length := ⟨i,hi⟩
      have inMenu := fit (lhs ix)
      rw [readL] at inMenu
      refine ⟨select (lhs ix),inMenu,?_⟩
      apply decide_eq_false
      rintro ⟨j,h⟩
      have e := congrArg Fin.val (injective h)
      change neg.length + j.val = i at e
      omega
    · intro r used
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp used
      let ix : Fin pos.length := ⟨i,hi⟩
      have inMenu := fit (rhs ix)
      rw [readR] at inMenu
      exact ⟨_,inMenu,decide_eq_true ⟨ix,rfl⟩⟩
  · rintro ⟨a,zeros,ones⟩
    have n (i : Fin neg.length) : ∃ v ∈ neg[i.val],a v = false :=
      zeros _ (List.getElem_mem i.isLt)
    have p (i : Fin pos.length) : ∃ v ∈ pos[i.val],a v = true :=
      ones _ (List.getElem_mem i.isLt)
    let findN (i : Fin neg.length) := Classical.choose (n i)
    let findP (i : Fin pos.length) := Classical.choose (p i)
    have goodN (i : Fin neg.length) := Classical.choose_spec (n i)
    have goodP (i : Fin pos.length) := Classical.choose_spec (p i)
    let leftover (i : Fin (neg ++ pos).length) (h : ¬ i.val < neg.length) : Fin pos.length :=
      ⟨i.val - neg.length,by
        have fit : i.val < neg.length + pos.length := by simpa only [List.length_append] using i.isLt
        omega⟩
    let choose (i : Fin (neg ++ pos).length) : Nat :=
      if h : i.val < neg.length then findN ⟨i.val,h⟩ else findP (leftover i h)
    have injN : Function.Injective findN := by
      intro i j e
      have hj : findN j ∈ neg[j.val] := (goodN j).1
      rw [← e] at hj
      exact separate_menu_indices dn (goodN i).1 hj
    have injP : Function.Injective findP := by
      intro i j e
      have hj : findP j ∈ pos[j.val] := (goodP j).1
      rw [← e] at hj
      exact separate_menu_indices dp (goodP i).1 hj
    refine ⟨choose,?_,?_⟩
    · intro i j same
      by_cases hi : i.val < neg.length <;> by_cases hj : j.val < neg.length
      · simp only [choose,dite_eq_left hi,dite_eq_left hj] at same
        exact Fin.ext (congrArg (fun k : Fin neg.length => k.val) (injN same))
      · simp only [choose,dite_eq_left hi,dite_eq_right hj] at same
        have e := (goodN ⟨i.val,hi⟩).2.symm.trans ((congrArg a same).trans (goodP (leftover j hj)).2)
        exact Bool.false_ne_true e |>.elim
      · simp only [choose,dite_eq_right hi,dite_eq_left hj] at same
        have e := (goodP (leftover i hi)).2.symm.trans ((congrArg a same).trans (goodN ⟨j.val,hj⟩).2)
        exact Bool.false_ne_true e.symm |>.elim
      · simp only [choose,dite_eq_right hi,dite_eq_right hj] at same
        have e := congrArg Fin.val (injP same)
        change i.val - neg.length = j.val - neg.length at e
        exact Fin.ext (by omega)
    · intro i
      by_cases hi : i.val < neg.length
      · rw [List.getElem_append_left hi]
        simpa only [choose,dite_eq_left hi] using (goodN ⟨i.val,hi⟩).1
      · rw [List.getElem_append_right (Nat.le_of_not_gt hi)]
        simpa only [choose,dite_eq_right hi] using (goodP (leftover i hi)).1

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass
