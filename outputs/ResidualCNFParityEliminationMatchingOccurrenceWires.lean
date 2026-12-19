import ResidualCNFParityEliminationMatchingOccurrenceSelections

/-! Once the original assignment is fixed, every implication-cycle row has
one true slot. All such slots together use each copy exactly once. -/
namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded.ComponentDeficit

open Cslib.Logic.PL
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.OccurrenceBarrier
  (Copy cycles cycle_endpoints copy_offered split_copy_scope)

set_option maxHeartbeats 2900000
set_option maxRecDepth 12400

theorem prefix_length (f : CNF Nat) : f.occurrenceClauses.length = f.length := by
  simp [CNF.occurrenceClauses]

theorem cycle_length (f : CNF Nat) : (cycles f).length = f.vars.length := by
  have h := CNF.length_toThreeOccurrence f
  change (f.occurrenceClauses ++ cycles f).length = f.length + f.vars.length at h
  rw [List.length_append,prefix_length] at h
  exact Nat.add_left_cancel h

def prefixIndex (f : CNF Nat) (i : Fin f.length) : Fin f.toThreeOccurrence.length :=
  ⟨i.val,by rw [CNF.length_toThreeOccurrence]; exact i.isLt.trans_le (Nat.le_add_right _ _)⟩

def cycleIndex (f : CNF Nat) (i : Fin (cycles f).length) : Fin f.toThreeOccurrence.length :=
  ⟨f.length + i.val,by rw [CNF.length_toThreeOccurrence,←cycle_length]; omega⟩

theorem split_row_cases (f : CNF Nat) (i : Fin f.toThreeOccurrence.length) :
    (∃ j : Fin f.length, prefixIndex f j = i) ∨ (∃ j : Fin (cycles f).length, cycleIndex f j = i) := by
  by_cases front : i.val < f.length
  · exact Or.inl ⟨⟨i.val,front⟩,rfl⟩
  · have total : f.toThreeOccurrence.length = f.length + (cycles f).length :=
      (CNF.length_toThreeOccurrence f).trans (congrArg (f.length + ·) (cycle_length f).symm)
    have inRange : i.val < f.length + (cycles f).length :=
      Eq.mp (congrArg (fun n => i.val < n) total) i.isLt
    refine Or.inr ⟨⟨i.val - f.length,by omega⟩,Fin.ext ?_⟩
    change f.length + (i.val - f.length) = i.val
    omega

theorem split_cycle_row (f : CNF Nat) (i : Fin (cycles f).length) :
    f.toThreeOccurrence[(cycleIndex f i).val] = (cycles f)[i.val] := by
  have atRight : (cycleIndex f i).val = i.val + f.occurrenceClauses.length := by
    change f.length + i.val = i.val + f.occurrenceClauses.length
    rw [prefix_length,Nat.add_comm]
  have first := List.getElem_append_right' f.occurrenceClauses i.isLt
  have locate := congrArg (fun n : Nat => (f.occurrenceClauses ++ cycles f)[n]?) atRight
  have valid : i.val + f.occurrenceClauses.length < (f.occurrenceClauses ++ cycles f).length := by
    rw [List.length_append]
    omega
  have validLeft : (cycleIndex f i).val < (f.occurrenceClauses ++ cycles f).length := (cycleIndex f i).isLt
  rw [List.getElem?_eq_getElem validLeft,List.getElem?_eq_getElem valid] at locate
  exact (Option.some.inj locate).trans first.symm

private theorem prefix_row (f : CNF Nat) (i : Fin f.length) :
    f.toThreeOccurrence[(prefixIndex f i).val].relabel Prod.fst = f[i.val] := by
  have hin : i.val < f.occurrenceClauses.length := (prefix_length f).symm ▸ i.isLt
  have first : f.toThreeOccurrence[(prefixIndex f i).val] = f.occurrenceClauses[i.val] :=
    (List.getElem_append_left' hin (cycles f)).symm
  rw [first]
  have eq := congrArg (fun g : CNF Nat => g[i.val]?) (CNF.relabel_occurrenceClauses f)
  change (f.occurrenceClauses.map (Clause.relabel Prod.fst))[i.val]? = f[i.val]? at eq
  rw [List.getElem?_map,List.getElem?_eq_getElem hin,List.getElem?_eq_getElem i.isLt] at eq
  exact Option.some.inj eq

theorem prefix_size (f : CNF Nat) (i : Fin f.length) :
    f.toThreeOccurrence[(prefixIndex f i).val].length = f[i.val].length := by
  simpa [Clause.relabel] using congrArg List.length (prefix_row f i)

def prefixSlot (f : CNF Nat) (i : Fin f.length)
    (j : Fin f.toThreeOccurrence[(prefixIndex f i).val].length) : Fin f[i.val].length :=
  Fin.cast (prefix_size f i) j

theorem prefix_literal (f : CNF Nat) (i : Fin f.length)
    (j : Fin f.toThreeOccurrence[(prefixIndex f i).val].length) :
    Prod.map Prod.fst id (f.toThreeOccurrence[(prefixIndex f i).val][j.val]) =
      f[i.val][(prefixSlot f i j).val] := by
  have eq := congrArg (fun r : Clause Nat => r[j.val]?) (prefix_row f i)
  change (f.toThreeOccurrence[(prefixIndex f i).val].map (Prod.map Prod.fst id))[j.val]? = f[i.val][j.val]? at eq
  have sourceOk : j.val < f[i.val].length := (prefixSlot f i j).isLt
  rw [List.getElem?_map,List.getElem?_eq_getElem j.isLt,List.getElem?_eq_getElem sourceOk] at eq
  exact Option.some.inj eq

def prefixPositions (f : CNF Nat) (p : Positions f.toThreeOccurrence) : Positions f :=
  fun i => prefixSlot f i (p (prefixIndex f i))

theorem split_witness_recovers {f : CNF Nat} {p : Positions f.toThreeOccurrence}
    (compatible : CompatibleSlots f.toThreeOccurrence p) :
    ∃ a : Nat → Bool, SlotAgreement f.toThreeOccurrence p (a ∘ Prod.fst) ∧
      SlotAgreement f (prefixPositions f p) a := by
  obtain ⟨τ,all⟩ := slots_agreement_iff.mp compatible
  obtain ⟨a,_,copies⟩ := (CNF.eval_toThreeOccurrence_iff f τ).mp (slots_agreement_model all)
  have same : SlotAgreement f.toThreeOccurrence p (a ∘ Prod.fst) := by
    intro i
    have live := selected_var_mem p i
    have original := (split_copy_scope f).mp (CNF.mem_distinctVars.mpr live)
    exact (copies _ original).trans (all i)
  refine ⟨a,same,fun i => ?_⟩
  have correspond : Prod.map Prod.fst id (selected p (prefixIndex f i)) =
      selected (prefixPositions f p) i := prefix_literal f i (p (prefixIndex f i))
  have name := congrArg (fun l : Literal Nat => l.1) correspond
  have sign := congrArg (fun l : Literal Nat => l.2) correspond
  exact (congrArg a name).symm.trans ((same (prefixIndex f i)).trans sign)

private theorem wire_ends {f : CNF Nat} {r : Clause (Copy Nat)} (hr : r ∈ cycles f) :
    ∃ x y : Copy Nat, x.1 = y.1 ∧ r = [(x,false),(y,true)] := by
  obtain ⟨v,_,wire⟩ := List.mem_flatMap.mp hr
  obtain ⟨x,hx,y,hy,rfl⟩ := cycle_endpoints wire
  have left := beq_iff_eq.mp (List.mem_filter.mp hx).2
  have right := beq_iff_eq.mp (List.mem_filter.mp hy).2
  exact ⟨x,y,left.trans right.symm,rfl⟩

theorem wire_unique_true {f : CNF Nat} {r : Clause (Copy Nat)} (hr : r ∈ cycles f) (a : Nat → Bool) :
    ∃! j : Fin r.length, a r[j.val].1.1 = r[j.val].2 := by
  obtain ⟨x,y,names,rfl⟩ := wire_ends hr
  cases b : a x.1
  · refine ⟨⟨0,by simp⟩,b,?_⟩
    intro j
    change Fin 2 at j
    intro checked
    fin_cases j
    · rfl
    · have h : a y.1 = true := checked
      rw [←names,b] at h
      contradiction
  · refine ⟨⟨1,by simp⟩,names ▸ b,?_⟩
    intro j
    change Fin 2 at j
    intro checked
    fin_cases j
    · have h : a x.1 = false := checked
      rw [b] at h
      contradiction
    · rfl

theorem wire_selected_forced {f : CNF Nat} {p : Positions f.toThreeOccurrence}
    {a : Nat → Bool} (agrees : SlotAgreement f.toThreeOccurrence p (a ∘ Prod.fst))
    {i : Fin (cycles f).length} {l : Literal (Copy Nat)} (used : l ∈ (cycles f)[i.val])
    (truth : a l.1.1 = l.2) : selected p (cycleIndex f i) = l := by
  let ci := cycleIndex f i
  have read : f.toThreeOccurrence[ci.val] = (cycles f)[i.val] := split_cycle_row f i
  obtain ⟨j,hj,see⟩ := List.mem_iff_getElem.mp (read.symm ▸ used)
  have onCycle := wire_unique_true (f := f) (read.symm ▸ List.getElem_mem i.isLt) a
  obtain ⟨slot,_,unique⟩ := onCycle
  have chosen := unique (p ci) (agrees ci)
  have chosen' := unique ⟨j,hj⟩ (by simp [see,truth])
  have equal : p ci = ⟨j,hj⟩ := chosen.trans chosen'.symm
  exact (congrArg (fun u : Fin f.toThreeOccurrence[ci.val].length => f.toThreeOccurrence[ci.val][u.val]) equal).trans see

def wireNames (f : CNF Nat) (p : Positions f.toThreeOccurrence) : List (Copy Nat) :=
  (List.finRange (cycles f).length).map (fun i => (selected p (cycleIndex f i)).1)

theorem wire_names_exact {f : CNF Nat} {p : Positions f.toThreeOccurrence}
    {a : Nat → Bool} (agrees : SlotAgreement f.toThreeOccurrence p (a ∘ Prod.fst)) :
    (wireNames f p).toFinset = f.occurrenceClauses.vars.toFinset := by
  ext v
  simp only [wireNames,List.mem_toFinset,List.mem_map,List.mem_finRange,true_and]
  constructor
  · rintro ⟨i,rfl⟩
    exact (split_copy_scope f).mp (CNF.mem_distinctVars.mpr (selected_var_mem p (cycleIndex f i)))
  · intro hv
    have inCopies := (split_copy_scope f).mpr hv
    obtain ⟨r,wire,has⟩ := copy_offered f inCopies (a v.1)
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp wire
    have chosen := wire_selected_forced agrees (i := ⟨i,hi⟩) (eq.symm ▸ has) rfl
    exact ⟨⟨i,hi⟩,congrArg Prod.fst chosen⟩

theorem wire_names_nodup {f : CNF Nat} {p : Positions f.toThreeOccurrence}
    {a : Nat → Bool} (agrees : SlotAgreement f.toThreeOccurrence p (a ∘ Prod.fst)) :
    (wireNames f p).Nodup := by
  classical
  have count : (wireNames f p).toFinset.card = (wireNames f p).length := by
    rw [wire_names_exact agrees,List.toFinset_card_of_nodup (CNF.nodup_vars_occurrenceClauses f)]
    have names := congrArg List.length (CNF.map_fst_vars_occurrenceClauses f)
    rw [List.length_map] at names
    simpa [wireNames,cycle_length] using names
  exact (Multiset.toFinset_card_eq_card_iff_nodup (m := Multiset.ofList (wireNames f p))).mp count

theorem wire_names_perm {f : CNF Nat} {p : Positions f.toThreeOccurrence}
    (compatible : CompatibleSlots f.toThreeOccurrence p) :
    (wireNames f p).Perm f.occurrenceClauses.vars := by
  obtain ⟨a,all,_⟩ := split_witness_recovers compatible
  apply (List.perm_ext_iff_of_nodup (wire_names_nodup all) (CNF.nodup_vars_occurrenceClauses f)).mpr
  intro v
  have equal := wire_names_exact all
  exact List.mem_toFinset.symm.trans ((congrArg (fun xs : Finset (Copy Nat) => v ∈ xs) equal).to_iff.trans
    List.mem_toFinset)

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded.ComponentDeficit
