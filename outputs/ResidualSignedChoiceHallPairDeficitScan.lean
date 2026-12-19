import ResidualSignedChoiceHallPairDeficit
import ResidualSignedChoiceHallPairSaturationNative

/-! One missing row can be handled with one trial per candidate representative. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.PairSaturation

def freshSlot (q : SignQuery) : Nat := q.2.1.foldl max 0 + 1

def padded (q : SignQuery) (i k : Nat) : SignQuery :=
  let fresh := freshSlot q
  let available := if q.1.contains fresh then q.1 else fresh :: q.1
  let pair := [k,fresh]
  (available,fresh :: q.2.1,q.2.2.set i (pair,pair))

def oneTrials (q : SignQuery) : List (Nat × Nat) :=
  (alphabet q).flatMap fun p => ((menu q p).dedup.filter q.2.1.contains).map fun k => (p.1,k)

def solveOne (q : SignQuery) : Bool :=
  (oneTrials q).any fun p => solve (padded q p.1 p.2) == some true

def oneGate (q : SignQuery) : Bool := q.2.1.dedup.length + 1 == 2*q.2.2.length &&
  q.2.2.all (fun p => decide (p.1.dedup.length ≤ 2) && decide (p.2.dedup.length ≤ 2))

def decideOne (q : SignQuery) : Option Bool := if oneGate q then some (solveOne q) else none

private theorem fold_max_bound (xs : List Nat) (base : Nat) :
    base ≤ xs.foldl max base ∧ ∀ k ∈ xs, k ≤ xs.foldl max base := by
  induction xs generalizing base with
  | nil => simp
  | cons x rest ih =>
    obtain ⟨prior,bound⟩ := ih (max base x)
    refine ⟨(le_max_left _ _).trans prior,fun k used => ?_⟩
    rcases List.mem_cons.mp used with rfl | inRest
    · exact (le_max_right _ _).trans prior
    · exact bound k inRest

theorem freshSlot_new (q : SignQuery) : freshSlot q ∉ q.2.1.toFinset := by
  intro used
  have bound := (fold_max_bound q.2.1 0).2 (freshSlot q) (List.mem_toFinset.mp used)
  simp [freshSlot] at bound

private def shifted (q : SignQuery) {i k : Nat} (j : Fin q.2.2.length) : Fin (padded q i k).2.2.length :=
  j.cast (by simp [padded])

theorem padded_options (q : SignQuery) (i : Fin q.2.2.length) (k : Nat) (j : Fin q.2.2.length) (b : Bool) :
    options (padded q i.val k) (shifted q j) b = padOne (options q) i k (freshSlot q) j b := by
  have inSet : j.val < (q.2.2.set i.val ([k,freshSlot q],[k,freshSlot q])).length := by simp
  have getPad : (q.2.2.set i.val ([k,freshSlot q],[k,freshSlot q])).getD j.val ([],[]) =
      (q.2.2.set i.val ([k,freshSlot q],[k,freshSlot q]))[j.val]'inSet := by simp [List.getD_eq_getElem?_getD]
  unfold options menu
  change (if b then ((q.2.2.set i.val ([k,freshSlot q],[k,freshSlot q])).getD j.val ([],[])).2
    else ((q.2.2.set i.val ([k,freshSlot q],[k,freshSlot q])).getD j.val ([],[])).1).toFinset = _
  rw [getPad]
  by_cases same : j = i
  · subst j
    cases b <;> simp [padOne]
  · have off : i.val ≠ j.val := fun eq => same (Fin.ext eq.symm)
    rw [List.getElem_set_ne off]
    cases b <;> simp [padOne,same]

theorem oneTrials_exact {q : SignQuery} {p : Nat × Nat} : p ∈ oneTrials q ↔
    ∃ i : Fin q.2.2.length, i.val = p.1 ∧ p.2 ∈ q.2.1.toFinset ∧ p.2 ∈ alternatives (options q) i := by
  constructor
  · intro listed
    obtain ⟨l,inAlphabet,inPart⟩ := List.mem_flatMap.mp listed
    obtain ⟨k,h,rfl⟩ := List.mem_map.mp inPart
    obtain ⟨has,needed⟩ := List.mem_filter.mp h
    let i : Fin q.2.2.length := ⟨l.1,alphabet_mem.mp inAlphabet⟩
    have use : k ∈ options q i l.2 := List.mem_toFinset.mpr (List.mem_dedup.mp has)
    refine ⟨i,rfl,List.mem_toFinset.mpr (List.contains_iff_mem.mp needed),Finset.mem_union.mpr ?_⟩
    cases side : l.2
    · exact Or.inl (side ▸ use)
    · exact Or.inr (side ▸ use)
  · rintro ⟨i,same,needed,available⟩
    have branch : ∃ b, p.2 ∈ options q i b := by
      rcases Finset.mem_union.mp available with low | high
      · exact ⟨false,low⟩
      · exact ⟨true,high⟩
    obtain ⟨b,use⟩ := branch
    refine List.mem_flatMap.mpr ⟨(i.val,b),alphabet_mem.mpr i.isLt,List.mem_map.mpr ⟨p.2,?_,Prod.ext same rfl⟩⟩
    exact List.mem_filter.mpr ⟨List.mem_dedup.mpr (List.mem_toFinset.mp use),List.contains_iff_mem.mpr (List.mem_toFinset.mp needed)⟩

theorem solveOne_exact {q : SignQuery} (size : q.2.1.toFinset.card + 1 = 2*q.2.2.length)
    (cap : ∀ i b,(options q i b).card ≤ 2) : solveOne q = true ↔ Feasible q.2.1.toFinset (options q) := by
  have sized : q.2.1.toFinset.card + 1 = 2 * Fintype.card (Fin q.2.2.length) := by simpa using size
  have exactTrial (i : Fin q.2.2.length) (k : Nat) :
      solve (padded q i.val k) = some true ↔
        Feasible (insert (freshSlot q) q.2.1.toFinset) (padOne (options q) i k (freshSlot q)) := by
    let next := padded q i.val k
    have rows : next.2.1.toFinset = insert (freshSlot q) q.2.1.toFinset := by simp [next,padded]
    have count : next.2.2.length = q.2.2.length := by simp [next,padded]
    let transport : Fin q.2.2.length ≃ Fin next.2.2.length := finCongr count.symm
    have lookup (j : Fin q.2.2.length) (b : Bool) :
        options next (transport j) b = padOne (options q) i k (freshSlot q) j b := padded_options q i k j b
    have nextSize : next.2.1.toFinset.card = 2 * Fintype.card (Fin next.2.2.length) := by
      simpa [rows,Finset.card_insert_of_notMem (freshSlot_new q),count] using size
    have nextCap (j : Fin next.2.2.length) (b : Bool) : (options next j b).card ≤ 2 := by
      obtain ⟨v,rfl⟩ := transport.surjective j
      rw [lookup]
      by_cases same : v = i
      · simp [padOne,same]
        exact (Finset.card_insert_le _ _).trans (by simp)
      · simpa [padOne,same] using cap v b
    have ready := (gate_exact next).mpr ⟨nextSize,nextCap⟩
    have padSize : (insert (freshSlot q) q.2.1.toFinset).card = 2 * Fintype.card (Fin q.2.2.length) := by
      rwa [Finset.card_insert_of_notMem (freshSlot_new q)]
    have padCap (j : Fin q.2.2.length) (b : Bool) : (padOne (options q) i k (freshSlot q) j b).card ≤ 2 := by
      rw [← lookup]
      exact nextCap _ _
    rw [solve_exact ready,saturation_exact nextSize nextCap,saturation_exact padSize padCap]
    constructor
    · rintro ⟨sign,shape,apart⟩
      refine ⟨fun v => sign (transport v),fun v => ?_,fun v _ w _ ne => ?_⟩
      · simpa only [← lookup,← rows] using shape (transport v)
      · simpa only [← lookup] using apart (x := transport v) (y := transport w) trivial trivial
          (fun eq => ne (transport.injective eq))
    · rintro ⟨sign,shape,apart⟩
      refine ⟨fun j => sign (transport.symm j),fun j => ?_,fun j _ l _ ne => ?_⟩
      · obtain ⟨v,rfl⟩ := transport.surjective j
        simpa only [Equiv.symm_apply_apply,lookup,rows] using shape v
      · obtain ⟨v,rfl⟩ := transport.surjective j
        obtain ⟨w,rfl⟩ := transport.surjective l
        change Disjoint (options next (transport v) (sign (transport.symm (transport v))))
          (options next (transport w) (sign (transport.symm (transport w))))
        simpa only [Equiv.symm_apply_apply,lookup] using apart (x := v) (y := w) trivial trivial
          (fun eq => ne (congrArg transport eq))
  rw [padded_one_deficit_exact sized cap (freshSlot_new q)]
  simp only [solveOne,List.any_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨p,listed,works⟩
    obtain ⟨i,same,needed,allowed⟩ := oneTrials_exact.mp listed
    exact ⟨i,p.2,needed,allowed,(exactTrial i p.2).mp (same.symm ▸ works)⟩
  · rintro ⟨i,k,needed,allowed,works⟩
    exact ⟨(i.val,k),oneTrials_exact.mpr ⟨i,rfl,needed,allowed⟩,(exactTrial i k).mpr works⟩

theorem oneGate_exact (q : SignQuery) : oneGate q = true ↔
    q.2.1.toFinset.card + 1 = 2*q.2.2.length ∧ ∀ i b,(options q i b).card ≤ 2 := by
  simp only [oneGate,Bool.and_eq_true_iff,beq_iff_eq,List.all_eq_true,decide_eq_true_eq,dedup_count]
  apply and_congr_right
  intro _
  constructor
  · intro checked i b
    have read : q.2.2.getD i.val ([],[]) = q.2.2[i.val] := by simp [List.getD_eq_getElem?_getD]
    have both := checked _ (List.getElem_mem i.isLt)
    cases b
    · simpa [options,menu,read] using both.1
    · simpa [options,menu,read] using both.2
  · intro bound p used
    obtain ⟨j,inJ,rfl⟩ := List.mem_iff_getElem.mp used
    let i : Fin q.2.2.length := ⟨j,inJ⟩
    have read : q.2.2.getD i.val ([],[]) = q.2.2[i.val] := by simp [List.getD_eq_getElem?_getD]
    exact ⟨by simpa [options,menu,read] using bound i false,by simpa [options,menu,read] using bound i true⟩

theorem decideOne_exact {q : SignQuery} (ready : oneGate q = true) :
    decideOne q = some true ↔ Feasible q.2.1.toFinset (options q) := by
  obtain ⟨size,cap⟩ := (oneGate_exact q).mp ready
  simpa [decideOne,ready] using solveOne_exact size cap

theorem oneTrials_count (q : SignQuery) (cap : ∀ i b,(options q i b).card ≤ 2) :
    (oneTrials q).length ≤ 4*q.2.2.length := by
  have small (p) (live : p ∈ alphabet q) :
      (((menu q p).dedup.filter q.2.1.contains).map (fun k => (p.1,k))).length ≤ 2 := by
    let i : Fin q.2.2.length := ⟨p.1,alphabet_mem.mp live⟩
    rw [List.length_map]
    refine (List.length_filter_le _ _).trans ?_
    rw [dedup_count]
    exact cap i p.2
  have bound := List.length_flatMap_le small
  rw [alphabet_size] at bound
  simpa [oneTrials,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using bound

def oneDeficitAccepts : SignQuery := ([0,1,2],[0,1,2],[([0,1],[0,2]),([0],[2])])

def oneDeficitRejects : SignQuery := ([0,1,2],[0,1,2],[([0,1],[0,2]),([0],[0])])

theorem oneDeficit_example : decideOne oneDeficitAccepts = some true ∧ decideOne oneDeficitRejects = some false := by
  decide +kernel

theorem oldGates_decline_both :
    (solve oneDeficitAccepts = none ∧ solve oneDeficitRejects = none) ∧
    (signedMatch oneDeficitAccepts = none ∧ signedMatch oneDeficitRejects = none) := by
  decide +kernel

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.PairSaturation
