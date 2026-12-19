import ResidualGuardedParityDelayedSyndromeCNFNAEProjectionCrossing

/-! Reading the common pair first and then completing each owned pair merges all common flags. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection

open Cofactor (Assignment)

abbrev packedCut (k : Nat) : Finset Nat := finish ∅ (List.range (2*k+2))

private theorem mem_packedCut {k v : Nat} : v ∈ packedCut k ↔ v < 2*k+2 := by
  simp [mem_finish]

private theorem common_complete (k : Nat) : completePair (packedCut k) (0,1) = true := by
  simp [completePair,mem_packedCut]

private theorem owned_complete {n : Nat} (k : Nat) (i : Fin n) :
    completePair (packedCut k) (2*i.val+2,2*i.val+3) = decide (i.val < k) := by
  apply Bool.eq_iff_iff.mpr
  simp only [completePair,decide_eq_true_eq,mem_packedCut]
  omega

private theorem packed_live_empty (n k : Nat) : liveNames (packedCut k) (@crossedFactor n) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro v live
  obtain ⟨seen,i,p,used,endpoint⟩ := mem_liveNames.mp live
  obtain ⟨member,pending⟩ := mem_todoPairs.mp used
  have present := mem_packedCut.mp seen
  simp only [crossedFactor,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl
  · exact pending (by simp [mem_packedCut])
  · apply pending
    obtain first | second := endpoint
    · change v = 2*i.val+2 at first
      rw [first] at present
      exact ⟨mem_packedCut.mpr (by omega),mem_packedCut.mpr (by omega)⟩
    · change v = 2*i.val+3 at second
      rw [second] at present
      exact ⟨mem_packedCut.mpr (by omega),mem_packedCut.mpr (by omega)⟩

private theorem packed_active_only_common {n k : Nat} {i : Fin n}
    (active : i ∈ activeFactors (packedCut k) (@crossedFactor n)) :
    donePairs (packedCut k) (crossedFactor i) = [(0,1)] := by
  have late : ¬ i.val < k := by
    intro early
    apply (mem_activeFactors.mp active).2
    simp [todoPairs,crossedFactor,common_complete,owned_complete,early]
  simp [donePairs,crossedFactor,common_complete,owned_complete,late]

private def commonFlags (a : Assignment) : ConsistentFlags :=
  ⟨demands [readScope a (0,1)],by
    cases h₀ : a 0 <;> cases h₁ : a 1 <;> simp [readScope,demands,h₀,h₁]⟩

theorem packed_state_eq_of_commonFlags {n k : Nat} {a b : Assignment}
    (equal : commonFlags a = commonFlags b) :
    cutState (packedCut k) (@crossedFactor n) a = cutState (packedCut k) (@crossedFactor n) b := by
  apply Prod.ext
  · funext v
    obtain ⟨name,live⟩ := v
    rw [packed_live_empty] at live
    exact (Finset.notMem_empty _ live).elim
  · funext i
    change history (packedCut k) (crossedFactor i.val) a =
      history (packedCut k) (crossedFactor i.val) b
    simp only [history,packed_active_only_common i.property,List.map_cons,List.map_nil]
    exact congrArg Subtype.val equal

theorem packed_table_upper {n : Nat} (indices : List (Fin n)) (all : ∀ i, i ∈ indices)
    (names : List Nat) (cover : CoversNames names (@crossedFactor n)) (k : Nat) :
    (runTable (pairMachine indices all names (@crossedFactor n) cover) ∅
      [cutState ∅ (@crossedFactor n) (fun _ => false)] (List.range (2*k+2))).length ≤ 3 := by
  classical
  let machine := pairMachine indices all names (@crossedFactor n) cover
  let seed := [cutState ∅ (@crossedFactor n) (fun _ => false)]
  let table := runTable machine ∅ seed (List.range (2*k+2))
  have exactRun := runTable_exact (pairMachine_correct indices all names (@crossedFactor n) cover)
    (pairSeed_exact indices all names (@crossedFactor n) cover) (order := List.range (2*k+2)) List.nodup_range
    (fun _ _ h => by simp at h)
  have unique : table.Nodup := runTable_nodup machine ∅ seed _
    (List.nodup_cons.mpr ⟨fun used => List.not_mem_nil used,List.nodup_nil⟩)
  have realized (s : ↥table.toFinset) : ∃ a : Assignment, cutState (packedCut k) (@crossedFactor n) a = s.val := by
    obtain ⟨a,_,read⟩ := (exactRun s.val).mp (List.mem_toFinset.mp s.property)
    exact ⟨a,read⟩
  choose a read using realized
  let encode (s : ↥table.toFinset) := commonFlags (a s)
  have distinct : Function.Injective encode := by
    intro s t equal
    exact Subtype.ext ((read s).symm.trans
      ((packed_state_eq_of_commonFlags (n := n) (k := k) equal).trans (read t)))
  have bound := Nat.card_le_card_of_injective encode distinct
  have count : Nat.card ConsistentFlags = 3 := by
    rw [Nat.card_eq_fintype_card]
    decide +kernel
  rw [count] at bound
  change table.length ≤ 3
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe,List.toFinset_card_of_nodup unique] using bound

private theorem extend_length_le (m : StageMachine) (done : Finset Nat)
    (table : List (m.State done)) (x : Nat) :
    (extendTable m done table x).length ≤ table.length * 2 := by
  unfold extendTable
  apply (@List.dedup_sublist _ (m.decideEqual (insert x done)) _).length_le.trans
  induction table with
  | nil => simp
  | cons s rest ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have two : ([false,true].filterMap (m.advance done s x)).length ≤ 2 :=
      List.length_filterMap_le _ _
    omega

private theorem run_append_length (m : StageMachine) (done : Finset Nat)
    (table : List (m.State done)) (order : List Nat) (x : Nat) :
    (runTable m done table (order ++ [x])).length =
      (extendTable m (finish done order) (runTable m done table order) x).length := by
  induction order generalizing done with
  | nil => rfl
  | cons y rest ih =>
    exact ih (insert y done) (extendTable m done table y)

theorem packed_all_prefixes_le {n : Nat} (indices : List (Fin n)) (all : ∀ i, i ∈ indices)
    (names : List Nat) (cover : CoversNames names (@crossedFactor n)) (t : Nat) :
    (runTable (pairMachine indices all names (@crossedFactor n) cover) ∅
      [cutState ∅ (@crossedFactor n) (fun _ => false)] (List.range t)).length ≤ 6 := by
  let m := pairMachine indices all names (@crossedFactor n) cover
  let seed : List (m.State ∅) := [cutState ∅ (@crossedFactor n) (fun _ => false)]
  change (runTable m ∅ seed (List.range t)).length ≤ 6
  have append (x : Nat) :
      (runTable m ∅ seed (List.range (x+1))).length ≤
        (runTable m ∅ seed (List.range x)).length * 2 := by
    rw [List.range_succ,run_append_length m ∅ seed (List.range x) x]
    exact extend_length_le ..
  by_cases zero : t = 0
  · subst t
    change 1 ≤ 6
    decide
  by_cases one : t = 1
  · subst t
    exact (append 0).trans (by change 2 ≤ 6; decide)
  have shape : ∃ k : Nat, t = 2*k+2 ∨ t = (2*k+2)+1 := by
    refine ⟨(t-2)/2,?_⟩
    omega
  rcases shape with ⟨k,even | odd⟩
  · rw [even]
    exact (packed_table_upper indices all names cover k).trans (by decide)
  · rw [odd]
    exact (append (2*k+2)).trans (Nat.mul_le_mul_right 2 (packed_table_upper indices all names cover k))

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection.packed_table_upper
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection.packed_all_prefixes_le
