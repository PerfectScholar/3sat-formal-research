import ResidualGuardedParityDelayedSyndromeCNFNAEProjectionPeriods

/-! Completed neighbor pairs can be summarized by the colors they have already forced. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection

def demands (pairs : List PairBits) : PairBits :=
  (pairs.contains (false,false),pairs.contains (true,true))

def mergeDemands (a b : PairBits) : PairBits :=
  (a.1 || b.1,a.2 || b.2)

def hasConflict (pairs : List PairBits) : Bool :=
  (demands pairs).1 && (demands pairs).2

theorem demands_append (left right : List PairBits) :
    demands (left ++ right) = mergeDemands (demands left) (demands right) := by
  simp only [demands,mergeDemands,List.contains_append]

theorem conflict_ofFn {n : Nat} (word : PairWord (Fin n)) :
    hasConflict (List.ofFn word) = true ↔ Conflict word := by
  simp only [hasConflict,demands,Bool.and_eq_true,List.contains_iff_mem,List.mem_ofFn,Conflict]
  constructor
  · rintro ⟨⟨i,hi⟩,j,hj⟩
    exact ⟨i,j,hi,hj⟩
  · rintro ⟨i,j,hi,hj⟩
    exact ⟨⟨i,hi⟩,j,hj⟩

theorem suffix_equivalence_iff_demands (p q : List PairBits) :
    (∀ rest : List PairBits, hasConflict (p ++ rest) = hasConflict (q ++ rest)) ↔
      demands p = demands q := by
  constructor
  · intro same
    apply Prod.ext
    · have low := same [(true,true)]
      simpa [hasConflict,demands_append,mergeDemands,demands] using low
    · have high := same [(false,false)]
      simpa [hasConflict,demands_append,mergeDemands,demands] using high
  · intro same rest
    unfold hasConflict
    rw [demands_append,demands_append,same]

def demandRepresentative (d : PairBits) : List PairBits :=
  (if d.1 then [(false,false)] else []) ++ (if d.2 then [(true,true)] else [])

theorem all_demands_attainable (d : PairBits) : demands (demandRepresentative d) = d := by
  obtain ⟨low,high⟩ := d
  cases low <;> cases high <;> decide

theorem exact_summary_needs_four {State : Type} [Fintype State] (encode : List PairBits → State)
    (exact : ∀ p q, encode p = encode q →
      ∀ rest : List PairBits, hasConflict (p ++ rest) = hasConflict (q ++ rest)) :
    4 ≤ Fintype.card State := by
  have injective : Function.Injective (encode ∘ demandRepresentative) := by
    intro a b same
    have eq := (suffix_equivalence_iff_demands ..).mp (exact _ _ same)
    simpa only [all_demands_attainable] using eq
  simpa using Fintype.card_le_of_injective (encode ∘ demandRepresentative) injective

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection.conflict_ofFn
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection.exact_summary_needs_four
