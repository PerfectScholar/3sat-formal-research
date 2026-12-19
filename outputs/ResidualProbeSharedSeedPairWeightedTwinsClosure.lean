import ResidualProbeSharedSeedPairWeightedTwinsNative

/-! Saturation needs only vertex-count fuel and keeps every intermediate encoding polynomial. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.WeightedTwins

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Function
open TwinQuotient (WeightedQuery encWeightedQuery readWeight weightedWithin)

def tick (q : WeightedQuery) : WeightedQuery := (step q).getD q

def close (q : WeightedQuery) : WeightedQuery := tick^[(vertices q.1.1).length] q

theorem tick_exact (q : WeightedQuery) : weightedWithin (tick q) ↔ weightedWithin q := by
  cases h : step q with
  | none => simp [tick,h]
  | some next => simpa [tick,h] using (step_exact h).symm

theorem iterate_exact (q : WeightedQuery) (i : Nat) :
    weightedWithin (tick^[i] q) ↔ weightedWithin q := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [iterate_succ_apply']
    exact (tick_exact _).trans ih

theorem close_exact (q : WeightedQuery) : weightedWithin (close q) ↔ weightedWithin q :=
  iterate_exact q _

theorem iterate_stops (q : WeightedQuery) (i : Nat) (fuel : (vertices q.1.1).toFinset.card ≤ i) :
    step (tick^[i] q) = none := by
  induction i generalizing q with
  | zero =>
    cases h : step q with
    | none => exact h
    | some next => have := step_decreases h; omega
  | succ i ih =>
    cases h : step q with
    | none =>
      have fixed : tick q = q := by simp [tick,h]
      rwa [iterate_fixed fixed]
    | some next =>
      have smaller := step_decreases h
      rw [iterate_succ_apply,show tick q = next by simp [tick,h]]
      exact ih next (by omega)

theorem close_stops (q : WeightedQuery) : step (close q) = none :=
  iterate_stops q _ (List.toFinset_card_le _)

theorem close_idempotent (q : WeightedQuery) : close (close q) = close q := by
  change tick^[(vertices (close q).1.1).length] (close q) = close q
  have fixed : tick (close q) = close q := by simp [tick,close_stops]
  exact iterate_fixed fixed _

private abbrev N := encNat
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev W := encWeightedQuery

private theorem word_bits {x b : Nat} (h : x < 2^b) : (N x).length ≤ b := by
  rw [encNat_apply,Nat.size_eq_bits_len]
  exact Nat.size_le.mpr h

private structure SizeCaps (q : WeightedQuery) (rows bits : Nat) : Prop where
  graphRows : q.1.1.length ≤ rows
  tableRows : q.1.2.length ≤ rows
  graphWords : ∀ p ∈ q.1.1, p.1 < 2^bits ∧ p.2 < 2^bits
  tableWords : ∀ p ∈ q.1.2, p.1 < 2^bits ∧ p.2 < 2^bits
  budgetWord : q.2 < 2^bits

private theorem original_caps (q : WeightedQuery) :
    SizeCaps q (q.1.1.length + q.1.2.length) (W q).length := by
  have value (x : Nat) (bound : (N x).length ≤ (W q).length) : x < 2^(W q).length := by
    rw [encNat_apply,Nat.size_eq_bits_len] at bound
    exact Nat.size_le.mp bound
  have row (es : Edges) (le : (Es es).length ≤ (W q).length) (p : Nat × Nat) (hp : p ∈ es) :
      p.1 < 2^(W q).length ∧ p.2 < 2^(W q).length := by
    have size := (length_le_encList_of_mem E hp).trans le
    change (encPair N N p).length ≤ _ at size
    rw [length_encPair] at size
    exact ⟨value _ (by omega),value _ (by omega)⟩
  have graphSize := length_le_encPair_left Es Es q.1
  have tableSize := length_le_encPair_right Es Es q.1
  have pairSize := length_le_encPair_left (encPair Es Es) N q
  exact ⟨Nat.le_add_right ..,Nat.le_add_left ..,
    row _ (graphSize.trans pairSize),row _ (tableSize.trans pairSize),
    value _ (length_le_encPair_right (encPair Es Es) N q)⟩

private theorem read_below {table : Edges} {bits : Nat}
    (safe : ∀ p ∈ table, p.1 < 2^bits ∧ p.2 < 2^bits) (x : Nat) : readWeight table x < 2^bits := by
  unfold readWeight
  cases found : table.find? (fun p => p.1 == x) with
  | none => exact Nat.two_pow_pos _
  | some p => exact (safe p (List.mem_of_find?_eq_some found)).2

private theorem tick_caps {q : WeightedQuery} {rows bits : Nat} (cap : SizeCaps q rows bits) :
    SizeCaps (tick q) (rows+1) (bits+1) := by
  have widening : 2^bits ≤ 2^(bits+1) := by
    rw [pow_succ]
    omega
  have carry {x : Nat} (bound : x < 2^bits) : x < 2^(bits+1) := bound.trans_le widening
  cases found : pick q.1.1 with
  | none =>
    rw [show tick q = q by simp [tick,step,found]]
    exact ⟨cap.graphRows.trans (Nat.le_succ rows),cap.tableRows.trans (Nat.le_succ rows),
      fun p hp => ⟨carry (cap.graphWords p hp).1,carry (cap.graphWords p hp).2⟩,
      fun p hp => ⟨carry (cap.tableWords p hp).1,carry (cap.tableWords p hp).2⟩,carry cap.budgetWord⟩
  | some p =>
    have valid := pick_some found
    rw [show tick q = applyPair q p by simp [tick,step,found]]
    unfold applyPair
    split
    · have rowBound : (exterior q.1.1 p.2).length ≤ q.1.1.length := List.length_filter_le ..
      have gSize := cap.graphRows
      have tSize := cap.tableRows
      have keptName : p.1 < 2^bits := by
        obtain ⟨e,he,side⟩ := vertices_iff.mp valid.1
        exact side.elim (fun h => h ▸ (cap.graphWords e he).1) (fun h => h ▸ (cap.graphWords e he).2)
      refine ⟨by change (exterior q.1.1 p.2).length ≤ _; omega,?_,?_,?_,?_⟩
      · have len := List.length_filter_le (l := q.1.2) (fun p' => p'.1 != p.2)
        change (q.1.2.filter fun e => e.1 != p.2).length + 1 ≤ rows+1
        omega
      · intro e he
        have before : e ∈ q.1.1 := (Pivot.drop_iff.mp he).1
        exact ⟨carry (cap.graphWords e before).1,carry (cap.graphWords e before).2⟩
      · intro e he
        rcases List.mem_cons.mp he with rfl | tail
        · refine ⟨carry keptName,?_⟩
          change bundled q.1.1 q.1.2 p.1 p.2 < 2^(bits+1)
          have a := read_below cap.tableWords p.1
          have b := read_below cap.tableWords p.2
          unfold bundled
          rw [pow_succ]
          omega
        · have base := cap.tableWords e (List.mem_filter.mp tail).1
          exact ⟨carry base.1,carry base.2⟩
      · exact (Nat.sub_le ..).trans_lt (carry cap.budgetWord)
    · have small : 1 < 2^(bits+1) := by
        rw [pow_succ]
        have := Nat.two_pow_pos bits
        omega
      refine ⟨by simp [rejected],by simp [rejected],?_,?_,?_⟩
      · intro e he
        have eq : e = (0,0) := List.mem_singleton.mp he
        rw [eq]
        exact ⟨by omega,by omega⟩
      · intro e he
        have eq : e = (0,1) := List.mem_singleton.mp he
        rw [eq]
        exact ⟨by omega,small⟩
      · exact Nat.two_pow_pos _

private theorem iterate_caps (q : WeightedQuery) (i : Nat) :
    SizeCaps (tick^[i] q) (q.1.1.length + q.1.2.length + i) ((W q).length+i) := by
  induction i with
  | zero => simpa using original_caps q
  | succ i ih => rw [iterate_succ_apply']; exact tick_caps ih

theorem state_bits (q : WeightedQuery) (i : Nat) (fuel : i ≤ (vertices q.1.1).length) :
    (W (tick^[i] q)).length ≤
      6*(q.1.1.length+q.1.2.length+(vertices q.1.1).length)*
        (6*((W q).length+(vertices q.1.1).length)+3)+3+(W q).length+(vertices q.1.1).length := by
  let s := tick^[i] q
  let r := q.1.1.length + q.1.2.length + (vertices q.1.1).length
  let b := (W q).length + (vertices q.1.1).length
  have rle : q.1.1.length + q.1.2.length + i ≤ r := Nat.add_le_add_left fuel _
  have ble : (W q).length + i ≤ b := Nat.add_le_add_left fuel _
  have caps := iterate_caps q i
  have row_bits {p : Nat × Nat} (h : p.1 < 2^((W q).length+i) ∧ p.2 < 2^((W q).length+i)) :
      (E p).length ≤ 3*b+1 := by
    have l := (word_bits h.1).trans ble
    have r := (word_bits h.2).trans ble
    change (encPair N N p).length ≤ _
    rw [length_encPair]
    omega
  have graph := length_encList_le E s.1.1 (fun p hp => row_bits (caps.graphWords p hp))
  have table := length_encList_le E s.1.2 (fun p hp => row_bits (caps.tableWords p hp))
  have rowLen : 2*(3*b+1)+1 = 6*b+3 := by omega
  rw [rowLen] at graph table
  have gcap : (Es s.1.1).length ≤ r*(6*b+3) :=
    graph.trans (Nat.mul_le_mul_right (6*b+3) (caps.graphRows.trans rle))
  have tcap : (Es s.1.2).length ≤ r*(6*b+3) :=
    table.trans (Nat.mul_le_mul_right (6*b+3) (caps.tableRows.trans rle))
  have budget : (N s.2).length ≤ b := (word_bits caps.budgetWord).trans ble
  change (W s).length ≤ 6*r*(6*b+3)+3+(W q).length+(vertices q.1.1).length
  calc
    (W s).length = 4*(Es s.1.1).length+2*(Es s.1.2).length+3+(N s.2).length := by
      change (encPair (encPair Es Es) N s).length = _
      simp only [length_encPair]
      omega
    _ ≤ 6*(r*(6*b+3))+3+b := by omega
    _ = _ := by rw [Nat.mul_assoc]; dsimp only [b]; omega

theorem tick_poly : ComputableInPolyTime tick W W :=
  optionGetDWithInput step_poly id'

theorem close_poly : ComputableInPolyTime close W W := by
  let g := (fst (encPair Es Es) N).fst'
  let t := (fst (encPair Es Es) N).snd'
  let count := (length_list N).comp (vertices_poly.comp g)
  have grows {α : Type} {f : WeightedQuery → List α} {enc : α ↪ List Bool}
      (run : ComputableInPolyTime f W (encList enc)) :
      PolyBounded (fun q => (W q).length) (fun q => (f q).length) := by
    simpa only [Function.comp_apply,encUnary_apply,List.length_replicate] using
      ((length_list enc).comp run).polyBounded_length
  have verticesCount := grows (vertices_poly.comp g)
  have r := ((grows g).add (grows t)).add verticesCount
  have b := PolyBounded.self.add verticesCount
  have capacity := (((((PolyBounded.const 6).mul r).mul
    (((PolyBounded.const 6).mul b).add (.const 3))).add (.const 3)).add PolyBounded.self).add verticesCount
  exact ComputableInPolyTime.iterate count id' tick_poly capacity state_bits

def fromUnweighted (q : Edges × Nat) : WeightedQuery := close (TwinQuotient.compress q)

theorem fromUnweighted_exact (q : Edges × Nat) :
    weightedWithin (fromUnweighted q) ↔ DoubleCover.Tie.FixedPoint.within q :=
  (close_exact _).trans (TwinQuotient.compress_exact q)

theorem fromUnweighted_poly :
    ComputableInPolyTime fromUnweighted (encPair Es N) W :=
  close_poly.comp TwinQuotient.compress_poly

namespace Coverage

def switchGraph : Edges := [(0,1),(0,2),(1,2),(2,3)]

def switchQuery (k : Nat) : WeightedQuery := ((switchGraph,[(0,2),(1,5),(2,11),(3,7)]),k)

theorem open_quotient_fixed : TwinQuotient.quotient switchGraph = switchGraph := by
  decide +kernel

theorem alternating_discovery :
    let q := switchQuery 13
    let q₁ := tick q
    let q₂ := tick q₁
    (pick q.1.1).any (fun p => adjacent q.1.1 p.1 p.2) = true ∧
    (pick q₁.1.1).any (fun p => !(adjacent q₁.1.1 p.1 p.2)) = true ∧
    (pick q₂.1.1).any (fun p => adjacent q₂.1.1 p.1 p.2) = true := by
  decide +kernel

theorem alternating_answers :
    (close (switchQuery 13)).1.1 = [] ∧ close (switchQuery 12) = rejected ∧
    weightedWithin (switchQuery 13) ∧ ¬weightedWithin (switchQuery 12) := by
  have yes : (close (switchQuery 13)).1.1 = [] := by decide +kernel
  have no : close (switchQuery 12) = rejected := by decide +kernel
  refine ⟨yes,no,(close_exact _).mp ⟨∅,?_,by simp⟩,?_⟩
  · rw [yes]
    intro e he
    exact (List.not_mem_nil he).elim
  · intro h
    exact rejected_false (no ▸ (close_exact _).mpr h)

def cycleFive : Edges := [(0,1),(1,2),(2,3),(3,4),(4,0)]

theorem unchanged_cycle : close (TwinQuotient.compress (cycleFive,3)) =
    TwinQuotient.compress (cycleFive,3) ∧ step (TwinQuotient.compress (cycleFive,3)) = none := by
  decide +kernel

end Coverage

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.WeightedTwins
