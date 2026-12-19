import ResidualSignedChoiceHallCoverageAnchorEvidence
import ResidualSignedChoiceHallCoverageAnchorEntailment

/-! Unbounded agreement between local ternary witnesses does not decide a marked relation. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1500000

private theorem source_tails_exact (n : Nat) (g : CNF Nat) (b : Bool) :
    observedTails (PairEntailment.reduce n g) (0,1,b) =
      if b then ∅ else (Finset.range n).image PairEntailment.tailName := by
  ext s
  rw [observed_iff]
  change ((0,1,b),s) ∈ TernaryPairEvidence.witnesses
      (PairEntailment.image n (SupportBlindReduction.reduceThreeSAT g)) ↔ _
  rw [PairEntailment.pair_witness_iff]
  cases b
  · rw [ite_eq_right Bool.false_ne_true]
    simp only [true_and,Finset.mem_image,Finset.mem_range]
    exact exists_congr (fun _ => and_congr_right (fun _ => eq_comm))
  · simp

theorem marked_pair_witness_counts (n : Nat) (f : CNF Nat) (b : Bool) :
    let p := markedPair n f
    (observedTails p.1 (p.2.1,p.2.2,b)).card = if b then 0 else n := by
  let p := markedPair n f
  let source := PairEntailment.reduce n f
  obtain ⟨left,right,readsLeft,readsRight⟩ := marked_pair_names n f
  have three : ∀ r ∈ source,r.length = 3 := fun r used => ((pair_shape n f).1 r used).1
  have same := cardinal_observed_tails three
    (show p.2.1 ∈ (rawQuotient source).vars from left)
    (show p.2.2 ∈ (rawQuotient source).vars from right) b
  change (observedTails ((rawQuotient source)) (p.2.1,p.2.2,b)).card = _
  rw [same,show parent source p.2.1 = 0 from readsLeft,
    show parent source p.2.2 = 1 from readsRight,pair_core,source_tails_exact]
  have unique : Function.Injective PairEntailment.tailName := by
    intro x y equal
    unfold PairEntailment.tailName at equal
    omega
  cases b <;> simp [Finset.card_image_of_injective _ unique]

theorem corroborated_pair (n : Nat) (f : CNF Nat) (many : 2 ≤ n) :
    let p := markedPair n f
    (p.2.1,p.2.2,false) ∈ TernaryPairEvidence.evidence p.1 := by
  let p := markedPair n f
  have yesCount : (observedTails p.1 (p.2.1,p.2.2,false)).card = n :=
    marked_pair_witness_counts n f false
  have noCount : (observedTails p.1 (p.2.1,p.2.2,true)).card = 0 :=
    marked_pair_witness_counts n f true
  have enough : 1 < (observedTails p.1 (p.2.1,p.2.2,false)).card := by omega
  obtain ⟨s,hs,t,ht,diff⟩ := Finset.one_lt_card.mp enough
  apply (TernaryPairEvidence.edge_iff ..).mpr
  refine ⟨⟨s,t,diff,(observed_iff ..).mp hs,(observed_iff ..).mp ht⟩,?_⟩
  intro u flipped
  have impossible := (observed_iff ..).mpr flipped
  change u ∈ observedTails p.1 (p.2.1,p.2.2,true) at impossible
  rw [Finset.card_eq_zero.mp noCount] at impossible
  exact Finset.notMem_empty _ impossible

def growingMarked (f : CNF Nat) : MarkedCore := markedPair (f.length+2) f

theorem growing_marked_poly : ComputableInPolyTime growingMarked encCNF encMarkedCore :=
  (mark_poly.comp (PairEntailment.growing_poly.prod
    (const (encOut := encPair encNat encNat) (0,1)))).of_enc_eq (fun _ => rfl)

theorem growing_marked_boundary (f : CNF Nat) :
    let p := growingMarked f
    (observedTails p.1 (p.2.1,p.2.2,false)).card = f.length+2 ∧
    (observedTails p.1 (p.2.1,p.2.2,true)).card = 0 ∧
    (ForcesEquality p ↔ f ∉ ThreeSAT) :=
  ⟨marked_pair_witness_counts _ _ false,marked_pair_witness_counts _ _ true,marked_pair_equal _ _⟩

theorem P_eq_NP_of_corroborated_solver (k : Nat) (ask : MarkedCore → Bool)
    (runtime : ComputableInPolyTime ask encMarkedCore encBool)
    (correct : ∀ p, p.2.1 ≠ p.2.2 → ExtendsMarks p false false → ExtendsMarks p true true →
      k ≤ (observedTails p.1 (p.2.1,p.2.2,false)).card →
      (observedTails p.1 (p.2.1,p.2.2,true)).card = 0 →
      (ask p = true ↔ ForcesEquality p))
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc := by
  apply P_eq_NP_of_marked_image_solver (k+2) ask runtime _ enc
  intro f
  have count : (observedTails (markedPair (k+2) f).1
    ((markedPair (k+2) f).2.1,(markedPair (k+2) f).2.2,false)).card = k+2 :=
    marked_pair_witness_counts _ _ false
  exact correct _ (marked_pair_distinct _ _)
    ((marked_pair_phase _ _ false false).mpr (Or.inl rfl))
    ((marked_pair_phase _ _ true true).mpr (Or.inl rfl))
    (by omega) (marked_pair_witness_counts _ _ true)

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors
