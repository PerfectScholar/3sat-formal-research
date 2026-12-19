import ResidualProbeSharedSeedPairCoverAvoidingEdge
import ResidualProbeSharedSeedPairCoverThresholdClosureNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.AvoidingEdge

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwinQuotient (WeightedQuery weightedWithin readWeight encWeightedQuery)
open FactoredRewrite.Partial.Closure

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev W := encWeightedQuery
private abbrev S := encPair E (encPair N (encPair N N))
private abbrev Row := encPair E N
private abbrev OB := encOption B

set_option maxHeartbeats 1250000

theorem edgePrice_poly : ComputableInPolyTime (fun p : Edges × (Nat × Nat) => edgePrice p.1 p.2)
    (encPair Es E) N := by
  let table := fst Es E
  let e := snd Es E
  exact binary_min' (WeightedTwins.readWeight_poly.comp (table.prod e.fst'))
    (WeightedTwins.readWeight_poly.comp (table.prod e.snd'))

theorem contribution_poly :
    ComputableInPolyTime (fun p : ((Nat × Nat) × Nat) × Nat => contribution p.1.1 p.1.2 p.2)
      (encPair Row N) N := by
  let row := fst Row N
  let x := snd Row N
  let atEnd := bool_or' (decide_eq' x row.fst'.fst') (decide_eq' x row.fst'.snd')
  exact (atEnd.ite (const 0) row.snd').of_enc_eq (fun p => by
    by_cases a : p.2 = p.1.1.1 <;> by_cases b : p.2 = p.1.1.2 <;> simp [contribution,a,b])

theorem avoiding_poly :
    ComputableInPolyTime (fun p : Summary × Nat => avoiding p.1 p.2) (encPair S N) N := by
  let state := fst S N
  let x := snd S N
  let first := decide_eq' x state.fst'.fst'
  let second := decide_eq' x state.fst'.snd'
  exact (first.ite state.snd'.snd'.fst' (second.ite state.snd'.snd'.snd' state.snd'.fst')).of_enc_eq
    (fun p => by
      by_cases a : p.2 = p.1.1.1 <;> by_cases b : p.2 = p.1.1.2 <;> simp [avoiding,top,a,b])

attribute [local irreducible] contribution avoiding

theorem observe_poly : ComputableInPolyTime (fun p : Summary × ((Nat × Nat) × Nat) =>
    observe p.1 p.2.1 p.2.2) (encPair S Row) S := by
  let s := fst S Row
  let data := snd S Row
  let anchor := s.fst'
  let peak := s.snd'.fst'
  let e := data.fst'
  let weight := data.snd'
  let priorA := avoiding_poly.comp (s.prod e.fst')
  let priorB := avoiding_poly.comp (s.prod e.snd')
  let savedA := binary_max' (avoiding_poly.comp (s.prod anchor.fst'))
    (contribution_poly.comp (data.prod anchor.fst'))
  let savedB := binary_max' (avoiding_poly.comp (s.prod anchor.snd'))
    (contribution_poly.comp (data.prod anchor.snd'))
  let replace := e.prod (weight.prod (priorA.prod priorB))
  let keep := anchor.prod (peak.prod (savedA.prod savedB))
  exact ((binary_lt' peak weight).ite replace keep).of_enc_eq (fun p => by
    by_cases high : p.1.2.1 < p.2.2 <;> simp [observe,top,high])

attribute [local irreducible] edgePrice observe

private theorem record_poly : ComputableInPolyTime
    (fun p : (Edges × Summary) × (Nat × Nat) => observe p.1.2 p.2 (edgePrice p.1.1 p.2))
      (encPair (encPair Es S) E) S := by
  let ctx := fst (encPair Es S) E
  let e := snd (encPair Es S) E
  have price : ComputableInPolyTime (fun p : (Edges × Summary) × (Nat × Nat) => edgePrice p.1.1 p.2)
      (encPair (encPair Es S) E) N := edgePrice_poly.comp (ctx.fst'.prod e)
  exact (observe_poly.comp (ctx.snd'.prod (e.prod price))).of_enc_eq (fun _ => rfl)

private def Fits (b : Nat) (s : Summary) : Prop :=
  s.1.1 < b ∧ s.1.2 < b ∧ top s < b ∧ s.2.2.1 < b ∧ s.2.2.2 < b

private theorem avoiding_fits {b : Nat} {s : Summary} (h : Fits b s) (x : Nat) : avoiding s x < b := by
  rcases h with ⟨_,_,peak,first,second⟩
  unfold avoiding
  split
  next => exact first
  next =>
    split
    next => exact second
    next => exact peak

private theorem observe_fits {b : Nat} {s : Summary} {e : Nat × Nat} {price : Nat}
    (positive : 0 < b) (h : Fits b s) (left : e.1 < b) (right : e.2 < b) (small : price < b) :
    Fits b (observe s e price) := by
  have one (x : Nat) : contribution e price x < b := by
    unfold contribution
    split
    next => exact positive
    next => exact small
  have combined (x : Nat) : max (avoiding s x) (contribution e price x) < b :=
    max_lt (avoiding_fits h x) (one x)
  unfold observe
  split
  next => exact ⟨left,right,small,avoiding_fits h _,avoiding_fits h _⟩
  next => exact ⟨h.1,h.2.1,h.2.2.1,combined _,combined _⟩

theorem summarize_poly : ComputableInPolyTime summarize W S := by
  have capacity : PolyBounded (fun q : WeightedQuery => (W q).length) (fun q => 11*(W q).length+5) :=
    ((PolyBounded.const 11).mul .self).add (.const 5)
  refine (foldlWith_spec (step := fun table s e => observe s e (edgePrice table e))
    ((fst (encPair Es Es) N).snd') ((fst (encPair Es Es) N).fst')
    (const (encOut := S) empty) record_poly
    (fun q _ s => Fits (2^(W q).length) s) ?_ ?_ capacity ?_).1
  · intro q
    have positive := Nat.two_pow_pos (W q).length
    exact ⟨positive,positive,positive,positive,positive⟩
  · intro q before state value trace h
    have used := trace.subset (List.mem_append_right _ (List.mem_singleton_self value))
    have words := input_words q
    have endpoints := words.graph value used
    have price : edgePrice q.1.2 value < 2^(W q).length := by
      unfold edgePrice
      exact (min_le_left ..).trans_lt (words.read (Nat.two_pow_pos _) _)
    exact observe_fits (Nat.two_pow_pos _) h endpoints.1 endpoints.2 price
  · intro q _ s _ h
    obtain ⟨a,b,c,d,e⟩ := h
    have left : (N s.1.1).length ≤ (W q).length := word_bits a
    have right : (N s.1.2).length ≤ (W q).length := word_bits b
    have peak : (N s.2.1).length ≤ (W q).length := word_bits c
    have first : (N s.2.2.1).length ≤ (W q).length := word_bits d
    have second : (N s.2.2.2).length ≤ (W q).length := word_bits e
    change (encPair (encPair N N) (encPair N (encPair N N)) s).length ≤ _
    simp only [length_encPair]
    omega

attribute [local irreducible] summarize

theorem excluded_poly : ComputableInPolyTime excluded W Ns := by
  let X := encPair W S
  let p := fst X N
  let x := snd X N
  let w := WeightedTwins.readWeight_poly.comp (p.fst'.fst'.snd'.prod x)
  let margin := avoiding_poly.comp (p.snd'.prod x)
  let test := binary_lt' p.fst'.snd' (binary_add' w margin)
  have checked := filterWithInput (test := fun (p : WeightedQuery × Summary) x =>
    decide (p.1.2 < readWeight p.1.1.2 x + avoiding p.2 x))
    (vertices_poly.comp (fst W S).fst'.fst') test
  exact checked.comp (id'.prod summarize_poly)

attribute [local irreducible] excluded

theorem forced_poly : ComputableInPolyTime forced W Ns :=
  FixedPadding.neighborsOf_poly.comp ((fst (encPair Es Es) N).fst'.prod excluded_poly)

attribute [local irreducible] FixedPadding.commitPeel forced

theorem peel_poly : ComputableInPolyTime peel W W :=
  (FixedPadding.commitPeel_poly.comp ((id' (encIn := W)).prod forced_poly)).of_enc_eq (fun _ => rfl)

def portfolio (width : Nat) (q : WeightedQuery) : Option Bool :=
  let required := forced q
  if required.isEmpty then Threshold.portfolio width q
  else (Threshold.portfolio width (FixedPadding.commitPeel q required)).orElse (fun _ => Threshold.portfolio width q)

theorem portfolio_after_peel {width : Nat} {q : WeightedQuery} {b : Bool} (pending : forced q ≠ [])
    (h : Threshold.portfolio width (peel q) = some b) : portfolio width q = some b := by
  have nonempty : (forced q).isEmpty = false := Bool.eq_false_iff.mpr (fun empty =>
    pending (List.isEmpty_iff.mp empty))
  change (if (forced q).isEmpty then _ else
    (Threshold.portfolio width (peel q)).orElse (fun _ => Threshold.portfolio width q)) = _
  simp [nonempty,h]

theorem portfolio_exact {width : Nat} {q : WeightedQuery} {b : Bool} (h : portfolio width q = some b) :
    b = true ↔ weightedWithin q := by
  change (if (forced q).isEmpty then Threshold.portfolio width q else
    (Threshold.portfolio width (peel q)).orElse (fun _ => Threshold.portfolio width q)) = some b at h
  split at h
  next => exact Threshold.portfolio_exact h
  next =>
    cases found : Threshold.portfolio width (peel q) with
    | none => exact Threshold.portfolio_exact (by simpa [found] using h)
    | some a =>
      have same : a = b := by simpa [found] using h
      exact same ▸ ((Threshold.portfolio_exact found).trans (peel_exact q))

theorem portfolio_preserves {width : Nat} {q : WeightedQuery} {b : Bool}
    (h : Threshold.portfolio width q = some b) : portfolio width q = some b := by
  change (if (forced q).isEmpty then Threshold.portfolio width q else
    (Threshold.portfolio width (peel q)).orElse (fun _ => Threshold.portfolio width q)) = _
  split
  next => exact h
  next =>
    cases found : Threshold.portfolio width (peel q) with
    | none => simpa [found] using h
    | some a =>
      have same : a = b := Bool.eq_iff_iff.mpr
        (((Threshold.portfolio_exact found).trans (peel_exact q)).trans (Threshold.portfolio_exact h).symm)
      simp [same]

attribute [local irreducible] Threshold.portfolio

theorem portfolio_poly (width : Nat) : ComputableInPolyTime (portfolio width) W OB := by
  let previous := Threshold.portfolio_poly width
  let ctx := encPair W Ns
  let earlier := previous.comp (fst W Ns)
  let late := previous.comp FixedPadding.commitPeel_poly
  let choose := optionElimWithInput (body := fun (_ : WeightedQuery × List Nat) b => some b) late
    earlier ((optionSome B).comp (snd ctx B))
  let noChange := (listIsEmpty' N).comp (snd W Ns)
  exact ((noChange.ite earlier choose).comp (id'.prod forced_poly)).of_enc_eq (fun q => by
    cases found : Threshold.portfolio width (FixedPadding.commitPeel q (forced q)) <;> simp [portfolio,found])

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.AvoidingEdge
