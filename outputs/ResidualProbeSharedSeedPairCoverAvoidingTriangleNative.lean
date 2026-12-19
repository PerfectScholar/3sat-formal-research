import ResidualProbeSharedSeedPairCoverAvoidingTriangle
import ResidualProbeSharedSeedPairCoverAvoidingEdgeNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.AvoidingTriangle

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwinQuotient (WeightedQuery weightedWithin readWeight encWeightedQuery)
open FactoredRewrite.Partial.Closure

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev W := encWeightedQuery
private abbrev T := encPair N E
private abbrev Ts := encList T
private abbrev Row := encPair T N
private abbrev S := encPair T (encPair N (encPair N E))
private abbrev SE := encPair E (encPair N E)
private abbrev OB := encOption B

set_option maxHeartbeats 1250000

private theorem adjacent_poly :
    ComputableInPolyTime (fun p : Edges × (Nat × Nat) => adjacent p.1 p.2.1 p.2.2)
      (encPair Es E) B := by
  let g := fst Es E
  let e := snd Es E
  exact bool_or' (contains g e) (contains g (e.snd'.prod e.fst'))

theorem triangles_poly : ComputableInPolyTime triangles Es Ts := by
  let support := encPair Es Ns
  let first := encPair support N
  let second := encPair first N
  let f := fst first N
  let b := snd first N
  let ab := adjacent_poly.comp (f.fst'.fst'.prod (f.snd'.prod b))
  have seconds := filterWithInput
    (test := fun (p : (Edges × List Nat) × Nat) b => decide (p.2 < b) && adjacent p.1.1 p.2 b)
    (fst support N).snd' (bool_and' (binary_lt' f.snd' b) ab)
  let p := fst second N
  let c := snd second N
  let g := p.fst'.fst'.fst'
  let a := p.fst'.snd'
  let b := p.snd'
  let ac := adjacent_poly.comp (g.prod (a.prod c))
  let bc := adjacent_poly.comp (g.prod (b.prod c))
  have thirds := filterWithInput
    (test := fun (p : ((Edges × List Nat) × Nat) × Nat) c => decide (p.2 < c) &&
      adjacent p.1.1.1 p.1.2 c && adjacent p.1.1.1 p.2 c)
    (fst first N).fst'.snd' (bool_and' (bool_and' (binary_lt' b c) ac) bc)
  have batch := mapWithInput (f := fun (p : ((Edges × List Nat) × Nat) × Nat) c => (p.1.2,p.2,c))
    thirds (a.prod (b.prod c))
  have byFirst := flatMapWithInput (f := fun (p : (Edges × List Nat) × Nat) b =>
    (p.1.2.filter fun c => decide (b < c) && adjacent p.1.1 p.2 c && adjacent p.1.1 b c).map
      fun c => (p.2,b,c)) seconds batch
  have all := flatMapWithInput (f := fun (p : Edges × List Nat) a =>
    (p.2.filter fun b => decide (a < b) && adjacent p.1 a b).flatMap fun b =>
      (p.2.filter fun c => decide (b < c) && adjacent p.1 a c && adjacent p.1 b c).map
        fun c => (a,b,c)) (snd Es Ns) byFirst
  exact all.comp (id'.prod vertices_poly)

theorem trianglePrice_poly : ComputableInPolyTime (fun p : Edges × Triangle => trianglePrice p.1 p.2)
    (encPair Es T) N := by
  let table := fst Es T
  let t := snd Es T
  let a := WeightedTwins.readWeight_poly.comp (table.prod t.fst')
  let b := WeightedTwins.readWeight_poly.comp (table.prod t.snd'.fst')
  let c := WeightedTwins.readWeight_poly.comp (table.prod t.snd'.snd')
  exact binary_min' (binary_add' a b) (binary_min' (binary_add' a c) (binary_add' b c))

theorem contribution_poly :
    ComputableInPolyTime (fun p : (Triangle × Nat) × Nat => contribution p.1.1 p.1.2 p.2)
      (encPair Row N) N := by
  let row := fst Row N
  let x := snd Row N
  let a := decide_eq' x row.fst'.fst'
  let b := decide_eq' x row.fst'.snd'.fst'
  let c := decide_eq' x row.fst'.snd'.snd'
  exact ((bool_or' a (bool_or' b c)).ite (const 0) row.snd').of_enc_eq (fun p => by
    by_cases a : p.2 = p.1.1.1 <;> by_cases b : p.2 = p.1.1.2.1 <;> by_cases c : p.2 = p.1.1.2.2 <;>
      simp [contribution,a,b,c])

theorem avoiding_poly :
    ComputableInPolyTime (fun p : Summary × Nat => avoiding p.1 p.2) (encPair S N) N := by
  let s := fst S N
  let x := snd S N
  let a := decide_eq' x s.fst'.fst'
  let b := decide_eq' x s.fst'.snd'.fst'
  let c := decide_eq' x s.fst'.snd'.snd'
  exact (a.ite s.snd'.snd'.fst' (b.ite s.snd'.snd'.snd'.fst'
    (c.ite s.snd'.snd'.snd'.snd' s.snd'.fst'))).of_enc_eq (fun p => by
    by_cases a : p.2 = p.1.1.1 <;> by_cases b : p.2 = p.1.1.2.1 <;> by_cases c : p.2 = p.1.1.2.2 <;>
      simp [avoiding,top,a,b,c])

attribute [local irreducible] contribution avoiding

theorem observe_poly : ComputableInPolyTime (fun p : Summary × (Triangle × Nat) =>
    observe p.1 p.2.1 p.2.2) (encPair S Row) S := by
  let s := fst S Row
  let data := snd S Row
  let anchor := s.fst'
  let peak := s.snd'.fst'
  let t := data.fst'
  let price := data.snd'
  let previous {f : Summary × (Triangle × Nat) → Nat}
      (tf : ComputableInPolyTime f (encPair S Row) N) :=
    avoiding_poly.comp (s.prod tf)
  let saved {f : Summary × (Triangle × Nat) → Nat}
      (tf : ComputableInPolyTime f (encPair S Row) N) :=
    binary_max' (previous tf) (contribution_poly.comp (data.prod tf))
  let replace := t.prod (price.prod
    ((previous t.fst').prod ((previous t.snd'.fst').prod (previous t.snd'.snd'))))
  let keep := anchor.prod (peak.prod
    ((saved anchor.fst').prod ((saved anchor.snd'.fst').prod (saved anchor.snd'.snd'))))
  exact ((binary_lt' peak price).ite replace keep).of_enc_eq (fun p => by
    by_cases high : p.1.2.1 < p.2.2 <;> simp [observe,top,high])

attribute [local irreducible] trianglePrice observe

private theorem record_poly : ComputableInPolyTime
    (fun p : (Edges × Summary) × Triangle =>
      observe p.1.2 p.2 (trianglePrice p.1.1 p.2)) (encPair (encPair Es S) T) S := by
  let ctx := fst (encPair Es S) T
  let t := snd (encPair Es S) T
  let price := trianglePrice_poly.comp (ctx.fst'.prod t)
  exact (observe_poly.comp (ctx.snd'.prod (t.prod price))).of_enc_eq (fun _ => rfl)

private def Fits (b : Nat) (s : Summary) : Prop :=
  s.1.1 < b ∧ s.1.2.1 < b ∧ s.1.2.2 < b ∧ top s < b ∧
    s.2.2.1 < b ∧ s.2.2.2.1 < b ∧ s.2.2.2.2 < b

private theorem avoiding_fits {b : Nat} {s : Summary} (h : Fits b s) (x : Nat) : avoiding s x < b := by
  obtain ⟨_,_,_,peak,first,second,third⟩ := h
  unfold avoiding
  split
  · exact first
  · split
    · exact second
    · split
      · exact third
      · exact peak

private theorem observe_fits {b : Nat} {s : Summary} {t : Triangle} {price : Nat}
    (h : Fits b s) (first : t.1 < b) (second : t.2.1 < b) (third : t.2.2 < b) (small : price < b) :
    Fits b (observe s t price) := by
  have saved (x : Nat) : max (avoiding s x) (contribution t price x) < b :=
    max_lt (avoiding_fits h x) ((contribution_le ..).trans_lt small)
  unfold observe
  split
  · exact ⟨first,second,third,small,avoiding_fits h _,avoiding_fits h _,avoiding_fits h _⟩
  · exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,saved _,saved _,saved _⟩

theorem summarize_poly : ComputableInPolyTime summarize W S := by
  have capacity : PolyBounded (fun q : WeightedQuery => (W q).length) (fun q => 24*(W q).length+34) :=
    ((PolyBounded.const 24).mul .self).add (.const 34)
  refine (foldlWith_spec (step := fun table s t => observe s t (trianglePrice table t))
    ((fst (encPair Es Es) N).snd') (triangles_poly.comp (fst (encPair Es Es) N).fst')
    (const (encOut := S) empty) record_poly
    (fun q _ s => Fits (2^((W q).length+1)) s) ?_ ?_ capacity ?_).1
  · intro q
    have positive := Nat.two_pow_pos ((W q).length+1)
    exact ⟨positive,positive,positive,positive,positive,positive,positive⟩
  · intro q before state value trace h
    have used := trace.subset (List.mem_append_right _ (List.mem_singleton_self value))
    have words := input_words q
    obtain ⟨first,second,third,_,_,_,_,_⟩ := mem_triangles.mp used
    have label (x : Nat) (present : x ∈ vertices q.1.1) : x < 2^((W q).length+1) := by
      obtain ⟨e,mem,endpoint⟩ := vertices_iff.mp present
      have endpoints := words.graph e mem
      have small : x < 2^(W q).length := endpoint.elim (· ▸ endpoints.1) (· ▸ endpoints.2)
      rw [pow_succ, Nat.mul_two]
      omega
    have weight : trianglePrice q.1.2 value < 2^((W q).length+1) := by
      have a : readWeight q.1.2 value.1 < 2^(W q).length := words.read (Nat.two_pow_pos _) _
      have b : readWeight q.1.2 value.2.1 < 2^(W q).length := words.read (Nat.two_pow_pos _) _
      rw [pow_succ, Nat.mul_two]
      unfold trianglePrice
      exact (min_le_left ..).trans_lt (Nat.add_lt_add a b)
    exact observe_fits h (label _ first) (label _ second) (label _ third) weight
  · intro q _ s _ h
    obtain ⟨a,b,c,d,e,f,g⟩ := h
    have aLen : (N s.1.1).length ≤ (W q).length+1 := word_bits a
    have bLen : (N s.1.2.1).length ≤ (W q).length+1 := word_bits b
    have cLen : (N s.1.2.2).length ≤ (W q).length+1 := word_bits c
    have dLen : (N s.2.1).length ≤ (W q).length+1 := word_bits d
    have eLen : (N s.2.2.1).length ≤ (W q).length+1 := word_bits e
    have fLen : (N s.2.2.2.1).length ≤ (W q).length+1 := word_bits f
    have gLen : (N s.2.2.2.2).length ≤ (W q).length+1 := word_bits g
    change (encPair (encPair N (encPair N N)) (encPair N (encPair N (encPair N N))) s).length ≤ _
    simp only [length_encPair]
    omega

attribute [local irreducible] summarize AvoidingEdge.summarize

theorem excluded_poly : ComputableInPolyTime excluded W Ns := by
  let states := encPair SE S
  let X := encPair W states
  let p := fst X N
  let x := snd X N
  let weight := WeightedTwins.readWeight_poly.comp (p.fst'.fst'.snd'.prod x)
  let oldMargin := AvoidingEdge.avoiding_poly.comp (p.snd'.fst'.prod x)
  let triMargin := avoiding_poly.comp (p.snd'.snd'.prod x)
  let test := binary_lt' p.fst'.snd' (binary_add' weight (binary_max' oldMargin triMargin))
  have checked := filterWithInput (test := fun (p : WeightedQuery × (AvoidingEdge.Summary × Summary)) x =>
    decide (p.1.2 < readWeight p.1.1.2 x + max (AvoidingEdge.avoiding p.2.1 x) (avoiding p.2.2 x)))
    (vertices_poly.comp (fst W states).fst'.fst') test
  exact checked.comp (id'.prod (AvoidingEdge.summarize_poly.prod summarize_poly))

attribute [local irreducible] excluded

theorem forced_poly : ComputableInPolyTime forced W Ns :=
  FixedPadding.neighborsOf_poly.comp ((fst (encPair Es Es) N).fst'.prod excluded_poly)

attribute [local irreducible] FixedPadding.commitPeel forced

theorem peel_poly : ComputableInPolyTime peel W W :=
  (FixedPadding.commitPeel_poly.comp ((id' (encIn := W)).prod forced_poly)).of_enc_eq (fun _ => rfl)

def portfolio (width : Nat) (q : WeightedQuery) : Option Bool :=
  let required := forced q
  if required.isEmpty then AvoidingEdge.portfolio width q
  else (AvoidingEdge.portfolio width (FixedPadding.commitPeel q required)).orElse (fun _ => AvoidingEdge.portfolio width q)

theorem portfolio_after_peel {width : Nat} {q : WeightedQuery} {b : Bool} (pending : forced q ≠ [])
    (h : AvoidingEdge.portfolio width (peel q) = some b) : portfolio width q = some b := by
  have nonempty : (forced q).isEmpty = false := Bool.eq_false_iff.mpr (fun empty =>
    pending (List.isEmpty_iff.mp empty))
  change (if (forced q).isEmpty then _ else
    (AvoidingEdge.portfolio width (peel q)).orElse (fun _ => AvoidingEdge.portfolio width q)) = _
  simp [nonempty,h]

theorem portfolio_exact {width : Nat} {q : WeightedQuery} {b : Bool} (h : portfolio width q = some b) :
    b = true ↔ weightedWithin q := by
  change (if (forced q).isEmpty then AvoidingEdge.portfolio width q else
    (AvoidingEdge.portfolio width (peel q)).orElse (fun _ => AvoidingEdge.portfolio width q)) = some b at h
  split at h
  next => exact AvoidingEdge.portfolio_exact h
  next =>
    cases found : AvoidingEdge.portfolio width (peel q) with
    | none => exact AvoidingEdge.portfolio_exact (by simpa [found] using h)
    | some a =>
      have same : a = b := by simpa [found] using h
      exact same ▸ ((AvoidingEdge.portfolio_exact found).trans (peel_exact q))

theorem portfolio_preserves {width : Nat} {q : WeightedQuery} {b : Bool}
    (h : AvoidingEdge.portfolio width q = some b) : portfolio width q = some b := by
  change (if (forced q).isEmpty then AvoidingEdge.portfolio width q else
    (AvoidingEdge.portfolio width (peel q)).orElse (fun _ => AvoidingEdge.portfolio width q)) = _
  split
  next => exact h
  next =>
    cases found : AvoidingEdge.portfolio width (peel q) with
    | none => simpa [found] using h
    | some a =>
      have same : a = b := Bool.eq_iff_iff.mpr
        (((AvoidingEdge.portfolio_exact found).trans (peel_exact q)).trans (AvoidingEdge.portfolio_exact h).symm)
      simp [same]

attribute [local irreducible] AvoidingEdge.portfolio

theorem portfolio_poly (width : Nat) : ComputableInPolyTime (portfolio width) W OB := by
  let previous := AvoidingEdge.portfolio_poly width
  let ctx := encPair W Ns
  let earlier := previous.comp (fst W Ns)
  let late := previous.comp FixedPadding.commitPeel_poly
  let choose := optionElimWithInput (body := fun (_ : WeightedQuery × List Nat) b => some b) late
    earlier ((optionSome B).comp (snd ctx B))
  let noChange := (listIsEmpty' N).comp (snd W Ns)
  exact ((noChange.ite earlier choose).comp (id'.prod forced_poly)).of_enc_eq (fun q => by
    cases found : AvoidingEdge.portfolio width (FixedPadding.commitPeel q (forced q)) <;> simp [portfolio,found])

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.AvoidingTriangle
