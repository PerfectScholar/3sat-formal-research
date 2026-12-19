import ResidualProbeSharedSeedPairCoverFactoredClosureBounds
import ResidualProbeSharedSeedPairCoverFactoredPartialNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Function
open TwinQuotient (WeightedQuery weightedWithin)

private abbrev N := encNat
private abbrev B := encBool
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev W := encPair (encPair Es Es) N
private abbrev OW := encOption W
private abbrev S := encPair B W

set_option maxHeartbeats 1300000

theorem word_bits {x b : Nat} (h : x < 2^b) : (N x).length ≤ b := by
  rw [encNat_apply,Nat.size_eq_bits_len]
  exact Nat.size_le.mpr h

theorem input_words (q : WeightedQuery) : Words q (2^(W q).length) := by
  have value (x : Nat) (h : (N x).length ≤ (W q).length) : x < 2^(W q).length := by
    rw [encNat_apply,Nat.size_eq_bits_len] at h
    exact Nat.size_le.mp h
  have row (g : Edges) (h : (Es g).length ≤ (W q).length) (e : Nat × Nat) (he : e ∈ g) :
      e.1 < 2^(W q).length ∧ e.2 < 2^(W q).length := by
    have size := (length_le_encList_of_mem E he).trans h
    change (encPair N N e).length ≤ _ at size
    rw [length_encPair] at size
    exact ⟨value _ (by omega),value _ (by omega)⟩
  have pairSize := length_le_encPair_left (encPair Es Es) N q
  exact ⟨row _ ((length_le_encPair_left Es Es q.1).trans pairSize),
    row _ ((length_le_encPair_right Es Es q.1).trans pairSize),
    value _ (length_le_encPair_right (encPair Es Es) N q)⟩

private theorem enc_caps {q : WeightedQuery} {n g w r b : Nat}
    (h : Caps q n g w b) (maxGraph : g ≤ r) (maxWeights : w ≤ r) :
    (W q).length ≤ 6*r*(6*b+3)+3+b := by
  have row {e : Nat × Nat} (words : e.1 < 2^b ∧ e.2 < 2^b) : (E e).length ≤ 3*b+1 := by
    have left := word_bits words.1
    have right := word_bits words.2
    change (encPair N N e).length ≤ _
    rw [length_encPair]
    omega
  have edges := length_encList_le E q.1.1 (fun e he => row (h.words.graph e he))
  have table := length_encList_le E q.1.2 (fun e he => row (h.words.weights e he))
  have rowWidth : 2*(3*b+1)+1 = 6*b+3 := by omega
  rw [rowWidth] at edges table
  have left := edges.trans (Nat.mul_le_mul_right (6*b+3) (h.graph.trans maxGraph))
  have right := table.trans (Nat.mul_le_mul_right (6*b+3) (h.table.trans maxWeights))
  change (Es q.1.1).length ≤ r*(6*b+3) at left
  change (Es q.1.2).length ≤ r*(6*b+3) at right
  have bound := word_bits h.words.budget
  change (encPair (encPair Es Es) N q).length ≤ _
  rw [length_encPair,length_encPair,Nat.mul_assoc]
  omega

def rowLimit (q : WeightedQuery) : Nat := q.1.1.length + q.1.2.length + fuel q * fuel q
def bitLimit (q : WeightedQuery) : Nat := (W q).length + fuel q * wordGrowth (fuel q)

theorem state_bits_of {advance : WeightedQuery → WeightedQuery}
    (preserved : ∀ {s : WeightedQuery} {n graphRows weightRows bits : Nat},
      1 ≤ n → n*n ≤ graphRows → Caps s n graphRows weightRows bits →
      Caps (advance s) n graphRows (weightRows+n) (bits+wordGrowth n))
    (q : WeightedQuery) (i : Nat) (within : i ≤ fuel q) :
    (W (advance^[i] q)).length ≤ 6*(rowLimit q)*(6*(bitLimit q)+3)+3+bitLimit q := by
  let n := fuel q
  let g := q.1.1.length+n*n
  have live : 1 ≤ n := by dsimp [n,fuel]; omega
  have room : n*n ≤ g := Nat.le_add_left ..
  have initial : Caps q n g q.1.2.length (W q).length :=
    ⟨Nat.le_add_right ..,Nat.le_add_right ..,Nat.le_refl _,input_words q⟩
  have caps := iterate_caps_of preserved live room initial i
  have final : Caps (advance^[i] q) n g (q.1.2.length+i*n) (bitLimit q) :=
    ⟨caps.vertices,caps.graph,caps.table,caps.words.mono (Nat.pow_le_pow_right (by decide)
      (Nat.add_le_add_left (Nat.mul_le_mul_right (wordGrowth n) within) _))⟩
  refine enc_caps final ?_ ?_
  · dsimp [rowLimit,g,n]
    omega
  · have mul := Nat.mul_le_mul_right n within
    dsimp [rowLimit,n] at *
    omega

theorem state_bits (width : Nat) (q : WeightedQuery) (i : Nat) (within : i ≤ fuel q) :
    (W ((tick width)^[i] q)).length ≤ 6*(rowLimit q)*(6*(bitLimit q)+3)+3+bitLimit q :=
  state_bits_of tick_caps q i within

theorem tidy_poly : ComputableInPolyTime tidy W W := by
  let q := fst (encPair Es Es) N
  let graph := (AutarkyProfile.dedup_poly E).comp q.fst'
  exact (graph.prod q.snd').prod (snd (encPair Es Es) N)

attribute [local irreducible] tidy Partial.discover

theorem boundary_poly (width : Nat) :
    ComputableInPolyTime (fun q => (Partial.discover width q).map tidy) W OW :=
  optionMapWithInput (f := fun (_ : WeightedQuery) q => tidy q) (Partial.discover_poly width)
    (tidy_poly.comp (snd W W))

theorem step_poly (width : Nat) : ComputableInPolyTime (step width) W OW := by
  let done := decide_eq' (id' (encIn := W)) (const (encOut := W) WeightedTwins.rejected)
  exact (done.ite (const none) (boundary_poly width)).of_enc_eq (fun q => by
    by_cases terminal : q = WeightedTwins.rejected <;> simp [step,terminal])

attribute [local irreducible] step

theorem scan_poly_of {move : WeightedQuery → Option WeightedQuery} (native : ComputableInPolyTime move W OW) :
    ComputableInPolyTime (Schedule.scan move) S S := by
  let current := snd B W
  let absent := (const (encIn := S) (encOut := B) true).prod current
  let present := (const (encIn := encPair S W) (encOut := B) false).prod (snd S W)
  let branch := optionElimWithInput (body := fun (_ : Scan) out => (false,out))
    (native.comp current) absent present
  exact ((fst B W).ite (id' (encIn := S)) branch).of_enc_eq (fun _ => rfl)

theorem scan_poly (width : Nat) : ComputableInPolyTime (scan width) S S := scan_poly_of (step_poly width)

theorem fuel_poly : ComputableInPolyTime fuel W encUnary :=
  unary_add' ((length_list N).comp (vertices_poly.comp (fst (encPair Es Es) N).fst')) (const 1)

theorem close_poly_of {move : WeightedQuery → Option WeightedQuery} (native : ComputableInPolyTime move W OW)
    (preserved : ∀ {s : WeightedQuery} {n graphRows weightRows bits : Nat},
      1 ≤ n → n*n ≤ graphRows → Caps s n graphRows weightRows bits →
      Caps (Schedule.tick move s) n graphRows (weightRows+n) (bits+wordGrowth n)) :
    ComputableInPolyTime (fun q => ((Schedule.scan move)^[fuel q] (false,q)).2) W W := by
  let base := fst (encPair Es Es) N
  let start := (const (encIn := W) (encOut := B) false).prod (id' (encIn := W))
  have listLength (f : WeightedQuery → Edges) (p : ComputableInPolyTime f W Es) :
      PolyBounded (fun q => (W q).length) (fun q => (f q).length) := by
    simpa only [Function.comp_apply,encUnary_apply,List.length_replicate] using
      ((length_list E).comp p).polyBounded_length
  have rounds := fuel_poly.polyBounded
  have rows : PolyBounded (fun q => (W q).length) rowLimit :=
    ((listLength _ base.fst').add (listLength _ base.snd')).add (rounds.mul rounds)
  have widthBound : PolyBounded (fun q => (W q).length) bitLimit :=
    PolyBounded.self.add (rounds.mul ((rounds.add (.const 2)).mul (.const 2)))
  have capacity := (PolyBounded.const 3).add
    (((((PolyBounded.const 6).mul rows).mul
      (((PolyBounded.const 6).mul widthBound).add (.const 3))).add (.const 3)).add widthBound)
  have iterate := ComputableInPolyTime.iterate fuel_poly start (scan_poly_of native) capacity (fun q i upto => by
    change (S ((Schedule.scan move)^[i] (false,q))).length ≤ _
    change (encPair B W ((Schedule.scan move)^[i] (false,q))).length ≤ _
    rw [length_encPair,Schedule.scan_iterates]
    simp only [encBool_apply,List.length_singleton]
    have size := state_bits_of preserved q i upto
    omega)
  exact (snd B W).comp iterate

theorem close_poly (width : Nat) : ComputableInPolyTime (close width) W W :=
  close_poly_of (step_poly width) tick_caps

def finish (q : WeightedQuery) : Option Bool :=
  if q = WeightedTwins.rejected then some false else if q.1.1.isEmpty then some true else none

theorem finish_exact {q : WeightedQuery} {b : Bool} (h : finish q = some b) :
    b = true ↔ weightedWithin q := by
  by_cases terminal : q = WeightedTwins.rejected
  · have eq : false = b := by simpa [finish,terminal] using h
    subst b
    simp [terminal,WeightedTwins.rejected_false]
  · by_cases empty : q.1.1.isEmpty = true
    · have eq : true = b := by simpa [finish,terminal,empty] using h
      subst b
      refine ⟨fun _ => ⟨∅,?_,by simp⟩,fun _ => rfl⟩
      rw [List.isEmpty_iff.mp empty]
      intro e he
      exact (List.not_mem_nil he).elim
    · simp [finish,terminal,empty] at h

theorem finish_poly : ComputableInPolyTime finish W (encOption B) := by
  let reject := decide_eq' (id' (encIn := W)) (const (encOut := W) WeightedTwins.rejected)
  let empty := (listIsEmpty' E).comp (fst (encPair Es Es) N).fst'
  let yes := const (encIn := W) (encOut := encOption B) (some true)
  let no := const (encIn := W) (encOut := encOption B) (some false)
  apply (reject.ite no (empty.ite yes (const none))).of_enc_eq
  intro q
  by_cases h : q = WeightedTwins.rejected <;> simp [finish,h]

def solve (width : Nat) (q : WeightedQuery) : Option Bool := finish (close width q)

theorem solve_exact {width : Nat} {q : WeightedQuery} {b : Bool} (h : solve width q = some b) :
    b = true ↔ weightedWithin q :=
  (finish_exact h).trans (close_exact width q)

theorem solve_poly (width : Nat) : ComputableInPolyTime (solve width) W (encOption B) :=
  finish_poly.comp (close_poly width)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure
