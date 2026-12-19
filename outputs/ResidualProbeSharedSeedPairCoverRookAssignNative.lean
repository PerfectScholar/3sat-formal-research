import ResidualProbeSharedSeedPairCoverRookAssignment
import ResidualProbeSharedSeedPairCoverRookChecksNative
import CslibFrontier.Algorithms.WordRAM.Hungarian.Programs
import CslibFrontier.Computability.WordRAM.Turing
import CslibFrontier.Computability.WordRAM.Native
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.RookLayout

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Function
open TwinQuotient (WeightedQuery readWeight)
open WeightedTwins (readWeight_poly)

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev C := encPair N E
private abbrev L := encList C
private abbrev D := encPair Es L
private abbrev W := encPair (encPair Es Es) N

set_option maxHeartbeats 1700000

private theorem byPlace_poly :
    ComputableInPolyTime (fun p : Layout × (Nat × Nat) => byPlace p.1 p.2)
      (encPair L E) (encOption C) := by
  let req := encPair L E
  exact findWithInput (test := fun (p : Layout × (Nat × Nat)) a => a.2 == p.2)
    (fst L E) (beq (snd req C).snd' (fst req C).snd')

theorem scoreAt_poly :
    ComputableInPolyTime (fun p : (Edges × Layout) × (Nat × Nat) => scoreAt p.1.1 p.1.2 p.2)
      (encPair D E) N := by
  let req := encPair D E
  let ctx := fst D E
  have location := byPlace_poly.comp (ctx.snd'.prod (snd D E))
  have price : ComputableInPolyTime (fun p : ((Edges × Layout) × (Nat × Nat)) × Cell =>
      readWeight p.1.1.1 p.2.1) (encPair req C) N :=
    readWeight_poly.comp ((fst req C).fst'.fst'.prod (snd req C).fst')
  exact optionGetDWithInput (optionMapWithInput (f := fun (p : (Edges × Layout) × (Nat × Nat)) c =>
    readWeight p.1.1 c.1) location price) (const 0)

private def encodedCost (data : Edges × Layout) (position : Nat × Nat) : Nat :=
  Cslib.WordRAM.Signed.encode (-((scoreAt data.1 data.2 position) : Int))

private theorem signed_neg_word (v : Nat) :
    Cslib.WordRAM.Signed.encode (-(v : Int)) = 2*v + (if v = 0 then 0 else 1) := by
  rw [Cslib.WordRAM.Signed.encode,Int.natAbs_neg,Int.natAbs_natCast]
  by_cases h : v = 0
  · simp [h]
  · simp [h]

private theorem encodedCost_poly :
    ComputableInPolyTime (fun p : (Edges × Layout) × (Nat × Nat) => encodedCost p.1 p.2) (encPair D E) N := by
  have doubled := binary_mul' (const 2) scoreAt_poly
  have sign := (beq scoreAt_poly (const 0)).ite (const (encOut := N) 0) (const 1)
  exact (binary_add' doubled sign).of_enc_eq (fun p => by
    simp [encodedCost,signed_neg_word,beq_iff_eq])

private def inputWords (data : Edges × Layout) : List Nat :=
  let n := data.2.length
  n :: (List.range n).flatMap fun i => (List.range n).map fun j => encodedCost data (i,j)

private theorem inputWords_eq (p : Edges × Layout) :
    inputWords p = (assignment p.1 p.2).encode := by
  have order : (List.finRange p.2.length).map Fin.val = List.range p.2.length := by
    apply List.ext_getElem <;> simp
  simp only [inputWords,Cslib.Algorithms.WordRAM.Hungarian.Instance.encode,assignment]
  rw [← order,List.flatMap_map]
  congr 1
  apply List.flatMap_congr
  intro i _
  rw [List.map_map]
  rfl

private theorem inputWords_poly : ComputableInPolyTime inputWords D Ns := by
  let n := (length_list C).comp (snd Es L)
  have rangeTime : ComputableInPolyTime (fun p : Edges × Layout => List.range p.2.length) D Ns :=
    ((map unary_to_binary).comp (unary_range' n)).of_enc_eq (fun _ => by simp)
  let outer := encPair D N
  let ctx := fst outer N
  let price := encodedCost_poly.comp (ctx.fst'.prod (ctx.snd'.prod (snd outer N)))
  have row : ComputableInPolyTime (fun p : (Edges × Layout) × Nat =>
      (List.range p.1.2.length).map (fun j => encodedCost p.1 (p.2,j))) (encPair D N) Ns :=
    mapWithInput (f := fun (p : (Edges × Layout) × Nat) j => encodedCost p.1 (p.2,j))
    (rangeTime.comp (fst D N)) price
  have cells := flatMapWithInput (f := fun (p : Edges × Layout) i =>
    (List.range p.2.length).map (fun j => encodedCost p (i,j)))
    rangeTime row
  exact cons' (unary_to_binary.comp n) cells

private def envelope (p : Edges × Layout) : Nat :=
  let n := p.2.length
  2*n*n + 8*n + 4*(n+1)*total p.1 p.2 + 4

private theorem envelope_poly : ComputableInPolyTime envelope D N := by
  let n := unary_to_binary.comp ((length_list C).comp (snd Es L))
  have square := binary_mul' (binary_mul' (const 2) n) n
  have linear := binary_mul' (const 8) n
  have groups := binary_mul' (const 4) (binary_add' n (const 1))
  have prices := binary_mul' groups total_poly
  exact binary_add' (binary_add' (binary_add' square linear) prices) (const 4)

private def width (p : Edges × Layout) : Nat := (envelope p).size

private theorem width_poly : ComputableInPolyTime width D encUnary :=
  binary_size.comp envelope_poly

private theorem sum_bound {n : Nat} {values : List Nat} (member : n ∈ values) : n ≤ values.sum := by
  induction values with
  | nil => contradiction
  | cons a rest ih =>
    rcases List.mem_cons.mp member with rfl | old
    · simp
    · exact (ih old).trans (Nat.le_add_left _ _)

private theorem score_le_total_any (weights : Edges) (cs : Layout) (p : Nat × Nat) :
    scoreAt weights cs p ≤ total weights cs := by
  unfold scoreAt
  cases found : byPlace cs p with
  | none => simp
  | some a =>
    have used : a.1 ∈ labels cs := List.mem_map_of_mem (List.mem_of_find?_eq_some found)
    have member : readWeight weights a.1 ∈ (labels cs).map (readWeight weights) :=
      List.mem_map_of_mem used
    change readWeight weights a.1 ≤ ((labels cs).map (readWeight weights)).sum
    exact sum_bound member

private theorem unrestrictedWordBound (p : Edges × Layout) :
    Cslib.WordRAM.Fits (width p) (assignment p.1 p.2).wordBound := by
  have maxima : (assignment p.1 p.2).maxMag ≤ total p.1 p.2 := by
    apply Finset.sup_le
    intro e _
    change (-((scoreAt p.1 p.2 (pointKeys e)) : Int)).natAbs ≤ total p.1 p.2
    simpa only [Int.natAbs_neg,Int.natAbs_natCast] using score_le_total_any p.1 p.2 (pointKeys e)
  have envelopeBound : (assignment p.1 p.2).wordBound ≤ envelope p := by
    unfold Cslib.Algorithms.WordRAM.Hungarian.Instance.wordBound envelope
    exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ maxima) _) _
  exact envelopeBound.trans_lt (Nat.lt_size_self (envelope p))

theorem optimum_poly : ComputableInPolyTime (fun p : Edges × Layout => optimum p.1 p.2) D N := by
  let n (p : Edges × Layout) := p.2.length
  have count : PolyBounded (fun p => (D p).length) n := ((length_list C).comp (snd Es L)).polyBounded
  have when : PolyBounded (fun p => (D p).length)
      (fun p => Cslib.Algorithms.WordRAM.Hungarian.hungarianTime (n p)) := by
    unfold Cslib.Algorithms.WordRAM.Hungarian.hungarianTime
    have cubic := (PolyBounded.const 99).mul ((count.mul count).mul count)
    have square := (PolyBounded.const 91).mul (count.mul count)
    have linear := (PolyBounded.const 58).mul count
    simpa only [pow_two,pow_succ,pow_zero,one_mul] using ((cubic.add square).add linear).add (.const 52)
  have words : ComputableInPolyTime (fun p : Edges × Layout => (assignment p.1 p.2).encode) D Ns :=
    inputWords_poly.of_enc_eq (fun p => congrArg Ns (inputWords_eq p).symm)
  have machine : Cslib.Algorithms.WordRAM.Hungarian.minCostProgram.ComputesInTime
      (fun _ (p : Edges × Layout) => (assignment p.1 p.2).encode)
      (fun p _ => Cslib.Algorithms.WordRAM.Hungarian.hungarianTime p.2.length)
      (fun p w => Cslib.WordRAM.Fits w (assignment p.1 p.2).wordBound)
      (fun p => (assignment p.1 p.2).encodedMinCost) :=
    fun p w h fit => Cslib.Algorithms.WordRAM.Hungarian.computesInTime_minCost (assignment p.1 p.2) w h fit
  have raw := machine.turingComputableInPolyTime_of_width Cslib.WordRAM.checkedOp_polyTime width_poly
    unrestrictedWordBound (fun p => (assignment p.1 p.2).inputFits_encode (unrestrictedWordBound p)) words when
  exact binary_div' raw (const 2)

theorem decideDense_poly :
    ComputableInPolyTime (fun p : WeightedQuery × Layout => decideDense p.1 p.2)
      (encPair W L) (encOption B) := by
  let q := fst W L
  let cs := snd W L
  have recognized := check_poly.comp (q.fst'.fst'.prod cs)
  let weighted := q.fst'.snd'.prod cs
  have cap := binary_add' (optimum_poly.comp weighted) q.snd'
  have result := binary_le' (total_poly.comp weighted) cap
  exact recognized.ite ((optionSome B).comp result) (const none)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.RookLayout
