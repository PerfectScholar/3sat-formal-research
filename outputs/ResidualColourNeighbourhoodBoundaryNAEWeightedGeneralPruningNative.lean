import ResidualColourNeighbourhoodBoundaryNAEWeightedGeneralPruning

namespace CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.Pruning

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encClause N
private abbrev W := encPair R I
private abbrev Ws := encList W
private abbrev P := encPair I I
private abbrev D := encPair R P
private abbrev Ds := encList D
private abbrev S := encPair L Ds
private abbrev A := encPair L Ws

private theorem literal_flip_poly : ComputableInPolyTime opposite L L :=
  (fst N B).prod (bool_not.comp (snd N B))

private theorem tautology_poly : ComputableInPolyTime tautology R B := by
  let frame := fst R L
  let l := snd R L
  exact anyWithInput (test:=fun (r : Row) l=>r.contains (opposite l)) (id' (encIn:=R))
    (contains frame (literal_flip_poly.comp l))

theorem prune_poly : ComputableInPolyTime (fun p : Lit×List Packet=>prune p.1 p.2) S Ds := by
  let frame := fst S D
  let d := snd S D
  let row := cons' frame.fst' d.fst'
  exact filterWithInput (test:=fun (p : Lit×List Packet) d=>livePacket p.1 d)
    (snd L Ds) (bool_not.comp (tautology_poly.comp row))

theorem pruned_step_poly :
    ComputableInPolyTime (fun p : Lit×WeightedRow×List Packet=>prune p.1 (combine p.2.1 p.2.2))
      (encPair L (encPair W Ds)) Ds :=
  prune_poly.comp ((fst L (encPair W Ds)).prod (combine_poly.comp (snd L (encPair W Ds))))

theorem pruned_within_poly (k : Nat) :
    ComputableInPolyTime (fun p : Lit×WeightedFormula=>packetsPrunedWithin k p.1 p.2) A Ds := by
  induction k with
  | zero => exact const _
  | succ k ih =>
    let anchor := fst L Ws
    let arms := snd L Ws
    let head := (headD (encA:=W) (encL:=Ws) (([],0):WeightedRow)).comp arms
    let rest := (listTail W).comp arms
    let next := ih.comp (anchor.prod rest)
    let result := pruned_step_poly.comp (anchor.prod (head.prod next))
    refine (((listIsEmpty' W).comp arms).ite (const (encOut:=Ds) [([],0,0)]) result).of_enc_eq ?_
    rintro ⟨a,f⟩
    cases f <;> simp [packetsPrunedWithin,Function.comp_apply,List.headD]

def summaryPrunedWithin (k : Nat) (anchor : Lit) (arms : WeightedFormula) : WeightedFormula :=
  (packetsPrunedWithin k anchor arms).map (fun p=>(anchor::p.1,min p.2.1 p.2.2))

theorem pruned_summary_cost (k : Nat) (anchor : Lit) (arms : WeightedFormula) (a : Nat→Bool)
    (fit : arms.length≤k) :
    cost (summaryPrunedWithin k anchor arms) a=cost (summary anchor arms) a := by
  unfold summaryPrunedWithin cost summary
  rw [List.map_map,List.map_map,pruned_within_exact k anchor arms fit]
  exact (pruned_select anchor arms a (fun p=>min p.1 p.2)).trans
    (packets_select anchor arms a (fun p=>min p.1 p.2)).symm

private theorem weight_min_poly : ComputableInPolyTime (fun p : Pay=>min p.1 p.2) P I := by
  let a := fst I I
  let b := snd I I
  refine ((intBin_le' a b).ite a b).of_enc_eq ?_
  intro p
  by_cases h : p.1≤p.2
  · simp [h]
  · simp [h,le_of_not_ge]

theorem pruned_summary_poly (k : Nat) : ComputableInPolyTime
    (fun p : Lit×WeightedFormula=>summaryPrunedWithin k p.1 p.2) A Ws := by
  let ps := pruned_within_poly k
  let frame := fst A D
  let d := snd A D
  let emit := (cons' frame.fst' d.fst').prod (weight_min_poly.comp d.snd')
  exact mapWithInput (f:=fun (p : Lit×WeightedFormula) d=>(p.1::d.1,min d.2.1 d.2.2)) ps emit

#print axioms prune_poly
#print axioms pruned_step_poly
#print axioms pruned_within_poly
#print axioms pruned_summary_cost
#print axioms pruned_summary_poly

end CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.Pruning

