import ResidualHornPairAdjacency
import ResidualUniqueAutarky

namespace CanonicalResidual.HornPair

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ParityReach (encMark encMarks encEdges)

private abbrev encNames := encList encNat
private abbrev encArc := encPair encNat encNat
private abbrev encArcs := encList encArc
private abbrev encLookup := encPair encArcs encNat
private abbrev encGraph := encPair encArcs encNames

private theorem rowArcs_poly : ComputableInPolyTime rowArcs encNames encArcs := by
  let input := encPair encNames encNat
  have row : ComputableInPolyTime (fun p : List Nat × Nat => p.1.map fun v => (p.2,v)) input encArcs :=
    mapWithInput (f := fun p v => (p.2,v)) (fst encNames encNat)
      ((fst input encNat).snd'.prod (snd input encNat))
  exact flatMapWithInput (f := fun names u => names.map fun v => (u,v)) id' row

theorem adjacency_poly : ComputableInPolyTime adjacency encCNF encArcs := by
  have names : ComputableInPolyTime (List.map Prod.fst : Clause Nat → List Nat) encMarks encNames :=
    map (fst encNat encBool)
  have rows : ComputableInPolyTime id encCNF (encList encMarks) := id'
  have emit : ComputableInPolyTime (fun p : CNF Nat × Clause Nat => rowArcs (p.2.map Prod.fst))
      (encPair encCNF encMarks) encArcs :=
    (rowArcs_poly.comp names).comp (snd encCNF encMarks)
  exact flatMapWithInput (f := fun (_ : CNF Nat) (r : Clause Nat) => rowArcs (r.map Prod.fst)) rows emit

private theorem neighbors_poly :
    ComputableInPolyTime (fun p : List Arc × Nat => neighbors p.1 p.2) encLookup encNames := by
  let ctx := fst encLookup encArc
  let arc := snd encLookup encArc
  have select : ComputableInPolyTime (fun p : (List Arc × Nat) × Arc => p.2.1 == p.1.2)
      (encPair encLookup encArc) encBool :=
    (decide_eq' arc.fst' ctx.snd').of_enc_eq (fun p => by
      apply congrArg encBool
      rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq])
  have retained := filterWithInput (test := fun p e => e.1 == p.2) (fst encArcs encNat) select
  exact (AutarkyProfile.dedup_poly encNat).comp ((map (snd encNat encNat)).comp retained)

private theorem radiusTwo_poly :
    ComputableInPolyTime (fun p : List Arc × Nat => radiusTwo p.1 p.2) encLookup encNames := by
  have step : ComputableInPolyTime (fun p : (List Arc × Nat) × Nat => neighbors p.1.1 p.2)
      (encPair encLookup encNat) encNames :=
    neighbors_poly.comp ((fst encLookup encNat).fst'.prod (snd encLookup encNat))
  have two := flatMapWithInput (f := fun (p : List Arc × Nat) v => neighbors p.1 v)
    neighbors_poly step
  have join : ComputableInPolyTime (fun p : List Nat × List Nat => p.1 ++ p.2)
      (encPair encNames encNames) encNames := by fun_prop
  exact (AutarkyProfile.dedup_poly encNat).comp (join.comp (neighbors_poly.prod two))

set_option maxHeartbeats 700000 in
private theorem offeredAt_poly : ComputableInPolyTime
    (fun p : List Arc × Nat => (radiusTwo p.1 p.2).flatMap (directedPair p.2)) encLookup encEdges := by
  have emit : ComputableInPolyTime (fun p : (List Arc × Nat) × Nat => directedPair p.1.2 p.2)
      (encPair encLookup encNat) encEdges :=
    directedPair_poly.comp ((fst encLookup encNat).snd'.prod (snd encLookup encNat))
  exact flatMapWithInput (f := fun (p : List Arc × Nat) v => directedPair p.2 v) radiusTwo_poly emit

set_option maxHeartbeats 750000 in
private theorem emittedFrom_poly : ComputableInPolyTime
    (fun p : List Arc × List Nat => p.2.flatMap fun u => (radiusTwo p.1 u).flatMap (directedPair u))
    encGraph encEdges := by
  have emit : ComputableInPolyTime
      (fun p : (List Arc × List Nat) × Nat => (radiusTwo p.1.1 p.2).flatMap (directedPair p.2))
      (encPair encGraph encNat) encEdges :=
    offeredAt_poly.comp ((fst encGraph encNat).fst'.prod (snd encGraph encNat))
  exact flatMapWithInput (f := fun (p : List Arc × List Nat) u => (radiusTwo p.1 u).flatMap (directedPair u))
    (snd encArcs encNames) emit

set_option maxHeartbeats 700000 in
theorem nearbyPairs_poly : ComputableInPolyTime nearbyPairs encCNF encEdges := by
  have build : ComputableInPolyTime (fun f : CNF Nat => (adjacency f,f.distinctVars)) encCNF encGraph :=
    adjacency_poly.prod (CNF.computableInPolyTime_distinctVars encNat)
  exact (emittedFrom_poly.comp build).of_enc_eq (fun _ => rfl)

theorem nearbyEvidence_poly : ComputableInPolyTime nearbyEvidence encCNF encEdges :=
  filterWithInput nearbyPairs_poly detectsOne_poly

end CanonicalResidual.HornPair

#print axioms CanonicalResidual.HornPair.adjacency_poly
#print axioms CanonicalResidual.HornPair.nearbyPairs_poly
#print axioms CanonicalResidual.HornPair.nearbyEvidence_poly
