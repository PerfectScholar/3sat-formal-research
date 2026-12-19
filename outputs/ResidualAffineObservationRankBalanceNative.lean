import ResidualAffineObservationRankBalance
import ResidualAffineObservationConditionedNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (encSystem)
open AffineClauseVolume (Query)
open ClosedComponentSqueeze (assignments_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 1900000
set_option maxRecDepth 12000
attribute [local irreducible] ComputableInPolyTime

private abbrev G := encSystem
private abbrev C := encCNF
private abbrev Q := encPair G C
private abbrev N := encNat
private abbrev K := encList N
private abbrev U := encUnary
private abbrev B := encBool
private abbrev W := encList B
private abbrev Side := encPair Q K
private abbrev Packet := encPair Side W

attribute [local irreducible] cutBasis in
theorem rank_poly : ComputableInPolyTime (fun p : AffineRows.Equations × List Nat => rank p.1 p.2)
    (encPair G K) U :=
  (length_list N).comp cutBasis_poly

attribute [local irreducible] rank in
theorem observationRank_poly : ComputableInPolyTime observationRank Q U :=
  rank_poly.comp ((fst G C).prod ((CNF.computableInPolyTime_distinctVars N).comp (snd G C)))

attribute [local irreducible] cutBasis condition Components.pieces in
theorem phasePackets_poly :
    ComputableInPolyTime (fun p : (Query × List Nat) × List Bool => phasePackets p.1.1 p.1.2 p.2)
      Packet (encList Q) := by
  let arg := fst Side W
  let prepared := (arg.fst'.prod (cutBasis_poly.comp (arg.fst'.fst'.prod arg.snd'))).prod (snd Side W)
  exact Components.pieces_poly.comp (condition_poly.comp prepared)

private theorem rankComparison_poly :
    ComputableInPolyTime (fun p : Nat × Query => decide (2 * observationRank p.2 ≤ p.1)) (encPair U Q) B :=
  unary_le' (unary_mul' (const 2) (observationRank_poly.comp (snd U Q))) (fst U Q)

attribute [local irreducible] observationRank in
private theorem allPackets_poly :
    ComputableInPolyTime (fun p : Nat × List Query => p.2.all fun q => decide (2 * observationRank q ≤ p.1))
      (encPair U (encList Q)) B := by
  let input := encPair U (encList Q)
  have comparison : ComputableInPolyTime
      (fun p : (Nat × List Query) × Query => decide (2 * observationRank p.2 ≤ p.1.1))
        (encPair input Q) B :=
    rankComparison_poly.comp ((fst input Q).fst'.prod (snd input Q))
  exact allWithInput (test := fun (p : Nat × List Query) q => decide (2 * observationRank q ≤ p.1))
    (snd U (encList Q)) comparison

attribute [local irreducible] observationRank phasePackets cutBasis in
theorem halfBalanced_poly (k : Nat) :
    ComputableInPolyTime (fun p : Query × List Nat => halfBalanced k p.1 p.2) Side B := by
  let names := cutBasis_poly.comp ((fst Q K).fst'.prod (snd Q K))
  let words := (assignments_poly k).comp names
  let parent := observationRank_poly.comp (fst Side W).fst'
  exact allWithInput words (allPackets_poly.comp (parent.prod phasePackets_poly))

def offerCut (k : Nat) (q : Query) (cut : List Nat) : Option (List Nat) :=
  if 0 < rank q.1 cut && halfBalanced k q cut then some cut else none

def chooseCut (k : Nat) (q : Query) : Option (List Nat) :=
  (catalogue k q.2.distinctVars).findSome? (offerCut k q)

theorem chooseCut_sound {k : Nat} {q : Query} {cut : List Nat}
    (hit : chooseCut k q = some cut) :
    cut ⊆ q.2.distinctVars ∧ 0 < rank q.1 cut ∧ rank q.1 cut ≤ k ∧ halfBalanced k q cut = true := by
  obtain ⟨proposed,listed,got⟩ := List.exists_of_findSome?_eq_some hit
  have legal := catalogue_exact.mp listed
  unfold offerCut at got
  split at got
  · rename_i found
    have ⟨pos,balanced⟩ : 0 < rank q.1 proposed ∧ halfBalanced k q proposed = true := by
      simpa only [Bool.and_eq_true,decide_eq_true_eq] using found
    obtain rfl := Option.some.inj got
    exact ⟨legal.2.1,pos,(cutBasis_bound q.1 proposed).trans legal.1,balanced⟩
  · contradiction

theorem chooseCut_progress {k : Nat} {q : Query} (live : XORSAT.Satisfiable q.1)
    {cut : List Nat} (hit : chooseCut k q = some cut) :
    phaseMass k q cut < observationRank q ^ (k+1) := by
  obtain ⟨names,positive,fit,balanced⟩ := chooseCut_sound hit
  exact phase_mass_strict k live names positive fit balanced

attribute [local irreducible] halfBalanced rank in
private theorem offerCut_poly (k : Nat) :
    ComputableInPolyTime (fun p : Query × List Nat => offerCut k p.1 p.2) Side (encOption K) := by
  let count := rank_poly.comp ((fst Q K).fst'.prod (snd Q K))
  let pos := unary_lt' (const (encOut := U) 0) count
  let ok := bool_and' pos (halfBalanced_poly k)
  exact (ok.ite ((optionSome K).comp (snd Q K)) (const none)).of_enc_eq (fun _ => by
    simp only [offerCut,Function.comp_apply])

attribute [local irreducible] offerCut in
theorem chooseCut_poly (k : Nat) : ComputableInPolyTime (chooseCut k) Q (encOption K) := by
  let names := (CNF.computableInPolyTime_distinctVars N).comp (snd G C)
  exact findSome_poly (offer := offerCut k) ((catalogue_poly k).comp names) (offerCut_poly k)


def chooseLiveCut (k : Nat) (q : Query) : Option (List Nat) :=
  if XORSAT.solve q.1 then chooseCut k q else none

theorem chooseLiveCut_visits (k fuel : Nat) (q : Query) :
    rankVisits k (chooseLiveCut k) fuel q ≤ observationRank q ^ (k+1) := by
  apply rankVisits_le
  intro p cut hit
  unfold chooseLiveCut at hit
  split at hit
  · rename_i live
    exact ⟨(XORSAT.solve_eq_true_iff p.1).mp live,chooseCut_sound hit⟩
  · contradiction

attribute [local irreducible] chooseCut in
theorem chooseLiveCut_poly (k : Nat) : ComputableInPolyTime (chooseLiveCut k) Q (encOption K) :=
  ((XORSAT.computableInPolyTime_solve.comp (fst G C)).ite (chooseCut_poly k) (const none)).of_enc_eq (fun _ => by
    simp only [chooseLiveCut,Function.comp_apply])
end CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned