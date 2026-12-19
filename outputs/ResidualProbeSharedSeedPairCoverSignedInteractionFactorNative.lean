import ResidualProbeSharedSeedPairCoverSignedInteractionFactor
import ResidualProbeSharedSeedPairCoverSignedInteractionPinsCover
import ResidualProbeSharedSeedPairComponentsNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction

open FactoredRewrite.Partial.Closure
open Turing.MultiTapeTM ComputableInPolyTime
open TwoPortPrices (Prices)

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev P := encPair N (encPair N (encPair N N))
private abbrev T := encPair E P
private abbrev Ts := encRows
private abbrev Q := encQuery
private abbrev On := encOption N
private abbrev PlanCode := encPair Ns Ns

set_option maxHeartbeats 1250000

private theorem binary_min_poly : ComputableInPolyTime (fun p : Nat × Nat => min p.1 p.2) E N := by
  let a := fst N N
  let b := snd N N
  exact ((binary_le' a b).ite a b).of_enc_eq (fun p => by
    by_cases h : p.1 ≤ p.2
    · simp [h]
    · simp [h,Nat.min_eq_right (Nat.le_of_not_ge h)])

theorem cut_offset_poly : ComputableInPolyTime cutOffset Ts N :=
  (threshold_poly.comp ((id' (encIn := Ts)).prod (const 0))).of_enc_eq (fun r => by simp [threshold])

theorem prepared_price_poly : ComputableInPolyTime preparedPrice Ts N :=
  binary_div' (binary_sub' minimum_cut_cost_poly cut_offset_poly) (const 2)

theorem least_price_poly : ComputableInPolyTime leastPrice Ns N := by
  exact foldl_of_bounded_growth (id' (encIn := Ns)) binary_sum binary_min_poly (growth := 0)
    (fun before next => by simpa only [Nat.add_zero] using length_encNat_mono (min_le_left before next))

namespace Pins

private abbrev Test := encPair Ts Ns

attribute [local irreducible] preparedPrice pinned conditioned locate leastPrice

theorem mask_prices_poly (cap : Nat) :
    ComputableInPolyTime (fun p : List Term × List Nat => maskPrices cap p.1 p.2) Test Ns := by
  have cost : ComputableInPolyTime
      (fun p : (List Term × List Nat) × List Nat => preparedPrice (p.1.1.map (pinned p.1.2 p.2)))
      (encPair Test Ns) N := prepared_price_poly.comp pinned_rows_poly
  exact mapWithInput (f := fun (p : List Term × List Nat) on => preparedPrice (p.1.map (pinned p.2 on)))
    ((Pendant.alternatives_poly cap).comp (snd Ts Ns)) cost

attribute [local irreducible] maskPrices

theorem local_price_poly (cap : Nat) : ComputableInPolyTime (localPrice cap) Ts On := by
  let rows := fst Ts PlanCode
  let plan := snd Ts PlanCode
  let changed := conditioned_rows_poly.comp (rows.prod plan.snd')
  have cost : ComputableInPolyTime (fun p : List Term × Plan =>
      leastPrice (maskPrices cap (p.1.map (conditioned p.2.2.contains)) p.2.1))
      (encPair Ts PlanCode) N :=
    (least_price_poly.comp ((mask_prices_poly cap).comp (changed.prod plan.fst'))).of_enc_eq (fun _ => rfl)
  exact optionMapWithInput (f := fun (rows : List Term) (p : Plan) =>
    leastPrice (maskPrices cap (rows.map (conditioned p.2.contains)) p.1)) (locate_poly cap) cost

end Pins

namespace Factor

private abbrev Blocks := encList Ts
private abbrev Pr := encPair Ts On
private abbrev Prs := encList Pr
private abbrev OQ := encOption Q
private abbrev OB := encOption B

private theorem split_term_poly : ComputableInPolyTime splitTerm T Ts := by
  let row := id' (encIn := T)
  let u := row.fst'.fst'
  let v := row.fst'.snd'
  let t := row.snd'
  let a := t.fst'
  let b := t.snd'.fst'
  let c := t.snd'.snd'.fst'
  let d := t.snd'.snd'.snd'
  let base := binary_min_poly.comp (a.prod c)
  let zero := const (encIn := T) (encOut := N) 0
  let lhs := (u.prod u).prod (base.prod (zero.prod (zero.prod (binary_min_poly.comp (b.prod d)))))
  let rhs := (v.prod v).prod ((binary_sub' a base).prod (zero.prod (zero.prod (binary_sub' c base))))
  let stop := const (encIn := T) (encOut := Ts) []
  let neutral := bool_and' (bool_not.comp (beq u v)) (beq (binary_add' a d) (binary_add' b c))
  exact (neutral.ite (cons' lhs (cons' rhs stop)) (cons' row stop)).of_enc_eq
    (fun r => by
      by_cases same : r.1.1 = r.1.2 <;> by_cases cancel : r.2.1 + r.2.2.2.2 = r.2.2.1 + r.2.2.2.1 <;>
        simp [splitTerm,leftUnary,rightUnary,diagonal,offDiagonal,Prices.empty,Prices.left,
          Prices.right,Prices.both,same,cancel])

theorem split_neutral_poly : ComputableInPolyTime splitNeutral Ts Ts :=
  flatMapWithInput (f := fun (_ : List Term) r => splitTerm r) (id' (encIn := Ts))
    (split_term_poly.comp (snd Ts T))

theorem rows_in_poly : ComputableInPolyTime (fun p : List Term × Edges => rowsIn p.1 p.2) (encPair Ts Es) Ts := by
  let context := fst (encPair Ts Es) T
  let row := snd (encPair Ts Es) T
  exact filterWithInput (test := fun (q : List Term × Edges) r => q.2.contains r.1) (fst Ts Es)
    (contains context.snd' row.fst')

attribute [local irreducible] splitNeutral rowsIn merge Components.split Pins.localPrice

theorem split_rows_poly : ComputableInPolyTime splitRows Ts Blocks := by
  let parts := Components.split_poly.comp (map (fst E P))
  exact mapWithInput (f := fun (rows : List Term) es => rowsIn rows es) parts rows_in_poly

theorem prepared_blocks_poly : ComputableInPolyTime preparedBlocks Ts Blocks :=
  split_rows_poly.comp (split_neutral_poly.comp merge_poly)

theorem priced_poly (cap : Nat) : ComputableInPolyTime (priced cap) Blocks Prs :=
  map ((id' (encIn := Ts)).prod (Pins.local_price_poly cap))

theorem spent_poly : ComputableInPolyTime spent Prs N :=
  binary_sum.comp (map (optionGetDWithInput (snd Ts On) (const 0)))

theorem residue_poly : ComputableInPolyTime residue Prs Ts := by
  let keep := bool_not.comp ((snd Ts On).optionIsSome)
  have filtered : ComputableInPolyTime (fun ps : List PricedBlock => ps.filter fun p => p.2.isNone) Prs Prs :=
    filterWithInput (test := fun (_ : List PricedBlock) p => p.2.isNone) (id' (encIn := Prs))
      ((keep.comp (snd Prs Pr)).of_enc_eq (by rintro ⟨_,_,o⟩; cases o <;> rfl))
  have flatten : ComputableInPolyTime (List.flatten (α := Term)) Blocks Ts := by
    simpa only [List.flatMap_id'] using
      (flatMapWithInput (f := fun (_ : List (List Term)) r => r)
        (id' (encIn := Blocks)) (snd Blocks Ts))
  exact (flatten.comp (map (fst Ts On))).comp filtered

attribute [local irreducible] preparedBlocks priced spent residue

theorem reduce_priced_poly :
    ComputableInPolyTime (fun p : List PricedBlock × Nat => reducePriced p.1 p.2) (encPair Prs N) OQ := by
  let cache := fst Prs N
  let budget := snd Prs N
  let bill := spent_poly.comp cache
  let remainder := (residue_poly.comp cache).prod (binary_sub' budget bill)
  exact ((binary_le' bill budget).ite ((optionSome Q).comp remainder) (const none)).of_enc_eq
    (fun p => by simp [reducePriced])

theorem reduce_poly (cap : Nat) : ComputableInPolyTime (reduce cap) Q OQ :=
  reduce_priced_poly.comp (((priced_poly cap).comp (prepared_blocks_poly.comp (fst Ts N))).prod (snd Ts N))

theorem conclude_poly : ComputableInPolyTime conclude OQ OB := by
  let q := snd OQ Q
  let empty := beq q.fst' (const [])
  have done : ComputableInPolyTime (fun p : Option Query × Query => if p.2.1.isEmpty then some true else none)
      (encPair OQ Q) OB := (empty.ite (const (some true)) (const none)).of_enc_eq
        (fun p => by cases p.2.1 <;> rfl)
  exact (optionElimWithInput (body := fun (_ : Option Query) q => if q.1.isEmpty then some true else none)
    (id' (encIn := OQ)) (const (some false)) done).of_enc_eq (fun p => by cases p <;> rfl)

theorem solve_poly (cap : Nat) : ComputableInPolyTime (solve cap) Q OB :=
  conclude_poly.comp (reduce_poly cap)

open Cslib.Logic.PL Cslib.Complexity

def solveCover (cap : Nat) (q : DoubleCover.Tie.FixedPoint.Query) : Option Bool :=
  (solve cap (Pins.coverRows q.1,q.2)).orElse fun _ => Pins.solveCover cap q

theorem solve_cover_exact {cap : Nat} {q : DoubleCover.Tie.FixedPoint.Query} {b : Bool}
    (found : solveCover cap q = some b) : b = true ↔ DoubleCover.Tie.FixedPoint.within q := by
  cases h : solve cap (Pins.coverRows q.1,q.2) with
  | none => exact Pins.solve_cover_exact (by simpa [solveCover,h] using found)
  | some first =>
    have answer : solve cap (Pins.coverRows q.1,q.2) = some b := by
      have same : first = b := by simpa [solveCover,h] using found
      simpa [same] using h
    simpa only [Pins.cover_rows_exact] using solve_exact answer

theorem solve_cover_preserves {cap : Nat} {q : DoubleCover.Tie.FixedPoint.Query} {b : Bool}
    (old : Pins.solveCover cap q = some b) : solveCover cap q = some b := by
  cases h : solve cap (Pins.coverRows q.1,q.2) with
  | none => simp [solveCover,h,old]
  | some first =>
    have firstExact := (solve_exact h).trans (Pins.cover_rows_exact q.1 q.2)
    have same : first = b := Bool.eq_iff_iff.mpr (firstExact.trans (Pins.solve_cover_exact old).symm)
    simp [solveCover,h,same]

private abbrev CoverCode := encPair Es N

theorem solve_cover_poly (cap : Nat) : ComputableInPolyTime (solveCover cap) CoverCode OB := by
  have first := (solve_poly cap).comp ((Pins.cover_rows_poly.comp (fst Es N)).prod (snd Es N))
  exact (optionElimWithInput (body := fun (_ : DoubleCover.Tie.FixedPoint.Query) (b : Bool) => some b)
    first (Pins.solve_cover_poly cap) ((optionSome B).comp (snd CoverCode B))).of_enc_eq
    (fun q => by
      change _ = OB ((solve cap (Pins.coverRows q.1,q.2)).elim (Pins.solveCover cap q) some)
      cases h : solve cap (Pins.coverRows q.1,q.2) <;> simp [solveCover,h])

def atSource (cap : Nat) (v : VertexCoverInstance) : Option Bool :=
  if v.k ≤ v.graph.vertices.toFinset.card then
    solveCover cap (DoubleCover.Tie.FixedPoint.clean v.graph,v.k)
  else some false

theorem at_source_exact {cap : Nat} {v : VertexCoverInstance} {b : Bool}
    (answer : atSource cap v = some b) : b = true ↔ v ∈ VertexCover := by
  rw [DoubleCover.Tie.FixedPoint.source_exact]
  by_cases fit : v.k ≤ v.graph.vertices.toFinset.card
  · have yes : solveCover cap (DoubleCover.Tie.FixedPoint.clean v.graph,v.k) = some b := by
      simpa only [atSource,ite_eq_left fit] using answer
    exact (solve_cover_exact yes).trans (and_iff_right fit).symm
  · have no : false = b := by
      simpa only [atSource,ite_eq_right fit,Option.some.injEq] using answer
    subst b
    exact iff_of_false (by decide) (fun yes => fit yes.1)

theorem at_source_poly (cap : Nat) :
    ComputableInPolyTime (atSource cap) encVertexCoverInstance OB := by
  have graph : ComputableInPolyTime VertexCoverInstance.graph encVertexCoverInstance encGraph := by fun_prop
  have budget : ComputableInPolyTime VertexCoverInstance.k encVertexCoverInstance N := by fun_prop
  have label : ComputableInPolyTime Graph.vertices encGraph Ns := by fun_prop
  let count := unary_to_binary.comp ((length_list N).comp ((AutarkyProfile.dedup_poly N).comp (label.comp graph)))
  let request := (DoubleCover.Tie.FixedPoint.clean_poly.comp graph).prod budget
  let run := (binary_le' budget count).ite ((solve_cover_poly cap).comp request) (const (some false))
  apply run.of_enc_eq
  intro q
  have same : q.graph.vertices.dedup.length = q.graph.vertices.toFinset.card := by
    rw [← List.toFinset_dedup,List.toFinset_card_of_nodup (List.nodup_dedup _)]
  simp only [atSource,Function.comp_apply,same,decide_eq_true_eq]

def fromSAT (cap : Nat) (f : CNF Nat) : Option Bool :=
  atSource cap (IndependentSet.toVertexCover (SAT.toIndependentSet f))

theorem from_sat_exact {cap : Nat} {f : CNF Nat} {b : Bool} (answer : fromSAT cap f = some b) :
    b = true ↔ f.Satisfiable :=
  (at_source_exact answer).trans ((IndependentSet.toVertexCover_mem_iff _).trans (SAT.toIndependentSet_mem_iff _))

theorem from_sat_poly (cap : Nat) : ComputableInPolyTime (fromSAT cap) encCNF OB :=
  (at_source_poly cap).comp (IndependentSet.computableInPolyTime_toVertexCover.comp SAT.computableInPolyTime_toIndependentSet)

theorem from_sat_preserves {cap : Nat} {f : CNF Nat} {b : Bool}
    (old : Pins.fromSAT cap f = some b) : fromSAT cap f = some b := by
  unfold Pins.fromSAT fromSAT at *
  let v := IndependentSet.toVertexCover (SAT.toIndependentSet f)
  change Pins.atSource cap v = some b at old
  change atSource cap v = some b
  by_cases fit : v.k ≤ v.graph.vertices.toFinset.card
  · simp only [atSource,ite_eq_left fit]
    exact solve_cover_preserves (by simpa only [Pins.atSource,ite_eq_left fit] using old)
  · simpa only [Pins.atSource,atSource,ite_eq_right fit] using old

end Factor
end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction
