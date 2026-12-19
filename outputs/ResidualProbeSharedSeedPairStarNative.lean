import ResidualProbeSharedSeedPairStar

/-! Charge recognition, both shared-center branches, and the grouped entry in bit time. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Star

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Grouped (Groups)
open Pivot (drop neighbors)

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev Ns := Grouped.encNames
private abbrev G := Grouped.encGroups
private abbrev Q := encPair G Ns
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev D := encPair Es N
private abbrev R := encPair Es Ns
private abbrev O := encOption U

set_option maxHeartbeats 1600000

private theorem dropped_center_poly : ComputableInPolyTime (fun p : Edges × Nat => drop p.1 [p.2]) D Es :=
  Components.drop_poly.comp ((fst Es N).prod (cons' (snd Es N) (const ([] : List Nat))))

theorem choice_poly : ComputableInPolyTime choice Es (encOption N) :=
  findWithInput (test := fun (es : Edges) u => test (drop es [u])) vertices_poly
    (test_poly.comp dropped_center_poly)

theorem force_cost_poly : ComputableInPolyTime (fun p : Edges × List Nat => forceCost p.1 p.2) R O := by
  have len := (length_list N).comp (fst R U).snd'
  exact optionMapWithInput (f := fun (p : Edges × List Nat) k => p.2.length + k)
    (Edge.minimum_poly.comp Components.drop_poly) (unary_add' len (snd R U))

theorem at_star_poly : ComputableInPolyTime (fun p : Edges × Nat => atStar p.1 p.2) D O := by
  let graph := fst Es N
  let center := snd Es N
  let take := force_cost_poly.comp (graph.prod (cons' center (const ([] : List Nat))))
  let omitCenter := force_cost_poly.comp (graph.prod Components.neighbors_poly)
  let T := encPair D U
  let picked := snd D U
  let input := fst D U
  have loop := contains (Components.neighbors_poly.comp input) input.snd'
  have choose := optionMapWithInput (f := fun (p : (Edges × Nat) × Nat) d => min p.2 d)
    (omitCenter.comp input) (unary_min' (fst T U).snd' (snd T U))
  have output := loop.ite ((optionSome U).comp picked) choose
  have result := optionElimWithInput (body := fun (p : Edges × Nat) taken =>
    if (neighbors p.1 p.2).contains p.2 then some taken
      else (forceCost p.1 (neighbors p.1 p.2)).map (min taken))
    take (const none) output
  exact result.of_enc_eq (fun p => by cases h : forceCost p.1 [p.2] <;> simp [atStar,h])

theorem local_minimum_poly : ComputableInPolyTime localMinimum Es O := by
  have other := optionElimWithInput (body := atStar) choice_poly (const none) at_star_poly
  have run := optionElimWithInput (body := fun (_ : Edges) n => some n)
    Edge.local_minimum_poly other ((optionSome U).comp (snd Es U))
  exact run.of_enc_eq (fun es => by
    cases h : Edge.localMinimum es <;> cases k : choice es <;> simp [localMinimum,h,k])

theorem minimum_poly : ComputableInPolyTime minimum Es O :=
  Components.sum_costs_poly.comp ((map local_minimum_poly).comp Components.split_poly)

theorem within_poly : ComputableInPolyTime within (encPair Q N) (encOption B) := by
  let Z := encPair Q N
  let rows := normalized_poly.comp (fst Q N)
  let forced := singles_poly.comp rows
  let live := residual_poly.comp (rows.prod forced)
  have empty : ComputableInPolyTime (fun gs : Groups => gs.any List.isEmpty) G B :=
    anyWithInput (test := fun (_ : Groups) g => g.isEmpty) id' ((listIsEmpty' N).comp (snd G Ns))
  let cost := minimum_poly.comp (edges_poly.comp live)
  let used := (length_list N).comp (forced.comp (fst Z U))
  let combined := unary_add' used (snd Z U)
  have compare := binary_le' (unary_to_binary.comp combined) (fst Z U).snd'
  have result := optionMapWithInput (f := fun (q : Input × Nat) d => decide
    ((singles (normalized q.1)).length + d ≤ q.2)) cost compare
  exact (empty.comp rows).ite Edge.within_poly ((pair_only_poly.comp live).ite result (const none))

theorem attempt_poly : ComputableInPolyTime attempt (encPair encInstance Q) (encOption B) := by
  let source := fst encInstance Q
  let info := snd encInstance Q
  let budget := source.snd'.snd'
  have formula := grouped_poly.comp (info.fst'.prod (info.snd'.prod budget))
  exact (beq source formula).ite (within_poly.comp (info.prod budget)) (const none)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Star
