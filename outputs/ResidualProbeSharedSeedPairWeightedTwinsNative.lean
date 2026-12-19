import ResidualProbeSharedSeedPairWeightedTwins

/-! Bit time for discovering a pair and transforming the graph, weights, and budget. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.WeightedTwins

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwinQuotient (WeightedQuery encWeightedQuery readWeight)

private abbrev N := encNat
private abbrev B := encBool
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev Ns := encList N
private abbrev G := encPair Es E
private abbrev W := encWeightedQuery
private abbrev X := encPair W E

set_option maxHeartbeats 1100000

private theorem adjacent_poly :
    ComputableInPolyTime (fun p : Edges × (Nat × Nat) => adjacent p.1 p.2.1 p.2.2) G B := by
  let g := fst Es E
  let e := snd Es E
  exact bool_or' (contains g e) (contains g (e.snd'.prod e.fst'))

theorem test_poly : ComputableInPolyTime (fun p : Edges × (Nat × Nat) => test p.1 p.2.1 p.2.2) G B := by
  let g := fst Es E
  let e := snd Es E
  let a := e.fst'
  let b := e.snd'
  have loopA := adjacent_poly.comp (g.prod (a.prod a))
  have loopB := adjacent_poly.comp (g.prod (b.prod b))
  let q := fst G N
  let z := snd G N
  have az := adjacent_poly.comp (q.fst'.prod (q.snd'.fst'.prod z))
  have bz := adjacent_poly.comp (q.fst'.prod (q.snd'.snd'.prod z))
  have agrees := bool_or' (bool_or' (beq z q.snd'.fst') (beq z q.snd'.snd')) (beq az bz)
  have all := allWithInput
    (test := fun (p : Edges × (Nat × Nat)) z =>
      (z == p.2.1) || (z == p.2.2) || (adjacent p.1 p.2.1 z == adjacent p.1 p.2.2 z))
    (vertices_poly.comp g) agrees
  exact bool_and' (bool_and' (bool_and' (bne a b) (bool_not.comp loopA)) (bool_not.comp loopB)) all

theorem pairs_poly : ComputableInPolyTime pairs Es Es := by
  let ctx := encPair Ns N
  let p := fst ctx N
  have one := mapWithInput (f := fun (q : List Nat × Nat) b => (q.2,b))
    (fst Ns N) (p.snd'.prod (snd ctx N))
  have all := flatMapWithInput (f := fun (vs : List Nat) a => vs.map (a, ·))
    (id' (encIn := Ns)) one
  exact all.comp vertices_poly

theorem pick_poly : ComputableInPolyTime pick Es (encOption E) :=
  findWithInput (test := fun (g : Edges) (p : Nat × Nat) => test g p.1 p.2) pairs_poly test_poly

theorem exterior_poly :
    ComputableInPolyTime (fun p : Edges × Nat => exterior p.1 p.2) (encPair Es N) Es :=
  Components.drop_poly.comp ((fst Es N).prod (cons' (snd Es N) (const [])))

theorem readWeight_poly :
    ComputableInPolyTime (fun p : Edges × Nat => readWeight p.1 p.2) (encPair Es N) N := by
  let ctx := encPair Es N
  let q := fst ctx E
  let e := snd ctx E
  have row := findWithInput (test := fun (p : Edges × Nat) e => e.1 == p.2)
    (fst Es N) (beq e.fst' q.snd')
  have value := optionMapWithInput (f := fun (_ : Edges × Nat) e => e.2)
    row ((snd ctx E).snd')
  exact optionGetDWithInput value (const 0)

attribute [local irreducible] toll bundled readWeight exterior retable

private theorem weight_pair_poly :
    ComputableInPolyTime
      (fun p : WeightedQuery × (Nat × Nat) => (readWeight p.1.1.2 p.2.1,readWeight p.1.1.2 p.2.2))
      X E := by
  let table := (fst W E).fst'.snd'
  let pair := snd W E
  exact (readWeight_poly.comp (table.prod pair.fst')).prod
    (readWeight_poly.comp (table.prod pair.snd'))

theorem toll_poly :
    ComputableInPolyTime
      (fun p : WeightedQuery × (Nat × Nat) => toll p.1.1.1 p.1.1.2 p.2.1 p.2.2) X N := by
  let edge := adjacent_poly.comp (((fst W E).fst'.fst').prod (snd W E))
  let a := weight_pair_poly.fst'
  let b := weight_pair_poly.snd'
  have small := (binary_le' a b).ite a b
  apply (edge.ite small (const 0)).of_enc_eq
  intro p
  dsimp only [Function.comp_apply]
  unfold toll
  by_cases link : adjacent p.1.1.1 p.2.1 p.2.2
  · by_cases order : readWeight p.1.1.2 p.2.1 ≤ readWeight p.1.1.2 p.2.2
    · simp [link,order]
    · simp [link,order,min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge order))]
  · simp [link]

theorem bundled_poly :
    ComputableInPolyTime
      (fun p : WeightedQuery × (Nat × Nat) => bundled p.1.1.1 p.1.1.2 p.2.1 p.2.2) X N := by
  rw [show (fun p : WeightedQuery × (Nat × Nat) => bundled p.1.1.1 p.1.1.2 p.2.1 p.2.2) =
    fun p => readWeight p.1.1.2 p.2.1 + readWeight p.1.1.2 p.2.2 - toll p.1.1.1 p.1.1.2 p.2.1 p.2.2 by
      funext p; unfold bundled; rfl]
  exact binary_sub' (binary_add' weight_pair_poly.fst' weight_pair_poly.snd') toll_poly

theorem retable_poly :
    ComputableInPolyTime
      (fun p : WeightedQuery × (Nat × Nat) => retable p.1.1.1 p.1.1.2 p.2.1 p.2.2) X Es := by
  let table := (fst W E).fst'.snd'
  let pair := snd W E
  let ctx := fst X E
  have keep := bne (snd X E).fst' ctx.snd'.snd'
  have filtered := filterWithInput (test := fun (p : WeightedQuery × (Nat × Nat)) e => e.1 != p.2.2)
    table keep
  exact (cons' (pair.fst'.prod bundled_poly) filtered).of_enc_eq (fun p => by unfold retable; rfl)

theorem reduced_poly : ComputableInPolyTime (fun p : WeightedQuery × (Nat × Nat) =>
    reduced p.1 p.2.1 p.2.2) X W := by
  let graph := (fst W E).fst'.fst'
  let b := (snd W E).snd'
  have rows := exterior_poly.comp (graph.prod b)
  exact (rows.prod retable_poly).prod (binary_sub' (fst W E).snd' toll_poly)

theorem applyPair_poly : ComputableInPolyTime (fun p : WeightedQuery × (Nat × Nat) =>
    applyPair p.1 p.2) X W := by
  let room := binary_le' toll_poly (fst W E).snd'
  apply (room.ite reduced_poly (const rejected)).of_enc_eq
  intro p
  by_cases h : toll p.1.1.1 p.1.1.2 p.2.1 p.2.2 ≤ p.1.2 <;> simp [applyPair,h]

theorem step_poly : ComputableInPolyTime step W (encOption W) :=
  optionMapWithInput (f := applyPair) (pick_poly.comp (fst (encPair Es Es) N).fst') applyPair_poly

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.WeightedTwins
