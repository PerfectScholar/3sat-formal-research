import ResidualProbeSharedSeedPairEdge

/-! Count recognition of a usable pair deletion and both endpoint branches in bit time. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Edge

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Grouped (Groups)
open Pivot (drop)

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev Ns := Grouped.encNames
private abbrev G := Grouped.encGroups
private abbrev Q := encPair G Ns
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev D := encPair Es E
private abbrev O := encOption U

set_option maxHeartbeats 1600000

theorem check_part_poly : ComputableInPolyTime checkPart Es B :=
  bool_or' (TwoSAT.computableInPolyTime_solve.comp coloring_poly) (optionIsSome Components.pivot_poly)

theorem check_poly : ComputableInPolyTime check Es B :=
  allWithInput (test := fun (_ : Edges) es => checkPart es) Components.split_poly
    (check_part_poly.comp (snd Es Es))

theorem erase_pair_poly : ComputableInPolyTime (fun p : Edges × (Nat × Nat) => erasePair p.1 p.2) D Es := by
  let old := (fst D E).snd'
  let newEdge := snd D E
  have cut := bool_or' (beq newEdge old) (beq newEdge (old.snd'.prod old.fst'))
  have keep := bool_not.comp cut
  exact filterWithInput (test := fun (q : Edges × (Nat × Nat)) e => !(e == q.2 || e == (q.2.2,q.2.1)))
    (fst Es E) (keep.of_enc_eq (fun _ => rfl))

theorem choice_poly : ComputableInPolyTime choice Es (encOption E) :=
  findWithInput (test := fun (es : Edges) e => check (erasePair es e))
    (id' (encIn := Es)) (check_poly.comp erase_pair_poly)

private theorem endpoint_cost_poly : ComputableInPolyTime (fun p : Edges × Nat => endpointCost p.1 p.2)
    (encPair Es N) O := by
  let cut := Components.drop_poly.comp ((fst Es N).prod (cons' (snd Es N) (const ([] : List Nat))))
  have cost := Components.minimum_poly.comp cut
  exact optionMapWithInput (f := fun (_ : Edges × Nat) n => 1+n)
    cost (unary_add' (const 1) (snd (encPair Es N) U))

theorem at_edge_poly : ComputableInPolyTime (fun p : Edges × (Nat × Nat) => atEdge p.1 p.2) D O := by
  let graph := fst Es E
  let pair := snd Es E
  let left := endpoint_cost_poly.comp (graph.prod pair.fst')
  let right := endpoint_cost_poly.comp (graph.prod pair.snd')
  let T := encPair D U
  let least := unary_min' (fst T U).snd' (snd T U)
  have step := optionMapWithInput (f := fun (p : (Edges × (Nat × Nat)) × Nat) r => min p.2 r)
    (right.comp (fst D U)) least
  have result := optionElimWithInput (body := fun (p : Edges × (Nat × Nat)) l =>
    (endpointCost p.1 p.2.2).map (min l)) left (const none) step
  exact result.of_enc_eq (fun p => by cases h : endpointCost p.1 p.2.1 <;> simp [atEdge,h])

theorem local_minimum_poly : ComputableInPolyTime localMinimum Es O := by
  have other := optionElimWithInput (body := atEdge) choice_poly (const none) at_edge_poly
  have run := optionElimWithInput (body := fun (_ : Edges) n => some n)
    Components.local_minimum_poly other ((optionSome U).comp (snd Es U))
  exact run.of_enc_eq (fun es => by
    cases h : Pivot.localMinimum es <;> cases k : choice es <;> simp [localMinimum,h,k])

theorem minimum_poly : ComputableInPolyTime minimum Es O :=
  Components.sum_costs_poly.comp ((map local_minimum_poly).comp Components.split_poly)

theorem cost_poly : ComputableInPolyTime cost Q (encOption O) := by
  have empty : ComputableInPolyTime (fun rows : Groups => rows.any List.isEmpty) G B :=
    anyWithInput (test := fun (_ : Groups) g => g.isEmpty) id' ((listIsEmpty' N).comp (snd G Ns))
  let live := residual_poly.comp (id'.prod singles_poly)
  let solveGraph := (minimum_poly.comp edges_poly).comp live
  let forced := (length_list N).comp (singles_poly.comp (fst G U))
  have answer : ComputableInPolyTime (fun rows : Groups =>
      (minimum (edges (residual rows (singles rows)))).map (fun n => some ((singles rows).length+n))) G (encOption O) :=
    optionMapWithInput (f := fun (rows : Groups) n => some ((singles rows).length+n)) solveGraph
      ((optionSome U).comp (unary_add' forced (snd G U)))
  exact (empty.ite (const (some none)) ((pair_only_poly.comp live).ite answer (const none))).comp normalized_poly

theorem within_poly : ComputableInPolyTime within (encPair Q N) (encOption B) := by
  let Z := encPair Q N
  let outer := encPair Z O
  have compare := binary_le' (unary_to_binary.comp (snd outer U)) (fst outer U).fst'.snd'
  have choose : ComputableInPolyTime (fun p : (Input × Nat) × Option Nat =>
      p.2.elim false (fun k => decide (k ≤ p.1.2))) outer B :=
    optionElimWithInput (body := fun (p : (Input × Nat) × Option Nat) (n : Nat) => decide (n ≤ p.1.2))
      (snd Z O) (const false) compare
  exact optionMapWithInput (f := fun (p : Input × Nat) n => n.elim false (fun k => decide (k ≤ p.2)))
    (cost_poly.comp (fst Q N)) choose

theorem attempt_poly : ComputableInPolyTime attempt (encPair encInstance Q) (encOption B) := by
  let source := fst encInstance Q
  let info := snd encInstance Q
  let budget := source.snd'.snd'
  have formula := grouped_poly.comp (info.fst'.prod (info.snd'.prod budget))
  exact (beq source formula).ite (within_poly.comp (info.prod budget)) (const none)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.Edge
