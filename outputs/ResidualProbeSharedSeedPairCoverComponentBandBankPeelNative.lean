import ResidualProbeSharedSeedPairCoverComponentBandBankPeel
import ResidualProbeSharedSeedPairCoverComponentBandHardNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe.Stall.Hard.BankRecognition

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Leaves.Closure.Joint.Neighborhood

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev Ns := encList N
private abbrev Args := encPair Es E
private abbrev Shared := encPair Args N
private abbrev First := encPair Es N
private abbrev P := encPair Es U
private abbrev O := encOption P
private abbrev Q := encPair Es N

private theorem adjacency_poly : ComputableInPolyTime
    (fun p : Edges × (Nat × Nat) => adjacent p.1 p.2.1 p.2.2) Args B := by
  let g := fst Es E
  let e := snd Es E
  exact bool_or' (contains g e) (contains g (e.snd'.prod e.fst'))

theorem shared_poly : ComputableInPolyTime
    (fun p : (Edges × (Nat × Nat)) × Nat => sharedNeighbors p.1.1 p.1.2.1 p.1.2.2 p.2) Shared Ns := by
  let p := fst Shared N
  let y := snd Shared N
  let g := p.fst'.fst'
  let byA := adjacency_poly.comp (g.prod (p.fst'.snd'.fst'.prod y))
  let byB := adjacency_poly.comp (g.prod (p.fst'.snd'.snd'.prod y))
  let byX := adjacency_poly.comp (g.prod (p.snd'.prod y))
  exact filterWithInput (test := fun (p : (Edges × (Nat × Nat)) × Nat) y =>
    adjacent p.1.1 p.1.2.1 y && adjacent p.1.1 p.1.2.2 y && adjacent p.1.1 p.2 y)
    (vertices_poly.comp (fst Args N).fst') (bool_and' (bool_and' byA byB) byX)

theorem candidate_poly : ComputableInPolyTime
    (fun p : Edges × (Nat × Nat) => candidate p.1 p.2.1 p.2.2) Args Ns := by
  let p := fst Args N
  let x := snd Args N
  let byA := adjacency_poly.comp (p.fst'.prod (p.snd'.fst'.prod x))
  let byB := adjacency_poly.comp (p.fst'.prod (p.snd'.snd'.prod x))
  let difference := bool_not.comp (beq byA byB)
  let sharedCount := (length_list N).comp shared_poly
  let few := unary_le' sharedCount (const 1)
  exact filterWithInput (test := fun (p : Edges × (Nat × Nat)) x =>
    (adjacent p.1 p.2.1 x != adjacent p.1 p.2.2 x) &&
      decide ((sharedNeighbors p.1 p.2.1 p.2.2 x).length ≤ 1))
    (vertices_poly.comp (fst Es E)) (bool_and' difference few)

attribute [local irreducible] candidate

theorem try_pair_poly : ComputableInPolyTime (fun p : Edges × (Nat × Nat) => tryPair p.1 p.2.1 p.2.2) Args O := by
  let offer : Edges × (Nat × Nat) → Edges × List Nat := fun p => (p.1,candidate p.1 p.2.1 p.2.2)
  have inputs : ComputableInPolyTime offer Args (encPair Es Ns) := (fst Es E).prod candidate_poly
  exact (Crown.accept_poly.comp inputs).of_enc_eq (fun _ => rfl)

attribute [local irreducible] tryPair

theorem try_first_poly : ComputableInPolyTime (fun p : Edges × Nat => tryFirst p.1 p.2) First O := by
  let p := fst First N
  let b := snd First N
  have test : ComputableInPolyTime (fun z : (Edges × Nat) × Nat => tryPair z.1.1 z.1.2 z.2)
      (encPair First N) O := try_pair_poly.comp (p.fst'.prod (p.snd'.prod b))
  have names : ComputableInPolyTime (fun z : Edges × Nat => vertices z.1) First Ns :=
    vertices_poly.comp (fst Es N)
  exact (CoverEliminate.Order.Blocks.findSome_poly names test).of_enc_eq (fun _ => rfl)

theorem discover_poly : ComputableInPolyTime discover Es O :=
  CoverEliminate.Order.Blocks.findSome_poly (offer := tryFirst) vertices_poly try_first_poly

def finish (q : FixedPadding.Query) (p : PeelPacket) : Option FixedPadding.Query :=
  if p.2 ≤ q.2 then some (p.1,q.2-p.2) else none

def peel (q : FixedPadding.Query) : Option (Option FixedPadding.Query) :=
  (discover q.1).map (finish q)

theorem peel_exact {q : FixedPadding.Query} {answer : Option FixedPadding.Query}
    (found : peel q = some answer) : DoubleCover.Tie.FixedPoint.within q ↔
      ∃ p, answer = some p ∧ DoubleCover.Tie.FixedPoint.within p := by
  obtain ⟨packet,hit,rfl⟩ := Option.map_eq_some_iff.mp found
  have eq := discovered_exact hit q.2
  change DoubleCover.Tie.FixedPoint.within (q.1,q.2) ↔ _
  rw [eq]
  by_cases enough : packet.2 ≤ q.2 <;> simp [finish,enough]

theorem peel_poly : ComputableInPolyTime peel Q (encOption (encOption Q)) := by
  let q := fst Q P
  let p := snd Q P
  let k := unary_to_binary.comp p.snd'
  let enough := binary_le' k q.snd'
  let remaining := binary_sub' q.snd' k
  have result : ComputableInPolyTime (fun z : FixedPadding.Query × PeelPacket => finish z.1 z.2)
      (encPair Q P) (encOption Q) :=
    (enough.ite ((optionSome Q).comp (p.fst'.prod remaining)) (const none)).of_enc_eq
      (fun z => by by_cases hk : z.2.2 ≤ z.1.2 <;> simp [finish,hk])
  exact optionMapWithInput (f := finish) (discover_poly.comp (fst Es N)) result

theorem peel_hard {cap width : Nat} (q : FixedPadding.Query) :
    ∃ next, peel ((hardQuery cap width q).1.1,(hardQuery cap width q).2) = some next ∧
      (DoubleCover.Tie.FixedPoint.within q ↔ ∃ p, next = some p ∧ DoubleCover.Tie.FixedPoint.within p) := by
  let m := scale cap width
  have pos : 0 < m := by unfold m scale; omega
  obtain ⟨packet,found⟩ := Option.isSome_iff_exists.mp (discovers_hard pos q.1)
  let h : FixedPadding.Query := ((hardQuery cap width q).1.1,(hardQuery cap width q).2)
  have selected : peel h = some (finish h packet) := by
    change (discover (graph m q.1)).map (finish h) = _
    rw [found]
    rfl
  have equivalence : DoubleCover.Tie.FixedPoint.within h ↔ DoubleCover.Tie.FixedPoint.within q :=
    (TriangleFreeHard.unit_exact (graph m q.1,normalized q+bankSize m)).symm.trans (hard_exact cap width q)
  exact ⟨_,selected,equivalence.symm.trans (peel_exact selected)⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe.Stall.Hard.BankRecognition
