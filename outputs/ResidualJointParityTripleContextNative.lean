import ResidualJointParityTripleContext

namespace CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents.TripleContext

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineAbsorption (State)
open TripleProfile (Ports Reports pinned)
open TriplePeel (Packet)
open TernaryMixedRelation (Point Table encPoint encTable points)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

private abbrev C := encCNF
private abbrev G := XORSAT.encoding
private abbrev M := encPair G C
private abbrev N := encNat
private abbrev V := encList N
private abbrev Vs := encList V
private abbrev B := encBool
private abbrev O := encOption B
private abbrev S := encPair N (encPair N N)
private abbrev X := encPair M S
private abbrev Q := encPair X V
private abbrev Y := encPair M X
private abbrev P := encPair V M
private abbrev J := encOption P
private abbrev Z := encPair encPoint O
private abbrev Zs := encList Z

set_option maxHeartbeats 1800000

theorem live_poly : ComputableInPolyTime (fun q : State × Ports => live q.1 q.2) X encTable := by
  have test := bool_not.comp (Refutation.refutes_poly.comp TripleProfile.pinned_poly)
  exact filterWithInput (test := fun (q : State × Ports) b => !(Refutation.refutes (pinned q.1 q.2 b)))
    (const (encOut := encTable) points) test

theorem read_poly (k : Nat) : ComputableInPolyTime (fun q : State × State × Ports => read k q.1 q.2.1 q.2.2) Y Zs := by
  let query := fst Y encPoint
  let b := snd Y encPoint
  let grounded := TripleProfile.pinned_poly.comp ((query.fst'.prod query.snd'.snd').prod b)
  let eligible := live_poly.comp (snd M X)
  exact mapWithInput (f := fun (q : State × State × Ports) b => (b,solveBlock k (pinned q.1 q.2.2 b)))
    eligible (b.prod ((TripleProfile.solve_block_poly k).comp grounded))

private theorem cells_poly (answer : Bool) :
    ComputableInPolyTime (fun q : Reports => cells q answer) Zs encTable := by
  let bit := (snd Zs Z).snd'
  let chosen := filterWithInput (test := fun (_ : Reports) row => row.2 == some answer) id'
    (beq bit (const (encOut := O) (some answer)))
  exact (map (fst encPoint O)).comp chosen

attribute [local irreducible] cells read TripleRelative.build in
theorem summarize_poly (k : Nat) :
    ComputableInPolyTime (fun q : State × State × Ports => summarize k q.1 q.2.1 q.2.2) Y (encOption M) := by
  let mid := (snd M X).snd'.prod (read_poly k)
  let r := snd S Zs
  let view := (fst S Zs).prod (((cells_poly true).comp r).prod ((cells_poly false).comp r))
  let answer := TripleRelative.build_poly.comp view
  exact (((TripleProfile.complete_poly.comp r).ite answer (const (encOut := encOption M) none)).comp mid).of_enc_eq
    (fun _ => rfl)

private theorem offer_poly (k : Nat) :
    ComputableInPolyTime (fun q : (State × Ports) × Scope => offer k q.1.1 q.1.2 q.2) Q J := by
  let old := fst X V
  let ns := snd X V
  let locate := old.fst'.prod ns
  let inside := local_state_poly.comp locate
  let outside := TriplePeel.retire_poly.comp locate
  let summary := (summarize_poly k).comp (inside.prod (outside.prod old.snd'))
  exact optionMapWithInput (f := fun (q : (State × Ports) × Scope) s => (q.2,s))
    summary (((fst Q M).snd').prod (snd Q M))

attribute [local irreducible] offer TriplePeel.sides in
private theorem around_poly (k : Nat) : ComputableInPolyTime (fun q : State × Ports => around k q.1 q.2) X J := by
  let keys := encPair X Vs
  let choices := snd X Vs
  have check : ComputableInPolyTime (fun q : ((State × Ports) × List Scope) × Scope =>
      offer k q.1.1.1 q.1.1.2 q.2) (encPair keys V) J :=
    (offer_poly k).comp ((fst keys V).fst'.prod (snd keys V))
  have scan : ComputableInPolyTime
      (fun q : (State × Ports) × List Scope => q.2.findSome? (offer k q.1.1 q.1.2)) keys J :=
    findSome_poly (offer := fun (q : (State × Ports) × List Scope) ns => offer k q.1.1 q.1.2 ns) choices check
  let enough := unary_le' (const (encOut := encUnary) 2) ((length_list V).comp choices)
  exact ((enough.ite scan (const (encOut := J) none)).comp ((id' (encIn := X)).prod TriplePeel.sides_poly)).of_enc_eq
    (fun q => by by_cases h : 2 ≤ (TriplePeel.sides q.1 q.2).length <;> simp [around,Function.comp_apply,h])

theorem pick_poly (k : Nat) : ComputableInPolyTime (pick k) M J :=
  findSome_poly (offer := around k) (TriplePeel.candidates_poly.comp TriplePeel.names_poly) (around_poly k)

theorem step_poly (k : Nat) : ComputableInPolyTime (step k) M M :=
  optionElimWithInput (body := TriplePeel.replace) (pick_poly k) id' TriplePeel.replace_poly

theorem attempt_poly (k : Nat) : ComputableInPolyTime (attempt k) M O := by
  let decision := (PairPeel.attempt_poly k).comp TriplePeel.replace_poly
  let run := optionElimWithInput (body := fun s p => PairPeel.attempt k (TriplePeel.replace s p))
    (pick_poly k) (const (encOut := O) none) decision
  exact (run.comp BatchRepair.expose_poly).of_enc_eq
    (fun s => by cases found : pick k (BatchRepair.expose s) <;> simp [attempt,Function.comp_apply,found])

end CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents.TripleContext

