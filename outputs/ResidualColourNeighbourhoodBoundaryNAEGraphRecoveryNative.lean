import ResidualColourNeighbourhoodBoundaryNAEGraphPivot
import ResidualColourNeighbourhoodBoundaryNAEGraphNative
import ResidualColourApexFoldNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier.GraphImage.Recovery

open Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Complexity hiding Graph
open CanonicalResidual.PinSummary.ExteriorScope
open ColourApexFold (Graph Edge adjacent sameMembers)

set_option maxRecDepth 18000
set_option maxHeartbeats 1500000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev V := encList N
private abbrev E := encPair N N
private abbrev H := encPair V (encList E)
private abbrev G := encPair H H
private abbrev Q := encPair H N
private abbrev L := encPair N B
private abbrev R := encClause N
private abbrev C := encCNF
private abbrev O := encOption B
private abbrev ReadInput := encPair H C

private theorem adjacency_coverage_poly :
    ComputableInPolyTime (fun p : Graph × Graph => edgesCovered p.1 p.2) G B := by
  let p := fst G E
  let e := snd G E
  exact allWithInput (test := fun (p : Graph × Graph) (e : Edge) => adjacent p.2 e.1 e.2) (fst H H).snd'
    (ColourApexFold.adjacent_poly.comp (p.snd'.prod e))

private theorem names_coverage_poly :
    ComputableInPolyTime (fun p : Graph × Graph => p.1.1.all p.2.1.contains) G B := by
  let p := fst G N
  let v := snd G N
  exact allWithInput (test := fun (p : Graph × Graph) v => p.2.1.contains v)
    (fst H H).fst' (contains p.snd'.fst' v)

private theorem compare_poly : ComputableInPolyTime (fun p : Graph × Graph => compare p.1 p.2) G B := by
  let swap := (snd H H).prod (fst H H)
  let names := bool_and' names_coverage_poly (names_coverage_poly.comp swap)
  let edges := bool_and' adjacency_coverage_poly (adjacency_coverage_poly.comp swap)
  exact bool_and' names edges

private theorem marked_poly : ComputableInPolyTime marked N B :=
  beq (binary_mod' (id' (encIn := N)) (const 18)) (const 14)

private theorem starts_poly : ComputableInPolyTime starts H V :=
  (AutarkyProfile.dedup_poly N).comp ((filter marked_poly).comp (fst V (encList E)))

private theorem decoded_literal_poly : ComputableInPolyTime decodedLiteral N L :=
  (binary_div' (id' (encIn := N)) (const 3)).prod (beq (binary_mod' id' (const 3)) (const 0))

private theorem read_literal_poly :
    ComputableInPolyTime (fun p : Graph × Nat => readLiteral p.1 p.2) Q L := by
  let p := fst Q N
  let v := snd Q N
  let legal := bool_not.comp (beq (binary_mod' v (const 3)) (const 2))
  let near := ColourApexFold.adjacent_poly.comp (p.fst'.prod (p.snd'.prod v))
  let read := findWithInput (test := fun (p : Graph × Nat) v => signedNeighbor p.1 p.2 v)
    (fst H N).fst' (bool_and' legal near)
  exact decoded_literal_poly.comp (read.optionGetDWithInput (const 0))

private theorem slot_poly (j : Nat) : ComputableInPolyTime (fun i => slot i j) N N :=
  binary_add' (binary_add' (binary_mul' (const 18) (id' (encIn := N))) (const 14)) (const (3*j))

private theorem read_row_poly :
    ComputableInPolyTime (fun p : Graph × Nat => readRow p.1 p.2) Q R := by
  let lit (j : Nat) := read_literal_poly.comp ((fst H N).prod ((slot_poly j).comp (snd H N)))
  exact cons' (lit 0) (cons' (lit 1) (cons' (lit 2) (const (encOut := R) [])))

theorem reconstruct_poly : ComputableInPolyTime reconstruct H C :=
  mapWithInput (f := readRow) (range.comp ((length_list N).comp starts_poly))
    (read_row_poly.comp ((fst H encUnary).prod (unary_to_binary.comp (snd H encUnary))))

private def verifiedRead (p : Graph × CNF Nat) : Bool :=
  EUThreeSAT.syntaxCheck p.2 && compare p.1 (graph (bank p.2))

private theorem verified_read_poly : ComputableInPolyTime verifiedRead ReadInput B := by
  let source := snd H C
  let rebuilt := graph_poly.comp (bank_poly.comp source)
  let compareGraph := compare_poly.comp ((fst H C).prod rebuilt)
  exact bool_and' (EUThreeSAT.computableInPolyTime_syntaxCheck.comp source) compareGraph

private def replyRead (p : Graph × CNF Nat) : Option (CNF Nat) :=
  if verifiedRead p then some p.2 else none

private theorem reply_read_poly : ComputableInPolyTime replyRead ReadInput (encOption C) :=
  verified_read_poly.ite ((optionSome C).comp (snd H C)) (const (encOut := encOption C) none)

private theorem read_input_poly :
    ComputableInPolyTime (fun g : Graph => (g,reconstruct g)) H ReadInput :=
  (id' (encIn := H)).prod reconstruct_poly

theorem recover_poly : ComputableInPolyTime recover H (encOption C) :=
  (reply_read_poly.comp read_input_poly).of_enc_eq (fun _ => rfl)

private theorem paired_poly : ComputableInPolyTime paired C C := by
  let opposite : ComputableInPolyTime flip L L :=
    (fst N B).prod (bool_not.comp (snd N B))
  exact listAppend' id' (map (map opposite))

private theorem shares_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => shares p.1 p.2)
    (encPair C N) B := by
  let p := fst (encPair C N) R
  let row := snd (encPair C N) R
  let request := fst (encPair (encPair C N) R) L
  let literal := snd (encPair (encPair C N) R) L
  let contains := anyWithInput (test := fun (p : (CNF Nat × Nat) × Clause Nat) l => l.1 == p.1.2)
    row (beq literal.fst' request.fst'.snd')
  exact allWithInput (test := fun (p : CNF Nat × Nat) r => r.any (fun l => l.1 == p.2))
    (fst C N) contains

private theorem pivot_poly : ComputableInPolyTime pivot C (encOption N) :=
  findWithInput (test := shares)
    ((map (fst N B)).comp (listHeadDWithInput (encIn := C) id' (const (encOut := R) []))) shares_poly

private theorem remainder_poly :
    ComputableInPolyTime (fun p : CNF Nat × Nat => binaryRemainder p.1 p.2) (encPair C N) C :=
  CanonicalResidual.TwoTerminal.restrict_poly.comp
    ((paired_poly.comp (fst C N)).prod ((snd C N).prod (const true)))

theorem solve_source_poly : ComputableInPolyTime solveSource C O := by
  let verdict := (optionSome B).comp (TwoSAT.computableInPolyTime_solve.comp remainder_poly)
  let run := optionElimWithInput (body := fun f v => some (TwoSAT.solve (binaryRemainder f v)))
    pivot_poly (const (encOut := O) none) verdict
  exact ((listIsEmpty' R).ite (const (encOut := O) (some true)) run).of_enc_eq (fun f => by
    cases e : f.isEmpty <;> cases p : pivot f <;> simp [solveSource,e,p])

theorem solve_graph_poly : ComputableInPolyTime solveGraph H O :=
  (optionElimWithInput (body := fun (_ : Graph) f => solveSource f) recover_poly
    (const (encOut := O) none) (solve_source_poly.comp (snd H C))).of_enc_eq (fun g => by
      cases h : recover g <;> simp [solveGraph,h])

#print axioms reconstruct_poly
#print axioms recover_poly
#print axioms solve_source_poly
#print axioms solve_graph_poly

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier.GraphImage.Recovery
