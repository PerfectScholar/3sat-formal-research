import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourRead
import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourPieceCount
import ResidualColourApexFoldNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (encSystem)
open AffineClauseVolume (Query Satisfiable encQuery)
open ColourApexFold (induce)
open ConditionalMass (surviving)
open CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour (key_poly)

set_option maxRecDepth 19000
set_option maxHeartbeats 2900000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev V := encList N
private abbrev E := encPair N N
private abbrev H := encPair V (encList E)
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev G := encSystem
private abbrev Q := encQuery
private abbrev O := encOption H
private abbrev D := encOption B
private abbrev A := encOption N

private theorem zero_colour_edge_poly : ComputableInPolyTime (fun e => edgeAtColour e 0) E R := by
  let yes := const (encIn := E) (encOut := B) true
  let left := ((key_poly 0).comp (fst N N)).prod yes
  let right := ((key_poly 0).comp (snd N N)).prod yes
  exact cons' left (cons' right (const []))

private theorem carries_edge_poly :
    ComputableInPolyTime (fun p : List Nat × Clause Nat => carriesEdge p.1 p.2) (encPair V R) B := by
  let P := encPair V R
  let q := fst P E
  let e := snd P E
  let left := contains q.fst' e.fst'
  let right := contains q.fst' e.snd'
  let shape := beq q.snd' (zero_colour_edge_poly.comp e)
  exact (bool_and' (bool_and' left right) shape).comp
    (id'.prod (ColourApexFold.key_poly.comp (snd V R)))

theorem colour_image_poly : ComputableInPolyTime colourImage Q H := by
  let vs := (CanonicalResidual.AutarkyProfile.dedup_poly N).comp ((map ColourApexFold.group_poly).comp (fst G C))
  let select := filterWithInput (test := fun (p : List Nat × CNF Nat) r => carriesEdge p.1 r)
    (snd V C) (carries_edge_poly.comp ((fst (encPair V C) R).fst'.prod (snd (encPair V C) R)))
  let edges := (map ColourApexFold.key_poly).comp select
  exact ((fst V C).prod edges).comp (vs.prod (snd G C))

theorem read_colour_graph_poly : ComputableInPolyTime readColourGraph Q O := by
  let queue := fst Q H
  let graph := snd Q H
  let same := beq queue (colour_query_poly.comp graph)
  let e := snd (encPair Q H) E
  let loops := allWithInput (test := fun (_ : Query × ColourGraph) e => e.1 != e.2)
    graph.snd' (bool_not.comp (beq e.fst' e.snd'))
  let guard := bool_and' same loops
  exact (guard.ite ((optionSome H).comp graph) (const (encOut := O) none)).comp (id'.prod colour_image_poly)

theorem combine_piece_counts_poly : ComputableInPolyTime combinePieceCounts V N := by
  let div := binary_prod.comp ((map (const (encIn := N) (encOut := N) 3)).comp (listTail N))
  exact binary_div' binary_prod div

def reportPieceCounts (counts : List (Option Nat)) : Option Nat :=
  if counts.all Option.isSome then some (combinePieceCounts (counts.map (·.getD 0))) else none

private theorem report_piece_counts_poly : ComputableInPolyTime reportPieceCounts (encList A) A := by
  let ready := allWithInput (test := fun (_ : List (Option Nat)) a => a.isSome) id'
    (optionIsSome (snd (encList A) A))
  let counts := map (optionGetDWithInput (id' (encIn := A)) (const (encOut := N) 0))
  exact ready.ite ((optionSome N).comp (combine_piece_counts_poly.comp counts)) (const none)

def countWith (localCount : ColourGraph → Option Nat) (g : ColourGraph) : Option Nat :=
  reportPieceCounts ((ColourApexFold.CutFactor.factor g).map fun vs =>
    localCount (induce (ColourApexFold.CutFactor.prepare g) vs))

theorem count_with_exact {localCount : ColourGraph → Option Nat} {g : ColourGraph} {n : Nat}
    (exact : ∀ {h k}, localCount h = some k → k = (colourings h).card)
    (unique : g.1.Nodup) (covered : ColourApexFold.PairQuotient.ScopedEdges g)
    (found : countWith localCount g = some n) : n = (colourings g).card := by
  let pieces := ColourApexFold.CutFactor.factor g
  let h := ColourApexFold.CutFactor.prepare g
  let counts := pieces.map fun vs => localCount (induce h vs)
  change reportPieceCounts counts = some n at found
  by_cases yes : counts.all Option.isSome = true
  · have answer : combinePieceCounts (counts.map (·.getD 0)) = n := by
      simpa [reportPieceCounts,yes] using found
    have entries : counts.map (·.getD 0) = pieces.map fun vs => (colourings (induce h vs)).card := by
      rw [show counts = pieces.map (fun vs => localCount (induce h vs)) from rfl,List.map_map]
      apply List.map_congr_left
      intro vs used
      have available := List.all_eq_true.mp yes _ (List.mem_map_of_mem (f := fun vs => localCount (induce h vs)) used)
      cases sample : localCount (induce h vs) with
      | none => simp [sample] at available
      | some k => simpa [Function.comp_apply,sample] using exact sample
    rw [← answer,entries]
    exact combine_piece_counts g unique covered
  · simp [reportPieceCounts,yes] at found

theorem count_with_poly {localCount : ColourGraph → Option Nat}
    (localTime : ComputableInPolyTime localCount H A) : ComputableInPolyTime (countWith localCount) H A := by
  let facts := ColourApexFold.CutFactor.prepare_poly.prod ColourApexFold.CutFactor.factor_poly
  let P := encPair H (encList V)
  let each := ColourApexFold.induce_poly.comp ((fst P V).fst'.prod (snd P V))
  let counts := mapWithInput (f := fun (p : ColourGraph × List (List Nat)) (vs : List Nat) =>
    localCount (induce p.1 vs)) (snd H (encList V)) (localTime.comp each)
  exact report_piece_counts_poly.comp (counts.comp facts)

def countColourCutCNF (localCount : ColourGraph → Option Nat) (f : CNF Nat) : Option Nat :=
  (readColourGraph (paritySource f)).bind (countWith localCount)

theorem count_colour_cut_cnf_exact {localCount : ColourGraph → Option Nat} {f : CNF Nat} {n : Nat}
    (exact : ∀ {g k}, localCount g = some k → k = (colourings g).card)
    (hit : countColourCutCNF localCount f = some n) :
    n = (surviving (XORSAT.labels (paritySource f).1).toFinset (paritySource f).1 (paritySource f).2).card := by
  obtain ⟨g,read,answer⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨same,covered,_,unique⟩ := read_colour_checked read
  rw [same]
  exact (count_with_exact exact unique covered answer).trans
    (exact_survival_counts_colourings covered (read_raw_colour_incident read)).symm

theorem count_colour_cut_cnf_poly {localCount : ColourGraph → Option Nat}
    (localTime : ComputableInPolyTime localCount H A) :
    ComputableInPolyTime (countColourCutCNF localCount) C A :=
  (optionElimWithInput (body := fun (_ : CNF Nat) g => countWith localCount g)
    (read_colour_graph_poly.comp parity_source_poly) (const (encOut := A) none)
    ((count_with_poly localTime).comp (snd C H))).of_enc_eq
    (fun f => by
      unfold countColourCutCNF
      simp only [Function.comp_apply]
      cases readColourGraph (paritySource f) <;> rfl)

def solveColourCut (q : Query) : Option Bool :=
  (readColourGraph q).bind ColourApexFold.CutFactor.solveGraph

theorem solve_colour_cut_exact {q : Query} {b : Bool} (hit : solveColourCut q = some b) :
    b = true ↔ Satisfiable q := by
  obtain ⟨g,found,verdict⟩ := Option.bind_eq_some_iff.mp hit
  exact (ColourApexFold.CutFactor.solve_graph_exact verdict).trans (read_colour_exact found).symm

theorem solve_colour_cut_poly : ComputableInPolyTime solveColourCut Q D :=
  (optionElimWithInput (body := fun (_ : Query) g => ColourApexFold.CutFactor.solveGraph g)
    read_colour_graph_poly (const (encOut := D) none)
    (ColourApexFold.CutFactor.solve_graph_poly.comp (snd Q H))).of_enc_eq
    (fun q => by unfold solveColourCut; cases readColourGraph q <;> rfl)

def solveColourCutCNF (f : CNF Nat) : Option Bool :=
  (solveColourCut (paritySource f)).orElse fun _ => solvePureRepairCNF f

theorem solve_colour_cut_cnf_exact {f : CNF Nat} {b : Bool} (hit : solveColourCutCNF f = some b) :
    b = true ↔ f.Satisfiable := by
  cases result : solveColourCut (paritySource f) with
  | none => exact solve_pure_repair_cnf_exact (by simpa [solveColourCutCNF,result] using hit)
  | some c =>
    have equal : c = b := by simpa [solveColourCutCNF,result] using hit
    subst b
    exact (solve_colour_cut_exact result).trans (parity_source_sat f)

attribute [local irreducible] solveColourCut paritySource solvePureRepairCNF in
theorem solve_colour_cut_cnf_poly : ComputableInPolyTime solveColourCutCNF C D :=
  BinaryTorsoPath.Mixed.orElse_poly (solve_colour_cut_poly.comp parity_source_poly) solve_pure_repair_cnf_poly

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction
