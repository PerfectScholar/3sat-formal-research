import ResidualImplicationIntersection
import ResidualImplicationDiscoveryNative

/-! Native search and extraction for saving explicit implication blocks. -/
namespace CanonicalResidual.ImplicationIntersection

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime SharedImplication
open ImplicationDiscovery (encEdge encEdges successors_poly identify_poly read_poly)

private abbrev encNames := encList encNat
abbrev encBlock := encPair encNames encNames
private abbrev encTrial := encPair encEdges encEdge
private abbrev encRow := BatchBinary.encRow

private theorem flip_poly : ComputableInPolyTime flip encEdges encEdges :=
  map ((snd encNat encNat).prod (fst encNat encNat))

theorem common_poly : ComputableInPolyTime common encTrial encNames := by
  let graph := fst encEdges encEdge
  let p := snd encEdges encEdge
  let x := successors_poly.comp (graph.prod p.fst')
  let y := successors_poly.comp (graph.prod p.snd')
  let tag := snd encTrial encNat
  have member : ComputableInPolyTime (fun p : (Edges × Edge) × Nat =>
      (ImplicationDiscovery.successors (p.1.1,p.1.2.2)).contains p.2)
      (encPair encTrial encNat) encBool :=
    contains (y.comp (fst encTrial encNat)) tag
  exact filterWithInput
    (test := fun (p : Edges × Edge) v => (ImplicationDiscovery.successors (p.1,p.2.2)).contains v) x member

theorem savesPair_poly : ComputableInPolyTime savesPair encTrial encBool := by
  let p := snd encEdges encEdge
  have different := bool_not.comp (beq p.fst' p.snd')
  have many := unary_le' (const 3) ((length_list encNat).comp common_poly)
  exact bool_and' different many

private theorem pickPair_poly : ComputableInPolyTime pickPair encEdges (encOption encEdge) :=
  findWithInput (test := fun es e => savesPair (es,e)) (TwoTerminal.endpointPairs_poly.comp sources_poly)
    savesPair_poly

private theorem blockAt_poly : ComputableInPolyTime blockAt encTrial encBlock := by
  let p := snd encEdges encEdge
  have two := cons' p.fst' (cons' p.snd' (const []))
  exact two.prod common_poly

private theorem leftBlock_poly : ComputableInPolyTime leftBlock encEdges (encOption encBlock) :=
  optionMapWithInput (f := fun es e => blockAt (es,e)) pickPair_poly blockAt_poly

theorem find_poly : ComputableInPolyTime find encEdges (encOption encBlock) := by
  let candidate := snd encEdges encBlock
  have fallback := optionMapWithInput (f := fun (_ : Edges) (b : Block) => b.swap)
    (leftBlock_poly.comp flip_poly) (candidate.snd'.prod candidate.fst')
  have check := optionElimWithInput (body := fun (_ : Edges) b => some b)
    leftBlock_poly fallback ((optionSome encBlock).comp candidate)
  exact check.of_enc_eq fun es => by cases h : leftBlock es <;> simp [find,h]

private abbrev BlockChoice := Block × Option Edge
private abbrev encBlockChoice := encPair encBlock (encOption encEdge)

private theorem inBlock_poly : ComputableInPolyTime (fun p : Block × Edge => inBlock p.1 p.2)
    (encPair encBlock encEdge) encBool := by
  let b := fst encBlock encEdge
  let e := snd encBlock encEdge
  exact bool_and' (contains b.fst' e.fst') (contains b.snd' e.snd')

private theorem chooseRow_poly : ComputableInPolyTime
    (fun p : BlockChoice => p.2.elim false (inBlock p.1)) encBlockChoice encBool := by
  have test : ComputableInPolyTime (fun p : BlockChoice × Edge => inBlock p.1.1 p.2)
      (encPair encBlockChoice encEdge) encBool :=
    inBlock_poly.comp' ((fst encBlockChoice encEdge).fst'.prod (snd encBlockChoice encEdge))
  exact optionElimWithInput (body := fun p e => inBlock p.1 e)
    (snd encBlock (encOption encEdge)) (const false) test

private theorem marked_poly : ComputableInPolyTime
    (fun p : Block × Clause Nat => ImplicationDiscovery.marked (inBlock p.1) p.2)
    (encPair encBlock encRow) encBool :=
  chooseRow_poly.comp' ((fst encBlock encRow).prod (identify_poly.comp (snd encBlock encRow)))

abbrev PlanArgs := CNF Nat × (Block × Nat)
abbrev encArgs := encPair encCNF (encPair encBlock encNat)

private theorem clauseTest_poly : ComputableInPolyTime
    (fun p : PlanArgs × Clause Nat => ImplicationDiscovery.marked (inBlock p.1.2.1) p.2)
    (encPair encArgs encRow) encBool := by
  let args := fst encArgs encRow
  let row := snd encArgs encRow
  exact marked_poly.comp' (args.snd'.fst'.prod row)

theorem plan_poly : ComputableInPolyTime (fun p : PlanArgs => plan p.1 p.2.1 p.2.2)
    encArgs SharedImplication.encInput := by
  let base := fst encCNF (encPair encBlock encNat)
  let z := (snd encCNF (encPair encBlock encNat)).snd'
  have frame := filterWithInput (test := fun p r => !(ImplicationDiscovery.marked (inBlock p.2.1) r))
    base (bool_not.comp clauseTest_poly)
  have chosen := filterWithInput (test := fun p r => ImplicationDiscovery.marked (inBlock p.2.1) r)
    base clauseTest_poly
  exact frame.prod ((read_poly.comp chosen).prod z)

theorem emit_poly : ComputableInPolyTime (fun p : PlanArgs => output (plan p.1 p.2.1 p.2.2))
    encArgs encCNF :=
  SharedImplication.output_poly.comp' plan_poly

end CanonicalResidual.ImplicationIntersection

#print axioms CanonicalResidual.ImplicationIntersection.find_poly
#print axioms CanonicalResidual.ImplicationIntersection.plan_poly
