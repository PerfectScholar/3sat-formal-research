import ResidualImplicationDiscovery

/-! Native extraction, neighborhood comparison, and complete-block search. -/
namespace CanonicalResidual.ImplicationDiscovery

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime SharedImplication

private abbrev encLit := BatchBinary.encLit
private abbrev encRow := BatchBinary.encRow
abbrev encEdge := encPair encNat encNat
abbrev encEdges := encList encEdge
private abbrev encNames := encList encNat
abbrev encQuery := encPair encCNF encNat

private theorem orient_poly : ComputableInPolyTime orient (encPair encLit encLit) (encOption encEdge) := by
  let l := fst encLit encLit
  let r := snd encLit encLit
  have forward := (optionSome encEdge).comp (l.fst'.prod r.fst')
  have backward := (optionSome encEdge).comp (r.fst'.prod l.fst')
  exact (beq l.snd' r.snd').ite (const none) (l.snd'.ite backward forward)

theorem identify_poly : ComputableInPolyTime identify encRow (encOption encEdge) := by
  let first := headD (encA := encLit) (encL := encRow) ((0,false) : Literal Nat)
  let next := first.comp (tail (encA := encLit))
  let two := decide_eq' (length_list encLit) (const 2)
  apply (two.ite (orient_poly.comp (first.prod next)) (const none)).of_enc_eq
  intro r
  rcases r with _ | ⟨_,_ | ⟨_,_ | ⟨_,_⟩⟩⟩ <;> rfl

private theorem optionList_poly : ComputableInPolyTime Option.toList (encOption encEdge) encEdges := by
  let enc := encOption encEdge
  have code := optionElimWithInput (body := fun (_ : Option Edge) e => [e])
    (id' (encIn := enc)) (const []) (cons' (snd enc encEdge) (const []))
  exact code.of_enc_eq (fun o => by cases o <;> rfl)

theorem read_poly : ComputableInPolyTime read encCNF encEdges :=
  flatMapWithInput (f := fun (_ : CNF Nat) r => (identify r).toList) id'
    (optionList_poly.comp (identify_poly.comp (snd encCNF encRow)))

private abbrev encNeighbors := encPair encEdges encNat

theorem successors_poly : ComputableInPolyTime successors encNeighbors encNames := by
  let ctx := fst encNeighbors encEdge
  let edge := snd encNeighbors encEdge
  have stays := beq edge.fst' ctx.snd'
  exact targets_poly.comp (filterWithInput (test := fun p e => e.1 == p.2) (fst encEdges encNat) stays)

theorem sameSet_poly : ComputableInPolyTime sameSet (encPair encNames encNames) encBool := by
  let enc := encPair encNames encNames
  let names := fst enc encNat
  let name := snd enc encNat
  have forward := allWithInput (test := fun (p : List Nat × List Nat) x => p.2.contains x)
    (fst encNames encNames) (contains names.snd' name)
  have backward := allWithInput (test := fun (p : List Nat × List Nat) y => p.1.contains y)
    (snd encNames encNames) (contains names.fst' name)
  exact bool_and' forward backward

private theorem grouped_poly : ComputableInPolyTime (fun p : (Edges × Nat) × Edge => grouped p.1.1 p.1.2 p.2)
    (encPair encNeighbors encEdge) encBool := by
  let ctx := fst encNeighbors encEdge
  let edge := snd encNeighbors encEdge
  let x := successors_poly.comp (ctx.fst'.prod edge.fst')
  let u := successors_poly.comp ctx
  exact sameSet_poly.comp (x.prod u)

private abbrev NeighborhoodChoice := (Edges × Nat) × Option Edge
private abbrev encNeighborhoodChoice := encPair encNeighbors (encOption encEdge)

private theorem maybeGrouped_poly : ComputableInPolyTime
    (fun p : NeighborhoodChoice => p.2.elim false (grouped p.1.1 p.1.2)) encNeighborhoodChoice encBool := by
  let state := fst encNeighborhoodChoice encEdge
  let edge := snd encNeighborhoodChoice encEdge
  have body : ComputableInPolyTime (fun p : NeighborhoodChoice × Edge =>
      grouped p.1.1.1 p.1.1.2 p.2) (encPair encNeighborhoodChoice encEdge) encBool :=
    grouped_poly.comp' (state.fst'.prod edge)
  exact optionElimWithInput (body := fun p e => grouped p.1.1 p.1.2 e)
    (snd encNeighbors (encOption encEdge)) (const false) body

private theorem neighborhoodChoice_poly : ComputableInPolyTime
    (fun p : Query × Clause Nat => ((read p.1.1,p.1.2),identify p.2))
    (encPair encQuery encRow) encNeighborhoodChoice := by
  let query := fst encQuery encRow
  have key : ComputableInPolyTime (fun p : Query × Clause Nat => (read p.1.1,p.1.2))
      (encPair encQuery encRow) encNeighbors :=
    (read_poly.comp' query.fst').prod query.snd'
  exact key.prod (identify_poly.comp' (snd encQuery encRow))

private theorem selected_poly : ComputableInPolyTime (fun p : Query × Clause Nat => selected p.1 p.2)
    (encPair encQuery encRow) encBool :=
  maybeGrouped_poly.comp' neighborhoodChoice_poly

theorem frame_poly : ComputableInPolyTime frame encQuery encCNF :=
  filterWithInput (fst encCNF encNat) (bool_not.comp selected_poly)

theorem block_poly : ComputableInPolyTime block encQuery encEdges :=
  read_poly.comp (filterWithInput (fst encCNF encNat) selected_poly)

theorem good_poly : ComputableInPolyTime good encQuery encBool :=
  saves_poly.comp block_poly

theorem pick_poly : ComputableInPolyTime pick encCNF (encOption encNat) :=
  findWithInput (test := fun f u => good (f,u)) (sources_poly.comp read_poly) good_poly

theorem plan_poly : ComputableInPolyTime (fun p : Query × Nat => plan p.1 p.2)
    (encPair encQuery encNat) SharedImplication.encInput := by
  let query := fst encQuery encNat
  exact (frame_poly.comp query).prod ((block_poly.comp query).prod (snd encQuery encNat))

theorem emit_poly : ComputableInPolyTime (fun p : Query × Nat => SharedImplication.output (plan p.1 p.2))
    (encPair encQuery encNat) encCNF :=
  SharedImplication.output_poly.comp' plan_poly

end CanonicalResidual.ImplicationDiscovery

#print axioms CanonicalResidual.ImplicationDiscovery.identify_poly
#print axioms CanonicalResidual.ImplicationDiscovery.pick_poly
#print axioms CanonicalResidual.ImplicationDiscovery.plan_poly
