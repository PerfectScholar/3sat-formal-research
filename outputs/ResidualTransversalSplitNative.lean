import ResidualTransversalSplitShape
import ResidualTransversalSquareRegularNative

/-! Uniform binary reduction to triples that meet three distinct square components. -/
namespace CanonicalResidual.ConflictTransversal.Squares

open CanonicalResidual.ConflictTransversal
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

section
variable {V : Type} (enc : V ↪ List Bool)

private abbrev encRows := encList (encList enc)
private abbrev encEdges := encList (encPair enc enc)
private abbrev encIndexed := encPair (encList enc) encUnary
private abbrev encPos := encPair enc encUnary
private abbrev encOut := encAdded enc encUnary
private abbrev encNewRow := encList (encOut enc)
private abbrev encNewEdge := encPair (encOut enc) (encOut enc)
private abbrev encSmallPair := encPair encUnary encUnary

private theorem emitPort_poly : ComputableInPolyTime (fun p : Nat × (V × Nat) => emitPort p.1 p.2)
    (encPair encUnary (encPos enc)) (encNewRow enc) := by
  let i := fst encUnary (encPos enc)
  let pos := snd encUnary (encPos enc)
  have pair := listGetDWithInput (const (encOut := encList encSmallPair) portPairs) pos.snd' (2,4)
  have l := (fresh_poly enc encUnary).comp (i.prod pair.fst')
  have r := (fresh_poly enc encUnary).comp (i.prod pair.snd')
  have old := (inl_added_poly enc encUnary).comp pos.fst'
  exact cons' old (cons' l (cons' r (const [])))

private theorem emitEnds_poly : ComputableInPolyTime (emitEnds (V := V)) encUnary (encList (encNewRow enc)) := by
  have vertex (j : Nat) := (fresh_poly enc encUnary).comp ((id' (encIn := encUnary)).prod (const (encOut := encUnary) j))
  have triple (a b c : Nat) := cons' (vertex a) (cons' (vertex b) (cons' (vertex c) (const [])))
  exact cons' (triple 1 5 9) (cons' (triple 3 7 11) (const []))

private theorem emitGroup_poly : ComputableInPolyTime emitGroup (encIndexed enc) (encList (encNewRow enc)) := by
  let p := fst (encIndexed enc) (encPos enc)
  let t := snd (encIndexed enc) (encPos enc)
  have key := snd (encList enc) encUnary
  have indexed := (zipIdx enc).comp (fst (encList enc) encUnary)
  have run := (emitPort_poly enc).comp (p.snd'.prod t)
  have selected : ComputableInPolyTime (fun q : (List V × Nat) × (V × Nat) => emitPort q.1.2 q.2)
      (encPair (encIndexed enc) (encPos enc)) (encNewRow enc) := run.of_enc_eq (fun _ => rfl)
  have first := mapWithInput (f := fun (p : List V × Nat) site => emitPort p.2 site) indexed selected
  exact listAppend' first ((emitEnds_poly enc).comp key)

private theorem privateEdges_poly : ComputableInPolyTime (fun (p : List V × Nat) =>
      threeSquares.map (Padding.mapEdge (fresh p.2))) (encIndexed enc) (encList (encNewEdge enc)) := by
  let key := (fst (encIndexed enc) encSmallPair).snd'
  let edge := snd (encIndexed enc) encSmallPair
  let write := fresh_poly enc encUnary
  have pair := (write.comp (key.prod edge.fst')).prod (write.comp (key.prod edge.snd'))
  exact mapWithInput (f := fun (p : List V × Nat) e => Padding.mapEdge (fresh p.2) e) (const threeSquares) pair

theorem splitGroups_poly : ComputableInPolyTime splitGroups (encInstance enc) (encInstance (encOut enc)) := by
  let graph := encInstance enc
  have indexed := (zipIdx (encList enc)).comp (fst (encRows enc) (encEdges enc))
  have blocks := flatMapWithInput (f := fun (_ : Instance V) p => emitGroup p) indexed
    ((emitGroup_poly enc).comp (snd graph (encIndexed enc)))
  have old := (oldEdges_poly enc encUnary).comp (snd (encRows enc) (encEdges enc))
  have freshEdges := (privateEdges_poly enc).comp (snd graph (encIndexed enc))
  have perGroup : ComputableInPolyTime (fun p : Instance V × (List V × Nat) =>
      threeSquares.map (Padding.mapEdge (fresh p.2.2))) (encPair graph (encIndexed enc)) (encList (encNewEdge enc)) :=
    freshEdges.of_enc_eq (fun _ => rfl)
  have added := flatMapWithInput (f := fun (_ : Instance V) (p : List V × Nat) =>
    threeSquares.map (Padding.mapEdge (fresh p.2))) indexed perGroup
  have built := blocks.prod (listAppend' old added)
  apply built.of_enc_eq
  intro g
  rw [splitGroups,privateEdges]
  rfl

end

abbrev TernaryOutput := Added RegularOutput Nat
abbrev encSeparated := encAdded encRegular encUnary

def ternarySquareDecision : Set (Instance TernaryOutput) := {g | TernarySquares g ∧ HasTransversal g}

def reduceTernarySquares (f : CNF Nat) : Instance TernaryOutput := splitGroups (reduceRegular f)

theorem reduceTernarySquares_poly : ComputableInPolyTime reduceTernarySquares encCNF (encInstance encSeparated) :=
  (splitGroups_poly encRegular).comp reduceRegular_poly

theorem reduceTernarySquares_shape (f : CNF Nat) : TernarySquares (reduceTernarySquares f) :=
  splitGroups_shape _ (reduceRegular_shape f)

theorem reduceTernarySquares_exact (f : CNF Nat) : f ∈ ThreeSATThree ↔ reduceTernarySquares f ∈ ternarySquareDecision := by
  have regular := reduceRegular_shape f
  have original := (reduceRegular_exact f).trans (and_iff_right regular)
  change f ∈ ThreeSATThree ↔ TernarySquares (reduceTernarySquares f) ∧ HasTransversal (reduceTernarySquares f)
  rw [and_iff_right (reduceTernarySquares_shape f),reduceTernarySquares,splitGroups_exact _ regular.1]
  exact original

theorem ternarySquareDecision_hard : NPHard (encInstance encSeparated) ternarySquareDecision :=
  ThreeSATThree_npHard.trans ⟨reduceTernarySquares,reduceTernarySquares_poly,reduceTernarySquares_exact⟩

theorem splitThreeSquares_noTransversal : ¬ HasTransversal (splitGroups (fourBlocks,threeSquares)) :=
  fun model => threeSquares_noTransversal ((splitGroups_exact _ threeSquares_exactThree).mp model)

theorem splitThreeSquares_ternary : TernarySquares (splitGroups (fourBlocks,threeSquares)) := by
  apply splitGroups_shape
  refine ⟨threeSquares_exactThree,by decide,threePortCells,?_,?_,threePort_edges.symm,?_⟩
  · rw [threePort_nodes]
    exact List.nodup_range
  · decide
  · intro v
    rw [threePort_nodes]
    exact (show fourBlocks.flatten.Perm (List.range 12) from by decide).mem_iff

end CanonicalResidual.ConflictTransversal.Squares

#print axioms CanonicalResidual.ConflictTransversal.Squares.reduceTernarySquares_poly
#print axioms CanonicalResidual.ConflictTransversal.Squares.reduceTernarySquares_shape
#print axioms CanonicalResidual.ConflictTransversal.Squares.reduceTernarySquares_exact
#print axioms CanonicalResidual.ConflictTransversal.Squares.ternarySquareDecision_hard
