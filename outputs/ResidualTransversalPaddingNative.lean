import ResidualTransversalPaddingShape
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Sum

namespace CanonicalResidual.ConflictTransversal.Padding

open CanonicalResidual.ConflictTransversal
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

abbrev encKey : Key ↪ List Bool := encPair encUnary encBool
private abbrev encAux := encPair encKey encUnary
abbrev encLiftWith (enc : V ↪ List Bool) : Lift V ↪ List Bool := encSum enc encAux

section
variable {V : Type} (enc : V ↪ List Bool)

private abbrev encRow := encList enc
private abbrev encIndexed := encPair (encRow enc) encUnary
private abbrev encRows := encList (encRow enc)
private abbrev encEdges := encList (encPair enc enc)
private abbrev encBase := encInstance enc

private theorem inl_poly : ComputableInPolyTime (Sum.inl (β := Key × Nat)) enc (encLiftWith enc) :=
  (ComputableInDegree.inl enc encAux).computableInPolyTime

private theorem label_poly : ComputableInPolyTime (fun p : Key × Nat => label p.1 p.2) encAux (encLiftWith enc) :=
  (ComputableInDegree.inr enc encAux).computableInPolyTime

private theorem missing_poly : ComputableInPolyTime (missing (V := V)) (encRow enc) (encList encBool) := by
  have length := length_list enc
  have one := unary_lt' length (const 2)
  have two := unary_lt' length (const 3)
  have first : ComputableInPolyTime
      (fun B : List V => if decide (B.length < 2) = true then [false] else []) (encRow enc) (encList encBool) :=
    one.ite (const [false]) (const [])
  have second : ComputableInPolyTime
      (fun B : List V => if decide (B.length < 3) = true then [true] else []) (encRow enc) (encList encBool) :=
    two.ite (const [true]) (const [])
  apply (listAppend' first second).of_enc_eq
  intro B
  simp only [missing,decide_eq_true_eq]

private theorem missingKeys_poly : ComputableInPolyTime (missingKeys (V := V)) (encIndexed enc) (encList encKey) := by
  let q := fst (encIndexed enc) encBool
  exact mapWithInput (f := fun p b => (p.2,b)) ((missing_poly enc).comp (fst (encRow enc) encUnary))
    (q.snd'.prod (snd (encIndexed enc) encBool))

private theorem keys_poly : ComputableInPolyTime (keys (V := V)) (encBase enc) (encList encKey) := by
  have indexed := (zipIdx (encRow enc)).comp (fst (encRows enc) (encEdges enc))
  exact flatMapWithInput (f := fun (_ : Instance V) p => missingKeys p) indexed
    ((missingKeys_poly enc).comp (snd (encBase enc) (encIndexed enc)))

private theorem padBlock_poly : ComputableInPolyTime (padBlock (V := V)) (encIndexed enc) (encList (encLiftWith enc)) := by
  have originals := (ComputableInPolyTime.map (inl_poly enc)).comp (fst (encRow enc) encUnary)
  have one := (label_poly enc).comp ((id' (encIn := encKey)).prod (const 12))
  exact listAppend' originals ((ComputableInPolyTime.map one).comp (missingKeys_poly enc))

private theorem gadgetBlocks_poly : ComputableInPolyTime (gadgetBlocks (V := V)) encKey (encList (encList (encLiftWith enc))) := by
  let input := encPair encKey (encList encUnary)
  let p := fst input encUnary
  let n := snd input encUnary
  have row := mapWithInput (f := fun (p : Key × List Nat) n => label (V := V) p.1 n)
    (snd encKey (encList encUnary)) ((label_poly enc).comp (p.fst'.prod n))
  exact mapWithInput (f := fun (k : Key) r => r.map (label (V := V) k)) (const fourBlocks) row

private theorem gadgetEdgesWith_poly (edges : Edges) : ComputableInPolyTime (gadgetEdgesWith (V := V) edges) encKey
    (encList (encPair (encLiftWith enc) (encLiftWith enc))) := by
  let edge := encPair encUnary encUnary
  let k := fst encKey edge
  let e := snd encKey edge
  have p := (label_poly enc).comp (k.prod e.fst')
  have q := (label_poly enc).comp (k.prod e.snd')
  exact mapWithInput (f := fun k e => mapEdge (label (V := V) k) e) (const edges) (p.prod q)

theorem padWith_poly_of_encoding (extra : Edges) : ComputableInPolyTime (padWith (V := V) extra) (encBase enc) (encInstance (encLiftWith enc)) := by
  have indexed := (zipIdx (encRow enc)).comp (fst (encRows enc) (encEdges enc))
  have blocks := (ComputableInPolyTime.map (padBlock_poly enc)).comp indexed
  have addedBlocks := flatMapWithInput (f := fun (_ : Instance V) k => gadgetBlocks (V := V) k)
    (keys_poly enc) ((gadgetBlocks_poly enc).comp (snd (encBase enc) encKey))
  have originalEdge := ((inl_poly enc).comp (fst enc enc)).prod ((inl_poly enc).comp (snd enc enc))
  have edges := (ComputableInPolyTime.map originalEdge).comp (snd (encRows enc) (encEdges enc))
  have addedEdges := flatMapWithInput (f := fun (_ : Instance V) k => gadgetEdgesWith (V := V) extra k)
    (keys_poly enc) ((gadgetEdgesWith_poly enc extra).comp (snd (encBase enc) encKey))
  exact (listAppend' blocks addedBlocks).prod (listAppend' edges addedEdges)

end

abbrev encLift : Lift Vertex ↪ List Bool := encLiftWith encVertex

theorem padWith_poly (extra : Edges) : ComputableInPolyTime (padWith (V := Vertex) extra)
    (encInstance encVertex) (encInstance encLift) := padWith_poly_of_encoding encVertex extra

theorem pad_poly : ComputableInPolyTime (pad (V := Vertex)) (encInstance encVertex) (encInstance encLift) :=
  padWith_poly links

def ExactShapeAt (size : Nat) (g : Instance V) : Prop := Bounded g ∧ (∀ B ∈ g.1, B.length = 3) ∧ ComponentsAtMost g size ∧
  (∀ v, (v,v) ∉ g.2)

def ExactShape (g : Instance V) : Prop := ExactShapeAt 5 g

theorem padWith_shape (g : Instance Vertex) (extra : Edges) (size : Nat) (floor : 3 ≤ size)
    (shape : WellShaped g) (degree : TwoNeighbors (fourBlocks,extra)) (small : ComponentsAtMost (fourBlocks,extra) size)
    (covered : ∀ e ∈ extra, (e.1 = 12 ∨ e.1 ∈ fourBlocks.flatten) ∧ (e.2 = 12 ∨ e.2 ∈ fourBlocks.flatten))
    (loopless : ∀ e ∈ extra, e.1 ≠ e.2) : ExactShapeAt size (padWith extra g) := by
  have width : ∀ B ∈ (padWith extra g).1, B.length = 3 := pad_width g shape.2.2.1 shape.1.width
  exact ⟨⟨fun B used => (width B used).le,pad_partition g shape.1.partition,
    padWith_endpoints g extra shape.1.endpoints covered,padWith_degree g extra shape.1.degree degree⟩, width,
    padWith_components g extra size floor shape.2.1 small,padWith_loopless g extra shape.2.2.2 loopless⟩

theorem pad_shape (g : Instance Vertex) (shape : WellShaped g) : ExactShape (pad g) :=
  padWith_shape g links 5 (by decide) shape link_degree link_components link_covered link_loopless

def exactDecision : Set (Instance (Lift Vertex)) := {g | ExactShape g ∧ HasTransversal g}

def reduceExact (f : CNF Nat) : Instance (Lift Vertex) := pad (reduce f)

theorem reduceExact_shape (f : CNF Nat) : ExactShape (reduceExact f) := pad_shape _ (reduce_shape f)

theorem reduceExact_poly : ComputableInPolyTime reduceExact encCNF (encInstance encLift) :=
  pad_poly.comp reduce_poly

theorem reduceExact_exact (f : CNF Nat) : f ∈ ThreeSATThree ↔ reduceExact f ∈ exactDecision := by
  have original : f ∈ ThreeSATThree ↔ HasTransversal (reduce f) :=
    (reduce_exact f).trans (and_iff_right (reduce_shape f))
  change f ∈ ThreeSATThree ↔ ExactShape (reduceExact f) ∧ HasTransversal (pad (reduce f))
  rw [and_iff_right (reduceExact_shape f),pad_exact]
  exact original

theorem exactDecision_hard : NPHard (encInstance encLift) exactDecision :=
  ThreeSATThree_npHard.trans ⟨reduceExact,reduceExact_poly,reduceExact_exact⟩

end CanonicalResidual.ConflictTransversal.Padding

#print axioms CanonicalResidual.ConflictTransversal.Padding.pad_poly
#print axioms CanonicalResidual.ConflictTransversal.Padding.reduceExact_shape
#print axioms CanonicalResidual.ConflictTransversal.Padding.exactDecision_hard
