import ResidualTransversalSquareRegular

/-! Charge the isolate scan and all private squares in the original binary encoding. -/
namespace CanonicalResidual.ConflictTransversal.Squares

open CanonicalResidual.ConflictTransversal
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

abbrev encAdded (enc : V ↪ List Bool) (encI : I ↪ List Bool) : Added V I ↪ List Bool :=
  encSum enc (encPair encI encUnary)

section
variable {V : Type} (enc : V ↪ List Bool)

private abbrev encNames := encList enc
private abbrev encRows := encList (encNames enc)
private abbrev encEdge := encPair enc enc
private abbrev encEdges := encList (encEdge enc)
private abbrev encGraph := encInstance enc
private abbrev encVertexOut := encAdded enc enc
private abbrev encRowOut := encList (encVertexOut enc)
private abbrev encEdgeOut := encPair (encVertexOut enc) (encVertexOut enc)

theorem inl_added_poly (encI : I ↪ List Bool) :
    ComputableInPolyTime (Sum.inl (β := I × Nat)) enc (encAdded enc encI) :=
  sumInl enc (encPair encI encUnary)

theorem fresh_poly (encI : I ↪ List Bool) :
    ComputableInPolyTime (fun p : I × Nat => fresh p.1 p.2) (encPair encI encUnary) (encAdded enc encI) :=
  sumInr enc (encPair encI encUnary)

theorem flatten_rows_poly : ComputableInPolyTime (List.flatten (α := V)) (encRows enc) (encNames enc) := by
  simpa only [List.flatMap_id'] using
    (flatMapWithInput (f := fun (_ : List (List V)) r => r) (id' (encIn := encRows enc)) (snd (encRows enc) (encNames enc)))

theorem oldRows_poly (encI : I ↪ List Bool) :
    ComputableInPolyTime (List.map (List.map (Sum.inl (β := I × Nat)))) (encRows enc)
      (encList (encList (encAdded enc encI))) :=
  ComputableInPolyTime.map (ComputableInPolyTime.map (inl_added_poly enc encI))

theorem oldEdges_poly (encI : I ↪ List Bool) :
    ComputableInPolyTime (List.map (Padding.mapEdge (Sum.inl (β := I × Nat)))) (encEdges enc)
      (encList (encPair (encAdded enc encI) (encAdded enc encI))) := by
  let f := inl_added_poly enc encI
  have edge := (f.comp (fst enc enc)).prod (f.comp (snd enc enc))
  exact ComputableInPolyTime.map edge

theorem hasEdge_poly [DecidableEq V] :
    ComputableInPolyTime (fun p : List (V × V) × V => hasEdge p.1 p.2) (encPair (encEdges enc) enc) encBool := by
  let query := encPair (encEdges enc) enc
  let key := (fst query (encEdge enc)).snd'
  let edge := snd query (encEdge enc)
  exact anyWithInput (test := fun p e => (e.1 == p.2) || (e.2 == p.2)) (fst (encEdges enc) enc)
    (bool_or' (beq edge.fst' key) (beq edge.snd' key))

theorem singletons_poly [DecidableEq V] : ComputableInPolyTime singletons (encGraph enc) (encNames enc) := by
  let g := fst (encGraph enc) enc
  have key := g.snd'.prod (snd (encGraph enc) enc)
  have raw := bool_not.comp ((hasEdge_poly enc).comp key)
  have test : ComputableInPolyTime (fun p : Instance V × V => !hasEdge p.1.2 p.2) (encPair (encGraph enc) enc) encBool :=
    raw.of_enc_eq (fun _ => rfl)
  exact filterWithInput (test := fun (g : Instance V) v => !hasEdge g.2 v)
    ((flatten_rows_poly enc).comp (fst (encRows enc) (encEdges enc))) test

private theorem singleRow_poly : ComputableInPolyTime singleRow enc (encRowOut enc) := by
  have slot (i : Nat) := (fresh_poly enc enc).comp ((id' (encIn := enc)).prod (const (encOut := encUnary) i))
  exact cons' (slot 0) (cons' (slot 1) (cons' (slot 2) (const [])))

private theorem singleEdges_poly : ComputableInPolyTime (fun v : V => localEdges (singleCell v)) enc
    (encList (encEdgeOut enc)) := by
  have slot (i : Nat) := (fresh_poly enc enc).comp ((id' (encIn := enc)).prod (const (encOut := encUnary) i))
  have old := inl_added_poly enc enc
  exact cons' (old.prod (slot 1)) (cons' (old.prod (slot 2))
    (cons' ((slot 0).prod (slot 1)) (cons' ((slot 0).prod (slot 2)) (const []))))

theorem regularize_poly [DecidableEq V] :
    ComputableInPolyTime regularize (encGraph enc) (encInstance (encVertexOut enc)) := by
  have priorRows := (oldRows_poly enc enc).comp (fst (encRows enc) (encEdges enc))
  have priorEdges := (oldEdges_poly enc enc).comp (snd (encRows enc) (encEdges enc))
  have addedRows := (ComputableInPolyTime.map (singleRow_poly enc)).comp (singletons_poly enc)
  have addedEdges := flatMapWithInput (f := fun (_ : Instance V) v => localEdges (singleCell v))
    (singletons_poly enc) ((singleEdges_poly enc).comp (snd (encGraph enc) enc))
  have result := (listAppend' priorRows addedRows).prod (listAppend' priorEdges addedEdges)
  apply result.of_enc_eq
  intro g
  rw [regularize,edges,List.flatMap_map]
  rfl

end

abbrev RegularInput := Padding.Lift Offer
abbrev RegularOutput := Added RegularInput RegularInput
abbrev encRegular := encAdded encPaddedOffer encPaddedOffer

local instance : DecidableEq RegularInput := encPaddedOffer.injective.decidableEq

def regularDecision : Set (Instance RegularOutput) := {g | Regular g ∧ HasTransversal g}

def reduceRegular (f : CNF Nat) : Instance RegularOutput := regularize (reduceSquares f)

theorem reduceRegular_poly : ComputableInPolyTime reduceRegular encCNF (encInstance encRegular) :=
  (regularize_poly encPaddedOffer).comp reduceSquares_poly

theorem reduceRegular_shape (f : CNF Nat) : Regular (reduceRegular f) :=
  regularize_shape _ (reduceSquares_shape f)

theorem reduceRegular_exact (f : CNF Nat) : f ∈ ThreeSATThree ↔ reduceRegular f ∈ regularDecision := by
  have original := (reduceSquares_exact f).trans (and_iff_right (reduceSquares_shape f))
  change f ∈ ThreeSATThree ↔ Regular (reduceRegular f) ∧ HasTransversal (reduceRegular f)
  rw [and_iff_right (reduceRegular_shape f),reduceRegular,regularize_exact]
  exact original

theorem regularDecision_hard : NPHard (encInstance encRegular) regularDecision :=
  ThreeSATThree_npHard.trans ⟨reduceRegular,reduceRegular_poly,reduceRegular_exact⟩

theorem threeIsolates_completed :
    (regularize (([[0,1,2]],[]) : Instance Nat)).1.length = 4 ∧
    (regularize (([[0,1,2]],[]) : Instance Nat)).2.length = 12 := by decide

end CanonicalResidual.ConflictTransversal.Squares

#print axioms CanonicalResidual.ConflictTransversal.Squares.reduceRegular_poly
#print axioms CanonicalResidual.ConflictTransversal.Squares.reduceRegular_shape
#print axioms CanonicalResidual.ConflictTransversal.Squares.reduceRegular_exact
#print axioms CanonicalResidual.ConflictTransversal.Squares.regularDecision_hard
