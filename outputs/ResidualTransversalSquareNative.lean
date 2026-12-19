import ResidualTransversalSquarePadding
import ResidualUniqueAutarky

/-! A native bit-polynomial reduction to disjoint four-cycle conflicts and isolated choices. -/
namespace CanonicalResidual.ConflictTransversal.Squares

open CanonicalResidual.ConflictTransversal
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev encSign := BatchBinary.encLit
private abbrev encSlot := encPair encSign (encOption encVertex)
private abbrev encFree := encPair encSign encBool
abbrev encOffer : Offer ↪ List Bool := encSum encSlot encFree
private abbrev encSite := encPair encVertex encSign
private abbrev encCell := encPair (encList encOffer) (encList encOffer)
private abbrev encGraphEdge := encPair encOffer encOffer
private abbrev encKeyInput := encPair encCNF encSign

private theorem slot_poly : ComputableInPolyTime (fun p : Sign × Option Vertex => atSlot p.1 p.2) encSlot encOffer :=
  sumInl encSlot encFree

private theorem isolated_poly : ComputableInPolyTime (fun p : Sign × Bool => isolated p.1 p.2) encFree encOffer :=
  sumInr encSlot encFree

private theorem original_poly : ComputableInPolyTime (fun p : CNF Nat × Vertex => original p.1 p.2)
    (encPair encCNF encVertex) encOffer := by
  let v := snd encCNF encVertex
  have row := listGetDWithInput (fst encCNF encVertex) v.fst' ([] : Clause Nat)
  have literal := listGetDWithInput row v.snd' ((0,false) : Sign)
  have index := (optionSome encVertex).comp v
  apply (slot_poly.comp (literal.prod index)).of_enc_eq
  rintro ⟨f,⟨i,j⟩⟩
  change encOffer (original f (i,j)) = encOffer (atSlot ((f[i]?.getD [])[j]?.getD (0,false)) (some (i,j)))
  cases h : f[i]? <;> simp [original,actual,h]

private theorem signedSites_poly : ComputableInPolyTime (fun p : CNF Nat × Sign => signedSites p.1 p.2)
    encKeyInput (encList encSite) := by
  let query := fst encKeyInput encSite
  let item := snd encKeyInput encSite
  have entries := computableInPolyTime_sites.comp (fst encCNF encSign)
  have byName := filterWithInput (test := fun p s => s.2.1 == p.2.1) entries
    (beq item.snd'.fst' query.snd'.fst')
  exact filterWithInput (test := fun p s => s.2.2 == p.2.2) byName
    (beq item.snd'.snd' query.snd'.snd')

private theorem mixed_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => mixed p.1 p.2)
    (encPair encCNF encNat) encBool := by
  have sidePresent (b : Bool) : ComputableInPolyTime (fun p : CNF Nat × Nat => !(signedSites p.1 (p.2,b)).isEmpty)
      (encPair encCNF encNat) encBool := by
    have query := (fst encCNF encNat).prod ((snd encCNF encNat).prod (const (encOut := encBool) b))
    exact bool_not.comp ((listIsEmpty' encSite).comp (signedSites_poly.comp query))
  exact bool_and' (sidePresent true) (sidePresent false)

private theorem active_poly : ComputableInPolyTime active encCNF (encList encNat) :=
  filterWithInput (test := mixed)
    ((AutarkyProfile.dedup_poly encNat).comp (CNF.computableInPolyTime_vars encNat)) mixed_poly

private theorem spare_poly : ComputableInPolyTime (fun p : CNF Nat × Sign => needsSpare p.1 p.2) encKeyInput encBool :=
  decide_eq' ((length_list encSite).comp signedSites_poly) (const 1)

private theorem side_poly : ComputableInPolyTime (fun p : CNF Nat × Sign => side p.1 p.2) encKeyInput (encList encOffer) := by
  let key := (fst encKeyInput encSite).snd'
  let pos := (snd encKeyInput encSite).fst'
  have compiled := slot_poly.comp (key.prod ((optionSome encVertex).comp pos))
  have build : ComputableInPolyTime (fun p : (CNF Nat × Sign) × Site => atSlot p.1.2 (some p.2.1))
      (encPair encKeyInput encSite) encOffer := compiled.of_enc_eq (fun _ => rfl)
  have used := mapWithInput (f := fun (p : CNF Nat × Sign) (s : Site) => atSlot p.2 (some s.1)) signedSites_poly build
  have vacant := slot_poly.comp ((snd encCNF encSign).prod (const (encOut := encOption encVertex) none))
  exact listAppend' used (spare_poly.ite (cons' vacant (const [])) (const []))

private theorem auxKeys_poly : ComputableInPolyTime auxKeys encCNF (encList encSign) := by
  let name := snd encCNF encNat
  have mark (b : Bool) : ComputableInPolyTime (fun p : CNF Nat × Nat => (p.2,b)) (encPair encCNF encNat) encSign :=
    name.prod (const b)
  have keys := flatMapWithInput (f := fun (_ : CNF Nat) v => [(v,true),(v,false)]) active_poly
    (cons' (mark true) (cons' (mark false) (const [])))
  exact filterWithInput (test := needsSpare) keys spare_poly

private theorem auxBlock_poly : ComputableInPolyTime auxBlock encSign (encList encOffer) := by
  have bare := slot_poly.comp ((id' (encIn := encSign)).prod (const (encOut := encOption encVertex) none))
  have free (b : Bool) := isolated_poly.comp ((id' (encIn := encSign)).prod (const (encOut := encBool) b))
  exact cons' bare (cons' (free false) (cons' (free true) (const [])))

private theorem filledBlocks_poly : ComputableInPolyTime filledBlocks encCNF (encList (encList encOffer)) := by
  let row := encList encVertex
  let pair := encPair encCNF row
  have compiled := original_poly.comp ((fst pair encVertex).fst'.prod (snd pair encVertex))
  have read : ComputableInPolyTime (fun p : (CNF Nat × List Vertex) × Vertex => original p.1.1 p.2)
      (encPair pair encVertex) encOffer := compiled.of_enc_eq (fun _ => rfl)
  have withRow : ComputableInPolyTime (fun p : CNF Nat × List Vertex => p.2.map (original p.1))
      pair (encList encOffer) :=
    mapWithInput (f := fun (p : CNF Nat × List Vertex) v => original p.1 v) (snd encCNF row) read
  have provided := mapWithInput (f := fun f B => B.map (original f)) computableInPolyTime_blocks withRow
  exact listAppend' provided ((ComputableInPolyTime.map auxBlock_poly).comp auxKeys_poly)

private theorem cells_poly : ComputableInPolyTime cells encCNF (encList encCell) := by
  have flank (b : Bool) : ComputableInPolyTime (fun p : CNF Nat × Nat => side p.1 (p.2,b))
      (encPair encCNF encNat) (encList encOffer) :=
    side_poly.comp ((fst encCNF encNat).prod ((snd encCNF encNat).prod (const (encOut := encBool) b)))
  exact mapWithInput (f := fun f v => (side f (v,true),side f (v,false))) active_poly
    ((flank true).prod (flank false))

private theorem localEdges_poly : ComputableInPolyTime (localEdges (V := Offer)) encCell (encList encGraphEdge) := by
  let arg := encPair encCell encOffer
  have row := mapWithInput (f := fun p v => (p.2,v)) (fst encCell encOffer).snd'
    ((fst arg encOffer).snd'.prod (snd arg encOffer))
  exact flatMapWithInput (f := fun c u => c.2.map (fun v => (u,v))) (fst (encList encOffer) (encList encOffer)) row

theorem completeGraph_poly : ComputableInPolyTime completeGraph encCNF (encInstance encOffer) := by
  have build := flatMapWithInput (f := fun (_ : CNF Nat) c => localEdges c) cells_poly
    (localEdges_poly.comp (snd encCNF encCell))
  exact filledBlocks_poly.prod build

abbrev encPaddedOffer := Padding.encLiftWith encOffer

def squareDecision : Set (Instance (Padding.Lift Offer)) := {g | ExactSquares g ∧ HasTransversal g}

def reduceSquares (f : CNF Nat) : Instance (Padding.Lift Offer) :=
  Padding.padWith Padding.movedEdges (completeGraph (checkedSource f))

theorem reduceSquares_poly : ComputableInPolyTime reduceSquares encCNF (encInstance encPaddedOffer) :=
  (Padding.padWith_poly_of_encoding encOffer Padding.movedEdges).comp (completeGraph_poly.comp checkedSource_poly)

theorem reduceSquares_shape (f : CNF Nat) : ExactSquares (reduceSquares f) := by
  obtain ⟨width,cap⟩ := checkedSource_limits f
  exact pad_exactSquares _ (complete_width _ width) (complete_partition _) (complete_endpoints _) (complete_squares _ cap)

theorem reduceSquares_exact (f : CNF Nat) : f ∈ ThreeSATThree ↔ reduceSquares f ∈ squareDecision := by
  change f ∈ ThreeSATThree ↔ ExactSquares (reduceSquares f) ∧ HasTransversal (reduceSquares f)
  rw [and_iff_right (reduceSquares_shape f)]
  exact (checkedSource_exact f).trans ((complete_sat _).symm.trans
    (Padding.padWith_exact _ _ Padding.moved_rejects Padding.moved_model).symm)

theorem squareDecision_hard : NPHard (encInstance encPaddedOffer) squareDecision :=
  ThreeSATThree_npHard.trans ⟨reduceSquares,reduceSquares_poly,reduceSquares_exact⟩

end CanonicalResidual.ConflictTransversal.Squares

#print axioms CanonicalResidual.ConflictTransversal.Squares.reduceSquares_poly
#print axioms CanonicalResidual.ConflictTransversal.Squares.reduceSquares_shape
#print axioms CanonicalResidual.ConflictTransversal.Squares.reduceSquares_exact
#print axioms CanonicalResidual.ConflictTransversal.Squares.squareDecision_hard
