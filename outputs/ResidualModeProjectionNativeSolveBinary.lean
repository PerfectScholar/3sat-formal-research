import ResidualModeProjectionNativeBinary

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxRecDepth 19500
set_option maxHeartbeats 1750000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev M := encFinEnum Mode
private abbrev MM := encPair M M
private abbrev NN := encPair N N
private abbrev Ch := encPair B B
private abbrev CC := encPair Ch Ch
private abbrev R := encList CC
private abbrev P := encSum B B
private abbrev L := encPair P B
private abbrev Cl := encList L
private abbrev F := encList Cl
private abbrev Atom := encPair N B
private abbrev LabelLit := encPair Atom B
private abbrev LabelCl := encList LabelLit
private abbrev LabelF := encList LabelCl
private abbrev I := encPair (encList N) (encList (encPair NN R))
private abbrev W := encList (encPair N M)

private theorem local_rows_poly :
    ComputableInPolyTime (fun p : Relation × (Mode × Mode) => localRows p.1 p.2.1 p.2.2)
      (encPair R MM) F := by
  let data := encPair R MM
  let option := encPair data Cl
  let assigned := encPair option CC
  let a := fst assigned L
  let x := a.fst'.fst'.snd'
  let y := a.snd'
  let l := snd assigned L
  have lit : ComputableInPolyTime (fun p : ((Mode × Mode) × (Choice × Choice)) × Literal Port =>
      p.2.eval (pack (encode p.1.1.1 p.1.2.1) (encode p.1.1.2 p.1.2.2)))
        (encPair (encPair MM CC) L) B := .of_finite _
  let test := lit.comp ((x.prod y).prod l)
  let one := anyWithInput (test := fun (a : ((Relation × (Mode × Mode)) × Clause Port) × (Choice × Choice)) (l : Literal Port) =>
    l.eval (pack (encode a.1.1.2.1 a.2.1) (encode a.1.1.2.2 a.2.2))) (fst option CC).snd' test
  let support := allWithInput (test := fun (p : (Relation × (Mode × Mode)) × Clause Port) (a : Choice × Choice) =>
    p.2.eval (pack (encode p.1.2.1 a.1) (encode p.1.2.2 a.2))) (fst data Cl).fst' one
  exact filterWithInput (test := fun (p : Relation × (Mode × Mode)) c => p.1.all fun a =>
    c.eval (pack (encode p.2.1 a.1) (encode p.2.2 a.2))) (const (encOut := F) (BinaryCoreSummary.catalog ports)) support

private def isLeft : Port → Bool
  | .inl _ => true
  | .inr _ => false

private def portBit : Port → Bool := Sum.elim id id

private theorem labels_poly :
    ComputableInPolyTime (fun p : (Nat × Nat) × Port => labels p.1.1 p.1.2 p.2) (encPair NN P) Atom := by
  have side : ComputableInPolyTime isLeft P B := .of_finite _
  have lane : ComputableInPolyTime portBit P B := .of_finite _
  let ids := fst NN P
  let port := snd NN P
  let out := ((side.comp port).ite ids.fst' ids.snd').prod (lane.comp port)
  apply out.of_enc_eq
  rintro ⟨⟨i,j⟩,a⟩
  cases a <;> rfl

attribute [local irreducible] labels localRows relation reading in
private theorem rows_at_poly :
    ComputableInPolyTime (fun p : (SquareInput × Reading) × (Nat × Nat) =>
      (localRows (relation p.1.1 p.2.1 p.2.2) (reading p.1.2 p.2.1) (reading p.1.2 p.2.2)).relabel
        (labels p.2.1 p.2.2))
      (encPair (encPair I W) NN) LabelF := by
  let input := encPair I W
  let outer := encPair input NN
  let d := fst input NN
  let ids := snd input NN
  let relations := relation_poly.comp (d.fst'.prod ids)
  let left := lookup_reading_poly.comp (d.snd'.prod ids.fst')
  let right := lookup_reading_poly.comp (d.snd'.prod ids.snd')
  let localTable := local_rows_poly.comp (relations.prod (left.prod right))
  let frame := encPair outer Cl
  let body := fst frame L
  let entry := snd frame L
  let name := labels_poly.comp (body.fst'.snd'.prod entry.fst')
  let lit := name.prod entry.snd'
  let row := mapWithInput (f := fun (p : ((SquareInput × Reading) × (Nat × Nat)) × Clause Port) (l : Literal Port) =>
    (labels p.1.2.1 p.1.2.2 l.1,l.2)) (snd outer Cl) lit
  exact mapWithInput (f := fun (p : (SquareInput × Reading) × (Nat × Nat)) c =>
    c.relabel (labels p.2.1 p.2.2)) localTable row

attribute [local irreducible] localRows relation reading in
private theorem paired_rows_poly :
    ComputableInPolyTime (fun p : SquareInput × Reading => pairedRows p.1 p.2) (encPair I W) LabelF := by
  let d := encPair I W
  let outer := encPair d N
  let src := fst outer N
  let j := snd outer N
  let each := rows_at_poly.comp (src.fst'.prod (src.snd'.prod j))
  let row := flatMapWithInput (f := fun (p : (SquareInput × Reading) × Nat) j =>
    (localRows (relation p.1.1 p.2 j) (reading p.1.2 p.2) (reading p.1.2 j)).relabel (labels p.2 j))
    (fst d N).fst'.fst' each
  exact flatMapWithInput (f := fun (p : SquareInput × Reading) i => p.1.1.flatMap fun j =>
    (localRows (relation p.1 i j) (reading p.2 i) (reading p.2 j)).relabel (labels i j))
    (fst I W).fst' row

private theorem tag_poly : ComputableInPolyTime tag Atom N := by
  have n : ComputableInPolyTime Bool.toNat B N := .of_finite _
  let i := fst N B
  apply (binary_add' (binary_add' i i) (n.comp (snd N B))).of_enc_eq
  intro a
  change N (2*a.1+a.2.toNat) = N (a.1+a.1+a.2.toNat)
  rw [two_mul]

theorem numbered_poly :
    ComputableInPolyTime (fun p : SquareInput × Reading => numbered p.1 p.2) (encPair I W) encCNF :=
  (CNF.computableInPolyTime_relabel tag_poly).comp paired_rows_poly

theorem solve_squared_poly : ComputableInPolyTime solveSquareInput I (encOption B) :=
  optionMapWithInput (f := fun (s : SquareInput) w => TwoSAT.solve (numbered s w))
    recognize_poly (TwoSAT.computableInPolyTime_solve.comp numbered_poly)

#print axioms numbered_poly
#print axioms solve_squared_poly

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed
