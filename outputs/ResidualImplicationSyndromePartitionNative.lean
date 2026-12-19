import ResidualImplicationSyndromePartitionSolve

namespace CanonicalResidual.ImplicationSyndrome.SharedFrame.Partition

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin.AffineClauseVolume (Query)
open CanonicalResidual.PhaseJoin.AffineRows (encEqn)
open CanonicalResidual.ConflictTransversal (encVertex)

set_option maxHeartbeats 3550000
set_option maxRecDepth 15500
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev G := XORSAT.encoding
private abbrev S := encPair G C
private abbrev Ss := encList S
private abbrev O := encOption B
private abbrev Os := encList O
private abbrev F := Cover.encFamily
private abbrev Cell := encPair (encPair U (encOption U)) (encList (encList (encSum N encVertex)))

private theorem atoms_poly : ComputableInPolyTime atoms S Ss := by
  let fromAffine := (cons' (id' (encIn := encEqn)) (const (encOut := G) [])).prod
    (const (encOut := C) [])
  let fromClause := (const (encOut := G) []).prod
    (cons' (id' (encIn := R)) (const (encOut := C) []))
  exact listAppend' ((map fromAffine).comp (fst G C)) ((map fromClause).comp (snd G C))

private theorem tag_poly : ComputableInPolyTime tag (encPair S U) Cell := by
  let used := ((map (sumInl N encVertex)).comp SharedFrame.names_poly).comp (fst S U)
  exact ((snd S U).prod (const (encOut := encOption U) none)).prod (cons' used (const []))

private theorem groups_poly : ComputableInPolyTime groups Ss (encList F) :=
  Cover.components_poly.comp ((map tag_poly).comp (zipIdx S))

private theorem read_poly : ComputableInPolyTime (fun p : List Query × Cover.Cell => read p.1 p.2)
    (encPair Ss Cell) S :=
  listGetDWithInput (fst Ss Cell) (snd Ss Cell).fst'.fst' ([],[])

private theorem rows_poly : ComputableInPolyTime (fun p : List Query × Cover.Family => rows p.1 p.2)
    (encPair Ss F) Ss :=
  mapWithInput (f := fun (p : List Query × Cover.Family) c => read p.1 c) (snd Ss F)
    (read_poly.comp ((fst (encPair Ss F) Cell).fst'.prod (snd (encPair Ss F) Cell)))

private theorem pack_poly : ComputableInPolyTime pack Ss S := by
  let left := flatMapWithInput (f := fun (_ : List Query) q => q.1) id' (snd Ss S).fst'
  let right := flatMapWithInput (f := fun (_ : List Query) q => q.2) id' (snd Ss S).snd'
  exact left.prod right

theorem layout_poly : ComputableInPolyTime layout S Ss := by
  let exec := pack_poly.comp rows_poly
  let split := mapWithInput (f := fun xs g => pack (rows xs g)) groups_poly exec
  exact split.comp atoms_poly

private theorem meet_poly : ComputableInPolyTime meet Os O := by
  let no := contains (id' (encIn := Os)) (const (encOut := O) (some false))
  let pending := contains (id' (encIn := Os)) (const (encOut := O) none)
  exact no.ite' (const (some false)) (pending.ite' (const none) (const (some true)))

theorem decideParts_poly (k : Nat) : ComputableInPolyTime (decideParts k) Ss O :=
  meet_poly.comp (map (SharedFrame.solveRank_poly k))

private theorem width_poly : ComputableInPolyTime
    (fun q : Query => q.2.all AffineBinaryAbsorption.binary) S B := by
  have each : ComputableInPolyTime (fun p : Query × Clause Nat => AffineBinaryAbsorption.binary p.2)
      (encPair S R) B :=
    unary_le' ((length_list BatchBinary.encLit).comp (snd S R)) (const (encOut := U) 2)
  exact allWithInput (test := fun (_ : Query) r => AffineBinaryAbsorption.binary r) (snd G C) each

theorem run_poly (k : Nat) : ComputableInPolyTime (run k) S O :=
  width_poly.ite'
    ((decideParts_poly k).comp (layout_poly.comp BinaryFrameMonomials.SharedProjection.trim_poly))
    (const none)

theorem solve_poly (k : Nat) : ComputableInPolyTime (solve k) S O := by
  refine (optionElimWithInput (body := fun (_ : Query) b => some b)
    (run_poly k) (SharedFrame.solveRank_poly k) ((optionSome B).comp (snd S B))).of_enc_eq ?_
  intro q
  unfold solve
  cases run k q <;> rfl

theorem decideCNF_poly (k : Nat) : ComputableInPolyTime (decideCNF k) C O := by
  let prepared := AffineAbsorption.reduce_poly.comp (id'.prod (const (encOut := Ns) []))
  let fresh := (solve_poly k).comp prepared
  refine (optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    fresh (BinaryFrameMonomials.decideCNF_poly k) ((optionSome B).comp (snd C B))).of_enc_eq ?_
  intro f
  unfold decideCNF
  simp only [Function.comp_apply]
  cases solve k (AffineAbsorption.reduce (f,[])) <;> rfl

end CanonicalResidual.ImplicationSyndrome.SharedFrame.Partition
