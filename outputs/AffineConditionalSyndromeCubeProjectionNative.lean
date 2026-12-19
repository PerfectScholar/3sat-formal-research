import AffineConditionalSyndromeCubeProjection

namespace BooleanWitnessAlgebra.Conditional.Syndrome.CubeProjection

open Cslib Cslib.Logic.PL Cslib.Complexity CanonicalResidual
open Turing.MultiTapeTM ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev S := encList N
private abbrev E := encPair N (encPair N N)
private abbrev C := encCNF
private abbrev P := encPair E C
private abbrev X := encPair B (encPair B B)

theorem names_poly : ComputableInPolyTime names E S := by
  let tail := snd N (encPair N N)
  exact cons' (fst N (encPair N N)) (cons' tail.fst' (cons' tail.snd' (const [])))

private theorem local_poly :
    ComputableInPolyTime (fun p : Ends × CNF Nat => TwoTerminal.localRows p.2 (names p.1)) P C :=
  TwoTerminal.localRows_poly.comp ((snd E C).prod (names_poly.comp (fst E C)))

private theorem outside_poly :
    ComputableInPolyTime (fun p : Ends × CNF Nat => TwoTerminal.outsideRows p.2 (names p.1)) P C :=
  TwoTerminal.outsideRows_poly.comp ((snd E C).prod (names_poly.comp (fst E C)))

private theorem inside_poly :
    ComputableInPolyTime (fun p : Ends × Clause Nat => inside p.1 p.2) (encPair E R) R := by
  let A := encPair E R
  let localNames := names_poly.comp (fst A L).fst'
  exact filterWithInput (snd E R) (contains localNames (snd A L).fst')

theorem exterior_poly :
    ComputableInPolyTime (fun p : Ends × Clause Nat => exterior p.1 p.2) (encPair E R) R := by
  let A := encPair E R
  let localNames := names_poly.comp (fst A L).fst'
  exact filterWithInput (snd E R) (bool_not.comp (contains localNames (snd A L).fst'))

private theorem read_poly :
    ComputableInPolyTime (fun p : (Ends × CubeCost.Point) × Nat => read p.1.1 p.1.2 (fun _ => false) p.2)
      (encPair (encPair E X) N) B := by
  let ends := (fst (encPair E X) N).fst'
  let point := (fst (encPair E X) N).snd'
  let v := snd (encPair E X) N
  have result := (decide_eq' v ends.fst').ite point.fst'
    ((decide_eq' v ends.snd'.fst').ite point.snd'.fst'
      ((decide_eq' v ends.snd'.snd').ite point.snd'.snd' (const false)))
  apply result.of_enc_eq
  intro q
  simp [read]

theorem rejects_poly :
    ComputableInPolyTime (fun p : (Ends × CubeCost.Point) × Clause Nat => rejects p.1.1 p.1.2 p.2)
      (encPair (encPair E X) R) B := by
  let K := encPair (encPair E X) R
  have row : ComputableInPolyTime (fun p : (Ends × CubeCost.Point) × Clause Nat =>
      inside p.1.1 p.2) K R :=
    inside_poly.comp ((fst (encPair E X) R).fst'.prod (snd (encPair E X) R))
  let withLit := snd K L
  let status := read_poly.comp ((fst K L).fst'.prod withLit.fst')
  have matching : ComputableInPolyTime
      (fun p : ((Ends × CubeCost.Point) × Clause Nat) × Literal Nat =>
        read p.1.1.1 p.1.1.2 (fun _ => false) p.2.1 == p.2.2) (encPair K L) B :=
    beq status withLit.snd'
  have computes : ComputableInPolyTime (fun p : (Ends × CubeCost.Point) × Clause Nat =>
      (inside p.1.1 p.2).any (fun l => read p.1.1 p.1.2 (fun _ => false) l.1 == l.2)) K B :=
    anyWithInput (encA := L) (test := fun (p : (Ends × CubeCost.Point) × Clause Nat) (l : Literal Nat) =>
      read p.1.1 p.1.2 (fun _ => false) l.1 == l.2) row matching
  apply (bool_not.comp computes).of_enc_eq
  intro p
  have precise : ((inside p.1.1 p.2).any (fun l => read p.1.1 p.1.2 (fun _ => false) l.1 == l.2)) =
      (inside p.1.1 p.2).eval (read p.1.1 p.1.2 (fun _ => false)) := by
    exact Bool.eq_iff_iff.mpr (by simp only [List.any_eq_true,Clause.eval_eq_true_iff,beq_iff_eq])
  simp only [Function.comp_apply,precise,rejects]

theorem palette_poly : ComputableInPolyTime (fun p : Ends × CNF Nat => palette p.1 p.2) P R := by
  have each := exterior_poly.comp ((fst P R).fst'.prod (snd P R))
  exact (AutarkyProfile.dedup_poly L).comp
    (flatMapWithInput (f := fun (p : Ends × CNF Nat) r => exterior p.1 r) local_poly each)

private theorem subset_poly :
    ComputableInPolyTime (fun p : Clause Nat × Clause Nat => p.1.all p.2.contains) (encPair R R) B :=
  allWithInput (fst R R) (contains (fst (encPair R R) L).snd' (snd (encPair R R) L))

theorem admits_poly :
    ComputableInPolyTime (fun p : (Ends × CNF Nat) × Clause Nat => admits p.1.1 p.1.2 p.2)
      (encPair P R) B := by
  let G := encPair P R
  let Q := encPair G X
  let caller := fst Q R
  let row := snd Q R
  let ends := caller.fst'.fst'.fst'
  let guard := caller.fst'.snd'
  let point := caller.snd'
  let tested := rejects_poly.comp ((ends.prod point).prod row)
  let extRow := exterior_poly.comp (ends.prod row)
  let kept := subset_poly.comp (extRow.prod guard)
  have found := anyWithInput
    (test := fun (p : ((Ends × CNF Nat) × Clause Nat) × CubeCost.Point) r =>
      (exterior p.1.1.1 r).all p.1.2.contains && rejects p.1.1.1 p.2 r)
    (local_poly.comp (fst G X).fst') (bool_and' kept tested)
  exact allWithInput (const (encOut := encList X) points) found

private theorem candidates_poly (k : Nat) :
    ComputableInPolyTime (fun xs : Clause Nat => xs.listsUpTo k) R C := by
  induction k with
  | zero => exact const [[]]
  | succ k ih =>
    let T := encPair R L
    have prepend : ComputableInPolyTime (fun q : Clause Nat × Literal Nat =>
        (q.1.listsUpTo k).map (q.2 :: ·)) T C :=
      mapWithInput (f := fun (q : Clause Nat × Literal Nat) r => q.2 :: r)
        (ih.comp (fst R L)) (cons' (fst T R).snd' (snd T R))
    exact cons' (const []) (flatMapWithInput (f := fun (xs : Clause Nat) l =>
      (xs.listsUpTo k).map (l :: ·)) id' prepend)

theorem guards_poly : ComputableInPolyTime (fun p : Ends × CNF Nat => guards p.1 p.2) P C :=
  filterWithInput (test := fun (p : Ends × CNF Nat) g => admits p.1 p.2 g)
    ((candidates_poly 6).comp palette_poly) admits_poly

theorem project_poly : ComputableInPolyTime (fun p : Ends × CNF Nat => project p.1 p.2) P C :=
  listAppend' outside_poly guards_poly

theorem fastProject_poly : ComputableInPolyTime (fun p : Ends × CNF Nat => fastProject p.1 p.2) P C :=
  (admits_poly.comp (id'.prod palette_poly)).ite project_poly outside_poly

end BooleanWitnessAlgebra.Conditional.Syndrome.CubeProjection
