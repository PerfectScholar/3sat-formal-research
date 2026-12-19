import ResidualAffineBinaryAbsorption

namespace CanonicalResidual.AffineBinaryAbsorption

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open AffineAbsorption (State)

private abbrev G := XORSAT.encoding
private abbrev R := BatchBinary.encRow
private abbrev N := encList encNat
private abbrev S := encPair G encCNF
private abbrev O := encOption encBool

private theorem binary_poly : ComputableInPolyTime binary R encBool := by
  exact unary_le' (length_list BatchBinary.encLit) (const 2)

private theorem frame_poly : ComputableInPolyTime frame S S :=
  (fst G encCNF).prod ((filter binary_poly).comp (snd G encCNF))

set_option maxHeartbeats 1200000 in
theorem solveBinary_poly : ComputableInPolyTime solveBinary S O := by
  let x := fst S G
  have fit : ComputableInPolyTime (fun s : State => s.2.all binary) S encBool :=
    allWithInput (test := fun (_ : State) r => binary r) (snd G encCNF)
      (binary_poly.comp (snd S R))
  have names : ComputableInPolyTime (fun s : State => AffineAbsorption.hidden (s,[])) S N :=
    AffineAbsorption.hidden_poly.comp (id'.prod (const []))
  have recover := AffineWidthTwo.replace_poly.comp
    (AffineRows.project_poly.comp ((fst G encCNF).prod names))
  have compile : ComputableInPolyTime (fun p : State × XORSAT.System => p.1.2 ++ AffineWidthTwo.asCNF p.2)
      (encPair S G) encCNF :=
    listAppend' x.snd' (Cofactor.AffineHorn.asCNF_poly.comp (snd S G))
  let answer := optionMapWithInput
    (f := fun (s : State) g => TwoSAT.solve (s.2 ++ AffineWidthTwo.asCNF g))
    recover (TwoSAT.computableInPolyTime_solve.comp compile)
  exact fit.ite answer (const none)

private theorem counter_poly : ComputableInPolyTime (fun p : State × Clause Nat => counter p.1 p.2)
    (encPair S R) S := by
  let s := fst S R
  exact (listAppend' (AffineClauseVolume.deny_poly.comp (snd S R)) s.fst').prod s.snd'

set_option maxHeartbeats 1200000 in
theorem proves_poly : ComputableInPolyTime (fun p : State × Clause Nat => proves p.1 p.2)
    (encPair S R) encBool := by
  exact decide_eq' (solveBinary_poly.comp counter_poly) (const (encOut := O) (some false))

set_option maxHeartbeats 1200000 in
theorem prune_poly : ComputableInPolyTime prune S S := by
  let P := encPair S encCNF
  have useFrame : ComputableInPolyTime (fun p : (State × CNF Nat) × Clause Nat => (p.1.1,p.2))
      (encPair P R) (encPair S R) := (fst P R).fst'.prod (snd P R)
  have test : ComputableInPolyTime (fun p : (State × CNF Nat) × Clause Nat => keep p.1.1 p.2)
      (encPair P R) encBool :=
    (binary_poly.comp (snd P R)).ite (const true) (bool_not.comp (proves_poly.comp useFrame))
  have run : ComputableInPolyTime (fun p : State × CNF Nat => (p.1.1,p.2.filter (keep p.1))) P S :=
    (fst S encCNF).fst'.prod (filterWithInput
      (test := fun (p : State × CNF Nat) r => keep p.1 r) (snd S encCNF) test)
  exact run.comp (frame_poly.prod (snd G encCNF))

theorem decideCNF_poly : ComputableInPolyTime decideCNF encCNF O :=
  solveBinary_poly.comp (prune_poly.comp (AffineAbsorption.reduce_poly.comp (id'.prod (const []))))

end CanonicalResidual.AffineBinaryAbsorption
