import ResidualTernaryAffineHomogeneousHullPair

/-! The compiler and the shared consequence query run in polynomial bit time. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin.AffineRows (encEqn encSystem)

private abbrev B := encBool
private abbrev N := encNat
private abbrev U := encUnary
private abbrev NS := encList N
private abbrev E := encSystem
private abbrev ES := encList E
private abbrev A := encEqn
private abbrev L := BatchBinary.encLit
private abbrev C := BatchBinary.encRow
private abbrev Q := encPair E (encPair C C)

private theorem visible_poly : ComputableInPolyTime visible N N := binary_mul' (const 2) id'

private theorem marker_poly : ComputableInPolyTime marker U N :=
  binary_add' (binary_mul' (const 4) unary_to_binary) (const 3)

private theorem copy_poly : ComputableInPolyTime (fun p : Nat × Nat => copy p.1 p.2) (encPair U N) N :=
  binary_add' (binary_mul' (const 4) (binary_pair' (unary_to_binary.comp (fst U N)) (snd U N))) (const 1)

private theorem makeEq_poly (pol : Bool) : ComputableInPolyTime (fun ns : Names => AffineEquation.mk ns pol) NS A := by
  fun_prop

theorem liftRow_poly : ComputableInPolyTime liftRow A A := by
  let names := encAffineEquation_vars_polyTime N (id' (encIn := A))
  let rhs := encAffineEquation_rhs_polyTime N (id' (encIn := A))
  exact encAffineEquation_mk_polyTime N ((map visible_poly).comp names) rhs

private theorem homogeneous_poly : ComputableInPolyTime
    (fun p : Nat × Eqn => homogeneous p.1 p.2) (encPair U A) A := by
  let input := encPair U A
  let names := encAffineEquation_vars_polyTime N (snd U A)
  let rhs := encAffineEquation_rhs_polyTime N (snd U A)
  let vars := mapWithInput (f := fun (p : Nat × Eqn) v => copy p.1 v) names
    (copy_poly.comp ((fst input N).fst'.prod (snd input N)))
  exact (makeEq_poly false).comp (rhs.ite (cons' (marker_poly.comp (fst U A)) vars) vars)

private theorem indices_poly : ComputableInPolyTime indices ES (encList U) :=
  ComputableInPolyTime.range.comp (length_list E)

private theorem odd_poly : ComputableInPolyTime oddRow ES A :=
  (makeEq_poly true).comp ((map marker_poly).comp indices_poly)

private theorem wire_poly :
    ComputableInPolyTime (fun p : Systems × Nat => wire p.1 p.2) (encPair ES N) A := by
  let input := encPair ES N
  let indices := indices_poly.comp (fst ES N)
  let body := mapWithInput (f := fun (p : Systems × Nat) i => copy i p.2) indices
    (copy_poly.comp ((snd input U).prod (fst input U).snd'))
  exact (makeEq_poly false).comp (cons' (visible_poly.comp (snd ES N)) body)

private theorem homogenize_poly :
    ComputableInPolyTime (fun p : Equations × Nat => p.1.map (homogeneous p.2))
      (encPair E U) E := by
  let input := encPair E U
  exact mapWithInput (f := fun (p : Equations × Nat) e => homogeneous p.2 e) (fst E U)
    (homogeneous_poly.comp ((fst input A).snd'.prod (snd input A)))

set_option maxHeartbeats 700000 in
theorem packLive_poly : ComputableInPolyTime
    (fun p : Names × Systems => packLive p.1 p.2) (encPair NS ES) E := by
  let head := odd_poly.comp (snd NS ES)
  let wire := mapWithInput (f := fun (p : Names × Systems) v => wire p.2 v) (fst NS ES)
    (wire_poly.comp ((fst (encPair NS ES) N).snd'.prod (snd (encPair NS ES) N)))
  let copies := flatMapWithInput (f := fun (_ : Systems) (p : Equations × Nat) =>
    p.1.map (homogeneous p.2)) (zipIdx E) (homogenize_poly.comp (snd ES (encPair E U)))
  exact cons' head (listAppend' wire (copies.comp (snd NS ES)))

theorem liveSystems_poly : ComputableInPolyTime liveSystems ES ES :=
  filter XORSAT.computableInPolyTime_solve

set_option maxHeartbeats 900000 in
theorem pack_poly : ComputableInPolyTime (fun p : Names × Systems => pack p.1 p.2) (encPair NS ES) E := by
  let keep := liveSystems_poly.comp' (encMid := ES) (snd NS ES)
  let code := packLive_poly.comp' (encMid := encPair NS ES) ((fst NS ES).prod keep)
  exact code.of_enc_eq (fun _ => rfl)

set_option maxHeartbeats 900000 in
theorem literalSystems_poly : ComputableInPolyTime literalSystems Q ES := by
  let upper := encPair Q L
  let outer := fst upper L
  let l := outer.snd'
  let m := snd upper L
  let make := cons' ((PhaseJoin.AffineClauseLearning.pin_poly).comp l)
    (cons' ((PhaseJoin.AffineClauseLearning.pin_poly).comp m) outer.fst'.fst')
  let inner := mapWithInput (f := fun (p : PairQuery × Literal Nat) m =>
    PhaseJoin.AffineClauseLearning.pin p.2 :: PhaseJoin.AffineClauseLearning.pin m :: p.1.1)
    (fst Q L).snd'.snd' make
  exact flatMapWithInput (f := fun (p : PairQuery) l => p.2.2.map fun m =>
    PhaseJoin.AffineClauseLearning.pin l :: PhaseJoin.AffineClauseLearning.pin m :: p.1)
    (snd E (encPair C C)).fst' inner

set_option maxHeartbeats 900000 in
theorem compilePair_poly :
    ComputableInPolyTime (fun p : Names × PairQuery => compilePair p.1 p.2) (encPair NS Q) E := by
  let cells := literalSystems_poly.comp' (encMid := Q) (snd NS Q)
  let code := pack_poly.comp' (encMid := encPair NS ES) ((fst NS Q).prod cells)
  exact code.of_enc_eq (fun _ => rfl)

theorem ask_poly : ComputableInPolyTime (fun p : Equations × Eqn => ask p.1 p.2) (encPair E A) B :=
  PhaseJoin.AffineWidthTwo.implies_poly.comp ((fst E A).prod (liftRow_poly.comp (snd E A)))

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull
