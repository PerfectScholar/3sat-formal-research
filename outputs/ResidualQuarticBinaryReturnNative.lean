import ResidualQuarticBinaryReturn

namespace CanonicalResidual.FourLiteralReturn.BinaryReturn

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ProjectionWidth.RelativeBorder

set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev B := encBool
private abbrev P := encPair L L
private abbrev Ps := encList P

theorem buffer_poly : ComputableInPolyTime buffer C C :=
  listAppend' id' quartic_poly

theorem candidates_poly : ComputableInPolyTime candidates C Ps := by
  let base := encPair R L
  let input := fst base L
  let x := input.snd'
  let y := snd base L
  let later := filterWithInput (test := fun (p : Clause Nat × Lit) y => decide (p.2.1 < y.1))
    (fst R L) (binary_lt' x.fst' y.fst')
  let one := mapWithInput (f := fun (p : Clause Nat × Lit) y => (p.2,y)) later (x.prod y)
  exact (flatMapWithInput (f := fun (xs : Clause Nat) x =>
    (xs.filter (fun y => decide (x.1 < y.1))).map fun y => (x,y)) id' one).comp LiteralSelector.alternatives_poly

private theorem denial_poly : ComputableInPolyTime denial P R :=
  cons' (LiteralSelector.NAEMotif.neg_poly.comp (fst L L))
    (cons' (LiteralSelector.NAEMotif.neg_poly.comp (snd L L)) (const []))

attribute [local irreducible] ClauseRefutation.refutes denial in
theorem rejects_poly : ComputableInPolyTime (fun p : CNF Nat × Pair => rejects p.1 p.2) (encPair C P) B := by
  have pins : ComputableInPolyTime (fun p : CNF Nat × Pair => (p.1,denial p.2))
      (encPair C P) (encPair C R) := (fst C P).prod (denial_poly.comp (snd C P))
  exact (ClauseRefutation.refutes_poly.comp pins).of_enc_eq (fun _ => rfl)

private theorem pair_poly : ComputableInPolyTime (fun e : Pair => [e.1,e.2]) P R :=
  cons' (fst L L) (cons' (snd L L) (const []))

attribute [local irreducible] rejects buffer candidates in
theorem learned_poly : ComputableInPolyTime learned C C := by
  let source := encPair C Ps
  have select : ComputableInPolyTime (fun p : (CNF Nat × List Pair) × Pair => (p.1.1,p.2))
      (encPair source P) (encPair C P) := (fst source P).fst'.prod (snd source P)
  have test : ComputableInPolyTime (fun p : (CNF Nat × List Pair) × Pair => rejects p.1.1 p.2)
      (encPair source P) B := (rejects_poly.comp select).of_enc_eq (fun _ => rfl)
  let filtered := filterWithInput (test := fun (p : CNF Nat × List Pair) e => rejects p.1 e)
    (snd C Ps) test
  exact (((ComputableInPolyTime.map pair_poly).comp filtered).comp
    (buffer_poly.prod candidates_poly)).of_enc_eq (fun _ => rfl)

theorem prepare_poly : ComputableInPolyTime prepare C C :=
  listAppend' id' learned_poly

theorem frame_poly : ComputableInPolyTime frame C C :=
  listAppend' ForcedBatch.binary_poly learned_poly

theorem reject_poly : ComputableInPolyTime reject C B :=
  bool_not.comp (TwoSAT.computableInPolyTime_solve.comp frame_poly)

attribute [local irreducible] LiteralSelector.NAEGuardQuotient.Closure.solve reject in
theorem solve_poly : ComputableInPolyTime solve C (encOption B) := by
  unfold solve
  exact reject_poly.ite (const (some false)) LiteralSelector.NAEGuardQuotient.Closure.solve_poly

end CanonicalResidual.FourLiteralReturn.BinaryReturn
