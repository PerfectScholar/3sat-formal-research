import ResidualSharedAffineBinaryProbe
import ResidualSharedBinaryProbeClosureNative
import ResidualAffineClauseLearningNative

namespace CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure.AffineFeedback

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin.AffineClauseLearning (pin_poly)

set_option maxHeartbeats 780000
set_option maxRecDepth 23000
attribute [local irreducible] ComputableInPolyTime

private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev G := XORSAT.encoding
private abbrev B := encBool
private abbrev O := encOption B
private abbrev Data := encPair C G
private abbrev Context := encPair Data C
private abbrev Trial := encPair Context R
private abbrev P := encPair Data C
private abbrev Stage := encPair P C

theorem live_poly : ComputableInPolyTime (fun p : System × Literal Nat => live p.1 p.2)
    (encPair G L) B :=
  XORSAT.computableInPolyTime_solve.comp (cons' (pin_poly.comp (snd G L)) (fst G L))

attribute [local irreducible] live in
theorem shorten_poly : ComputableInPolyTime (fun p : System × Clause Nat => shorten p.1 p.2) (encPair G R) R := by
  let args := (fst (encPair G R) L).fst'.prod (snd (encPair G R) L)
  let keep := filterWithInput (test := fun (p : System × Clause Nat) l => live p.1 l)
    (snd G R) (live_poly.comp args)
  exact (AutarkyProfile.dedup_poly L).comp keep

attribute [local irreducible] shorten in
theorem shortRows_poly : ComputableInPolyTime (fun p : System × CNF Nat => shortRows p.1 p.2)
    (encPair G C) C := by
  let args := (fst (encPair G C) R).fst'.prod (snd (encPair G C) R)
  let shrunk := mapWithInput (f := fun (p : System × CNF Nat) r => shorten p.1 r)
    (snd G C) (shorten_poly.comp args)
  exact (filter (unary_le' (length_list L) (const 2))).comp shrunk

theorem board_poly : ComputableInPolyTime (fun p : System × CNF Nat => board p.1 p.2)
    (encPair G C) G :=
  listAppend' (fst G C) (AffineFrameConsequences.hull_poly.comp (snd G C))

attribute [local irreducible] shortRows in
theorem extend_poly : ComputableInPolyTime (fun p : (CNF Nat × CNF Nat) × System => extend p.1.1 p.1.2 p.2)
    (encPair (encPair C C) G) C := by
  let input := fst (encPair C C) G
  exact listAppend' input.snd' (shortRows_poly.comp ((snd (encPair C C) G).prod input.fst'))

attribute [local irreducible] prepared board extend in
theorem test_poly : ComputableInPolyTime
    (fun p : ((CNF Nat × System) × CNF Nat) × Clause Nat => test p.1.1.1 p.1.1.2 p.1.2 p.2)
    Trial B := by
  let ctx := fst Context R
  let source := ctx.fst'.fst'
  let prior := prepared_poly.comp ((source.prod ctx.snd').prod (snd Context R))
  let affine := board_poly.comp (ctx.fst'.snd'.prod prior)
  let binary := extend_poly.comp ((source.prod prior).prod affine)
  exact bool_or' (bool_not.comp (XORSAT.computableInPolyTime_solve.comp affine))
    (bool_not.comp (TwoSAT.computableInPolyTime_solve.comp binary))

theorem plan_poly : ComputableInPolyTime plan C P := (id'.prod AffineCertificate.extract_poly).prod pool_poly

attribute [local irreducible] test in
theorem step_poly : ComputableInPolyTime (fun p : Plan × CNF Nat => step p.1 p.2) Stage C := by
  let env := fst Stage R
  let row := snd Stage R
  let args := (env.fst'.fst'.prod env.snd').prod row
  exact filterWithInput (test := fun (p : Plan × CNF Nat) (r : Clause Nat) =>
    p.2.contains r || test p.1.1.1 p.1.1.2 p.2 r) (fst P C).snd'
    (bool_or' (contains env.snd' row) (test_poly.comp args))

attribute [local irreducible] pool plan step in
theorem close_poly : ComputableInPolyTime close C C :=
  iterateWith (par := plan) (step := step) plan_poly ((length_list R).comp pool_poly) (const ([] : CNF Nat))
    step_poly pool_poly.polyBounded_length (fun f i _ => length_encList_sublist R (rounds_sublist f i))

attribute [local irreducible] close TwoSAT.solve SharedBinaryProbeClosure.run in
theorem run_poly : ComputableInPolyTime run C O :=
  ite' (bool_not.comp (TwoSAT.computableInPolyTime_solve.comp close_poly))
    (const (some false)) SharedBinaryProbeClosure.run_poly

end CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure.AffineFeedback
