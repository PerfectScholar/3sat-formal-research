import ResidualDualGuardedEnvelope
import ResidualGuardedPrivateEnvelopeNative

namespace CanonicalResidual.PinSummary.ExteriorScope.DualGuardedEnvelope

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open GuardComponents (Query Block)
open GuardImplicationTable (build)
open GuardedPrivateEnvelope (assume mustRows certifies)
open GuardedPrivateBinaryPackets (narrow)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 540000
set_option maxRecDepth 22000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev K := encList N
private abbrev B := encBool
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev D := encPair R R
private abbrev T := encList D
private abbrev S := encPair C C
private abbrev P := encPair (encPair T T) S
private abbrev Stage := encPair P S
private abbrev Trial := encPair T (encPair S R)
private abbrev Learn := encPair (encPair T C) S
private abbrev Cut := encPair C K
private abbrev Verdict := encOption B
private abbrev Task := encPair encUnary C

theorem swap_rows_poly : ComputableInPolyTime swapRows T T :=
  map ((snd R R).prod (fst R R))

theorem pools_poly : ComputableInPolyTime pools Cut S :=
  GuardedPrivateEnvelope.pool_poly.prod (GuardPrivate.catalog_poly.comp AffineCoordinatePackets.private_names_poly)

theorem work_poly : ComputableInPolyTime work Cut P := by
  let rows := GuardComponents.splitRows_poly
  exact (rows.prod (swap_rows_poly.comp rows)).prod pools_poly

attribute [local irreducible] assume mustRows build TwoSAT.solve in
theorem refutes_poly :
    ComputableInPolyTime (fun p : Block × (Banks × Clause Nat) => refutes p.1 p.2.1 p.2.2) Trial B := by
  let k := (snd T (encPair S R)).fst'
  let clause := (snd T (encPair S R)).snd'
  let g := GuardedPrivateEnvelope.assume_poly.comp (k.fst'.prod clause)
  let args := (GuardImplicationTable.build_poly.comp g).prod (fst T (encPair S R))
  let rows := listAppend' k.snd' (GuardedPrivateEnvelope.must_rows_poly.comp args)
  exact bool_not.comp (TwoSAT.computableInPolyTime_solve.comp rows)

attribute [local irreducible] refutes in
theorem learn_poly :
    ComputableInPolyTime (fun p : (Block × CNF Nat) × Banks => learn p.1.1 p.1.2 p.2) Learn C := by
  let env := fst Learn R
  let row := snd Learn R
  let args := env.fst'.fst'.prod (env.snd'.prod row)
  let test := bool_or' (contains env.snd'.fst' row) (refutes_poly.comp args)
  exact filterWithInput (test := fun (p : (Block × CNF Nat) × Banks) (r : Clause Nat) =>
    p.2.1.contains r || refutes p.1.1 p.2 r) (fst (encPair T C) S).snd' test

attribute [local irreducible] learn in
theorem step_poly :
    ComputableInPolyTime (fun p : Work × Banks => step p.1 p.2) Stage S := by
  let rows := (fst P S).fst'
  let pool := (fst P S).snd'
  let old := snd P S
  let first := learn_poly.comp ((rows.fst'.prod pool.fst').prod old)
  let second := learn_poly.comp ((rows.snd'.prod pool.snd').prod (old.snd'.prod old.fst'))
  exact first.prod second

theorem size_poly : ComputableInPolyTime size S encUnary :=
  unary_add' ((length_list R).comp (fst C C)) ((length_list R).comp (snd C C))

private theorem rounds_bits (q : Query) (n : Nat) :
    (S (rounds q n)).length ≤ (S (pools q)).length := by
  have accepted := rounds_sublist q n
  have left : (C (rounds q n).1).length ≤ (C (pools q).1).length :=
    length_encList_sublist R accepted.1
  have right : (C (rounds q n).2).length ≤ (C (pools q).2).length :=
    length_encList_sublist R accepted.2
  rw [length_encPair,length_encPair]
  omega

attribute [local irreducible] step work pools in
theorem close_poly : ComputableInPolyTime close Cut S :=
  iterateWith (par := work) (step := step) work_poly (size_poly.comp pools_poly)
    (const (([],[]) : Banks)) step_poly pools_poly.polyBounded_length
    (fun q i _ => rounds_bits q i)

attribute [local irreducible] TwoSAT.solve in
theorem dead_poly : ComputableInPolyTime dead S B :=
  bool_or' (bool_not.comp (TwoSAT.computableInPolyTime_solve.comp (fst C C)))
    (bool_not.comp (TwoSAT.computableInPolyTime_solve.comp (snd C C)))

attribute [local irreducible] certifies in
theorem found_poly : ComputableInPolyTime (fun p : Work × Banks => found p.1 p.2) Stage B := by
  let env := fst Stage R
  let row := snd Stage R
  let rows := env.fst'.fst'
  let g := env.snd'
  let args1 := rows.fst'.prod (g.fst'.prod row)
  let args2 := rows.snd'.prod (g.snd'.prod row)
  let p := (fst P S).snd'
  let left := anyWithInput
    (test := fun (p : Work × Banks) (r : Clause Nat) => certifies p.1.1.1 p.2.1 r)
    p.fst' (GuardedPrivateEnvelope.certifies_poly.comp args1)
  let right := anyWithInput
    (test := fun (p : Work × Banks) (r : Clause Nat) => certifies p.1.1.2 p.2.2 r)
    p.snd' (GuardedPrivateEnvelope.certifies_poly.comp args2)
  exact bool_or' left right

attribute [local irreducible] close dead work found in
theorem run_poly : ComputableInPolyTime run Cut Verdict :=
  (ite' (dead_poly.comp (snd P S)) (const (some false))
    (ite' found_poly (const (some true)) (const none))).comp (work_poly.prod close_poly)

attribute [local irreducible] narrow in
theorem test_poly : ComputableInPolyTime test Cut B := by
  let rows := GuardComponents.splitRows_poly
  let narrow_ := GuardedPrivateBinaryPackets.narrow_poly
  let left := narrow_.comp ((map (snd R R)).comp rows)
  let right := narrow_.comp ((map (fst R R)).comp rows)
  exact bool_and' left right

attribute [local irreducible] test run in
theorem decide_cut_poly : ComputableInPolyTime decideCut Cut Verdict :=
  ite' test_poly run_poly (const none)

theorem locate_poly : ComputableInPolyTime locate C Verdict :=
  findSome_poly CoveredPairClosure.candidates_poly decide_cut_poly

attribute [local irreducible] locate GuardedPrivateEnvelope.solveWith in
theorem solve_with_poly :
    ComputableInPolyTime (fun p : Nat × CNF Nat => solveWith p.1 p.2) Task Verdict := by
  let run_ := optionElimWithInput (body := fun (_ : Nat × CNF Nat) b => some b)
    (locate_poly.comp (snd encUnary C)) GuardedPrivateEnvelope.solve_with_poly
    ((optionSome B).comp (snd Task B))
  exact run_.of_enc_eq (fun p => by cases h : locate p.2 <;> simp [solveWith,h,Function.comp_apply])

attribute [local irreducible] solveWith CheckedBinaryInterface.budget in
theorem solve_poly : ComputableInPolyTime solve C Verdict :=
  solve_with_poly.comp (CheckedBinaryInterface.budget_poly.prod id')

end CanonicalResidual.PinSummary.ExteriorScope.DualGuardedEnvelope
