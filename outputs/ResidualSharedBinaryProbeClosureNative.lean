import ResidualSharedBinaryProbeClosure
import ResidualDualGuardedEnvelopeNative

namespace CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open GuardImplicationTable (Oracle encOracle build)
open GuardedPrivateEnvelope (assume)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxHeartbeats 500000
set_option maxRecDepth 21500
attribute [local irreducible] ComputableInPolyTime

private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev B := encBool
private abbrev O := encOracle
private abbrev Filter := encPair O C
private abbrev Test := encPair O R
private abbrev P := encPair C C
private abbrev Trial := encPair P R
private abbrev Stage := encPair P C
private abbrev Verdict := encOption B
private abbrev Task := encPair encUnary C

attribute [local irreducible] ProjectedPins.Shared.check in
theorem trim_poly :
    ComputableInPolyTime (fun p : Oracle × Clause Nat => trim p.1 p.2) Test R := by
  let env := fst Test L
  let single := cons' (snd Test L) (const (encOut := R) [])
  let query := env.fst'.prod single
  let keep := filterWithInput (test := fun (p : Oracle × Clause Nat) (l : Literal Nat) =>
    ProjectedPins.Shared.check p.1 [l]) (snd O R) (GuardedPrivateEnvelope.pins_poly.comp query)
  exact (AutarkyProfile.dedup_poly L).comp keep

attribute [local irreducible] trim in
theorem retained_poly :
    ComputableInPolyTime (fun p : Oracle × CNF Nat => retained p.1 p.2) Filter C := by
  let args := (fst Filter R).fst'.prod (snd Filter R)
  let shrunk := mapWithInput (f := fun (p : Oracle × CNF Nat) r => trim p.1 r)
    (snd O C) (trim_poly.comp args)
  let thin := unary_le' (length_list L) (const 2)
  exact (filter thin).comp shrunk

attribute [local irreducible] assume build retained in
theorem prepared_poly :
    ComputableInPolyTime (fun p : (CNF Nat × CNF Nat) × Clause Nat => prepared p.1.1 p.1.2 p.2) Trial C := by
  let data := fst P R
  let context := GuardedPrivateEnvelope.assume_poly.comp (data.snd'.prod (snd P R))
  let args := (GuardImplicationTable.build_poly.comp context).prod data.fst'
  exact listAppend' context (retained_poly.comp args)

theorem rejects_poly :
    ComputableInPolyTime (fun p : (CNF Nat × CNF Nat) × Clause Nat => rejects p.1.1 p.1.2 p.2) Trial B :=
  bool_not.comp (TwoSAT.computableInPolyTime_solve.comp prepared_poly)

attribute [local irreducible] prepared TwoSAT.solve BinaryExactClosurePackets.check in
theorem certifies_poly :
    ComputableInPolyTime (fun p : (CNF Nat × CNF Nat) × Clause Nat => certifies p.1.1 p.1.2 p.2) Trial B :=
  bool_and' (TwoSAT.computableInPolyTime_solve.comp prepared_poly)
    (BinaryExactClosurePackets.check_poly.comp ((fst P R).fst'.prod prepared_poly))

theorem pool_poly : ComputableInPolyTime pool C C :=
  GuardPrivate.catalog_poly.comp (CNF.computableInPolyTime_distinctVars encNat)

theorem work_poly : ComputableInPolyTime work C P := id'.prod pool_poly

attribute [local irreducible] rejects in
theorem step_poly : ComputableInPolyTime (fun p : Work × CNF Nat => step p.1 p.2) Stage C := by
  let env := fst Stage R
  let row := snd Stage R
  let args := (env.fst'.fst'.prod env.snd').prod row
  let test := bool_or' (contains env.snd' row) (rejects_poly.comp args)
  exact filterWithInput (test := fun (p : Work × CNF Nat) (r : Clause Nat) =>
    p.2.contains r || rejects p.1.1 p.2 r) (fst P C).snd' test

attribute [local irreducible] work pool step in
theorem close_poly : ComputableInPolyTime close C C :=
  iterateWith (par := work) (step := step) work_poly ((length_list R).comp pool_poly) (const ([] : CNF Nat))
    step_poly pool_poly.polyBounded_length
    (fun f i _ => length_encList_sublist R (rounds_sublist f i))

attribute [local irreducible] close pool certifies TwoSAT.solve in
theorem run_poly : ComputableInPolyTime run C Verdict := by
  let Pack := encPair P C
  let input := (id'.prod close_poly).prod pool_poly
  let env := fst Pack R
  let probe := anyWithInput (test := fun (p : (CNF Nat × CNF Nat) × CNF Nat) (r : Clause Nat) =>
    certifies p.1.1 p.1.2 r) (snd P C) (certifies_poly.comp (env.fst'.prod (snd Pack R)))
  let dead := bool_not.comp (TwoSAT.computableInPolyTime_solve.comp (fst P C).snd')
  exact (ite' dead (const (some false)) (ite' probe (const (some true)) (const none))).comp input

attribute [local irreducible] run DualGuardedEnvelope.solveWith in
theorem solve_with_poly :
    ComputableInPolyTime (fun p : Nat × CNF Nat => solveWith p.1 p.2) Task Verdict := by
  let run_ := optionElimWithInput (body := fun (_ : Nat × CNF Nat) b => some b)
    (run_poly.comp (snd encUnary C)) DualGuardedEnvelope.solve_with_poly
    ((optionSome B).comp (snd Task B))
  exact run_.of_enc_eq (fun p => by cases h : run p.2 <;> simp [solveWith,h,Function.comp_apply])

attribute [local irreducible] solveWith CheckedBinaryInterface.budget in
theorem solve_poly : ComputableInPolyTime solve C Verdict :=
  solve_with_poly.comp (CheckedBinaryInterface.budget_poly.prod id')

end CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure
