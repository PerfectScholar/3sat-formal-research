import ResidualBinaryExactClosurePackets
import ResidualRelativeBinaryClosurePacketsNative

namespace CanonicalResidual.PinSummary.ExteriorScope.BinaryExactClosurePackets

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open GuardComponents (Query Block)
open PhaseJoin
open AffineConditionedPackets (Source)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.SharedScaffold.BinaryInterface
  (boundaryCNF boundary_cnf_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

private abbrev K := encList encNat
private abbrev G := XORSAT.encoding
private abbrev C := encCNF
private abbrev S := encPair G C
private abbrev B := encBool
private abbrev R := BatchBinary.encRow
private abbrev PairEnc := encPair R R
private abbrev T := encList PairEnc
private abbrev Result := encOption S
private abbrev Cut := encPair C K
private abbrev Verdict := encOption B
private abbrev Task := encPair encUnary C

theorem entails_poly :
    ComputableInPolyTime (fun p : CNF Nat × Clause Nat => entails p.1 p.2) (encPair C R) B :=
  bool_not.comp (TwoSAT.computableInPolyTime_solve.comp
    (listAppend' (AffineCertificate.assumptions_poly.comp (snd C R)) (fst C R)))

theorem check_poly :
    ComputableInPolyTime (fun p : CNF Nat × CNF Nat => check p.1 p.2) (encPair C C) B := by
  let test := entails_poly.comp ((fst (encPair C C) R).snd'.prod (snd (encPair C C) R))
  exact allWithInput (test := fun (p : CNF Nat × CNF Nat) r => entails p.2 r) (fst C C) test

attribute [local irreducible] check RelativeBinaryClosurePackets.close in
theorem certify_poly : ComputableInPolyTime certify S (encOption C) := by
  let data := (snd G C).prod RelativeBinaryClosurePackets.close_poly
  let test := check_poly.comp data
  let summary := (optionSome C).comp data.snd'
  exact ite'
    test summary (const none)

attribute [local irreducible] certify boundaryCNF in
theorem binary_poly : ComputableInPolyTime binary T (encOption C) := by
  let f := PrivatePivotBinaryInterface.raw_poly
  let compiled := certify_poly.comp ((AffineCoordinatePackets.board_poly.comp f).prod f)
  let projected := boundary_cnf_poly.comp
    ((snd T C).prod (BinaryComponentInterface.inside_poly.comp (fst T C)))
  exact optionMapWithInput (f := fun (b : Block) rows =>
    boundaryCNF rows (BinaryComponentInterface.inside b)) compiled projected

attribute [local irreducible] binary RelativeBinaryClosurePackets.report in
theorem report_poly : ComputableInPolyTime report T Result := by
  let value := (const (encOut := G) []).prod (snd T C)
  let choice := optionElimWithInput (body := fun (_ : Block) rows => some ([],rows)) binary_poly
    RelativeBinaryClosurePackets.report_poly ((optionSome S).comp value)
  exact choice.of_enc_eq (fun b => by cases h : binary b <;> simp [report,h])

theorem prepare_poly : ComputableInPolyTime prepare Cut Result :=
  AffinePairPackets.merge_poly.comp ((map report_poly).comp PrivatePivotBinaryInterface.blocks_poly)

theorem decide_cut_poly : ComputableInPolyTime decideCut Cut Verdict := by
  let choice := optionElimWithInput (body := fun (_ : Query) p => AffinePairPackets.finish p)
    prepare_poly (const none) (AffinePairPackets.finish_poly.comp (snd Cut S))
  exact choice.of_enc_eq (fun q => by cases h : prepare q <;> simp [decideCut,h])

theorem locate_poly : ComputableInPolyTime locate C Verdict :=
  findSome_poly CoveredPairClosure.candidates_poly decide_cut_poly

attribute [local irreducible] locate RelativeBinaryClosurePackets.solveWith in
theorem solve_with_poly :
    ComputableInPolyTime (fun p : Nat × CNF Nat => solveWith p.1 p.2) Task Verdict := by
  let choice := optionElimWithInput (body := fun (_ : Nat × CNF Nat) b => some b)
    (locate_poly.comp (snd encUnary C)) RelativeBinaryClosurePackets.solve_with_poly
    ((optionSome B).comp (snd Task B))
  exact choice.of_enc_eq (fun p => by cases h : locate p.2 <;> simp [solveWith,Function.comp_apply,h])

attribute [local irreducible] solveWith CheckedBinaryInterface.budget in
theorem solve_poly : ComputableInPolyTime solve C Verdict := by
  let pack (f : CNF Nat) : Nat × CNF Nat := (CheckedBinaryInterface.budget f,f)
  have packed : ComputableInPolyTime pack C Task :=
    CheckedBinaryInterface.budget_poly.prod (id' (encIn := C))
  have machine : ComputableInPolyTime ((fun p : Nat × CNF Nat => solveWith p.1 p.2) ∘ pack) C Verdict :=
    ComputableInPolyTime.comp solve_with_poly packed
  exact machine.of_enc_eq (fun _ => rfl)

theorem solve_exact {f : CNF Nat} {b : Bool} (hit : solve f = some b) :
    b = true ↔ f.Satisfiable := solve_with_exact hit

end CanonicalResidual.PinSummary.ExteriorScope.BinaryExactClosurePackets
