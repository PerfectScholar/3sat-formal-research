import ResidualBinaryPivotClosurePackets
import ResidualBinaryExactClosurePacketsNative

namespace CanonicalResidual.PinSummary.ExteriorScope.BinaryPivotClosurePackets

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open GuardComponents (Query Block)
open PhaseJoin
open BoundedPivot (Input outsideRows phase)
open BinaryExactClosurePackets (entails)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.SharedScaffold.BinaryInterface
  (boundaryCNF boundary_cnf_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 500000
set_option maxRecDepth 21000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev K := encList N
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
private abbrev I := encPair C N
private abbrev V := encPair I C
private abbrev Cross := encPair C (encPair C C)

theorem cross_check_poly :
    ComputableInPolyTime (fun p : CNF Nat × (CNF Nat × CNF Nat) => crossCheck p.1 p.2.1 p.2.2) Cross B := by
  let Outer := encPair Cross R
  let env := fst Outer R
  let row := listAppend' env.snd' (snd Outer R)
  let pair := BinaryExactClosurePackets.entails_poly.comp (env.fst'.fst'.prod row)
  let tail := allWithInput
    (test := fun (p : (CNF Nat × (CNF Nat × CNF Nat)) × Clause Nat) r => entails p.1.1 (p.2 ++ r))
    (fst Cross R).snd'.snd' pair
  exact allWithInput
    (test := fun (p : CNF Nat × (CNF Nat × CNF Nat)) l => p.2.2.all fun r => entails p.1 (l ++ r))
    (snd C (encPair C C)).fst' tail

private theorem outside_poly : ComputableInPolyTime outsideRows I C := by
  let v := snd C N
  exact PairProjection.outsideRows_poly.comp ((fst C N).prod (v.prod v))

theorem covers_poly : ComputableInPolyTime (fun p : Input × CNF Nat => covers p.1 p.2) V B := by
  let data := fst I C
  let bank := snd I C
  let old := BinaryExactClosurePackets.check_poly.comp ((outside_poly.comp data).prod bank)
  let sides := (BoundedPivot.phase_poly false).prod (BoundedPivot.phase_poly true)
  exact bool_and' old (cross_check_poly.comp (bank.prod (sides.comp data)))

theorem survivors_poly : ComputableInPolyTime survivors I K := by
  let names := (CNF.computableInPolyTime_distinctVars N).comp (fst C N)
  exact filterWithInput (test := fun (p : Input) v => !(v == p.2)) names
    (bool_not.comp (beq (snd I N) (fst I N).snd'))

theorem collect_poly : ComputableInPolyTime collect C C :=
  RelativeBinaryClosurePackets.close_poly.comp (AffineCoordinatePackets.board_poly.prod id')

attribute [local irreducible] boundaryCNF survivors in
theorem candidate_poly : ComputableInPolyTime (fun p : Input × CNF Nat => candidate p.1 p.2) V C :=
  boundary_cnf_poly.comp ((snd I C).prod (survivors_poly.comp (fst I C)))

attribute [local irreducible] covers candidate in
theorem attempt_poly :
    ComputableInPolyTime (fun p : Input × CNF Nat => attempt p.1 p.2) V (encOption C) := by
  let data := (fst I C).prod candidate_poly
  exact ite' (covers_poly.comp data) ((optionSome C).comp data.snd') (const none)

attribute [local irreducible] collect attempt in
theorem eliminate_poly :
    ComputableInPolyTime (fun p : CNF Nat × TwoNameComponentQuotient.Names => eliminate p.1 p.2) Cut (encOption C) := by
  let Shared := encPair (encPair C C) K
  let pack := ((fst C K).prod (collect_poly.comp (fst C K))).prod (snd C K)
  let names := AffineCoordinatePackets.private_names_poly.comp ((fst (encPair C C) K).fst'.prod
    (snd (encPair C C) K))
  let ctx := fst Shared N
  let query := (ctx.fst'.fst'.prod (snd Shared N)).prod ctx.fst'.snd'
  let scan := findSome_poly (encA := N) (encC := Shared) (encO := C)
    (offer := fun p v => attempt (p.1.1,v) p.1.2) names (attempt_poly.comp query)
  exact scan.comp pack

attribute [local irreducible] eliminate boundaryCNF in
theorem binary_poly : ComputableInPolyTime binary T (encOption C) := by
  let compiled := eliminate_poly.comp
    (PrivatePivotBinaryInterface.raw_poly.prod BinaryComponentInterface.inside_poly)
  let projected := boundary_cnf_poly.comp
    ((snd T C).prod (BinaryComponentInterface.inside_poly.comp (fst T C)))
  exact optionMapWithInput (f := fun (b : Block) rows =>
    boundaryCNF rows (BinaryComponentInterface.inside b)) compiled projected

attribute [local irreducible] binary BinaryExactClosurePackets.report in
theorem report_poly : ComputableInPolyTime report T Result := by
  let value := (const (encOut := G) []).prod (snd T C)
  let choice := optionElimWithInput (body := fun (_ : Block) rows => some ([],rows)) binary_poly
    BinaryExactClosurePackets.report_poly ((optionSome S).comp value)
  exact choice.of_enc_eq (fun b => by cases h : binary b <;> simp [report,h])

theorem prepare_poly : ComputableInPolyTime prepare Cut Result :=
  AffinePairPackets.merge_poly.comp ((map report_poly).comp PrivatePivotBinaryInterface.blocks_poly)

theorem decide_cut_poly : ComputableInPolyTime decideCut Cut Verdict := by
  let choice := optionElimWithInput (body := fun (_ : Query) p => AffinePairPackets.finish p)
    prepare_poly (const none) (AffinePairPackets.finish_poly.comp (snd Cut S))
  exact choice.of_enc_eq (fun q => by cases h : prepare q <;> simp [decideCut,h])

theorem locate_poly : ComputableInPolyTime locate C Verdict :=
  findSome_poly CoveredPairClosure.candidates_poly decide_cut_poly

attribute [local irreducible] locate BinaryExactClosurePackets.solveWith in
theorem solve_with_poly :
    ComputableInPolyTime (fun p : Nat × CNF Nat => solveWith p.1 p.2) Task Verdict := by
  let choice := optionElimWithInput (body := fun (_ : Nat × CNF Nat) b => some b)
    (locate_poly.comp (snd encUnary C)) BinaryExactClosurePackets.solve_with_poly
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

end CanonicalResidual.PinSummary.ExteriorScope.BinaryPivotClosurePackets
