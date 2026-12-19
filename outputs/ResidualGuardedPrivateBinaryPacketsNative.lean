import ResidualGuardedPrivateBinaryPackets
import ResidualParallelBinaryPivotPacketsNative
import ResidualProjectedPinsSharedOracleNative

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardedPrivateBinaryPackets

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open GuardComponents (Query Block)
open ParallelBinaryPivotPackets (SplitRow key live unitOnly)
open BinaryExactClosurePackets (entails)
open GuardImplicationTable (Oracle encOracle build)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 550000
set_option maxRecDepth 22000
attribute [local irreducible] ComputableInPolyTime

private abbrev K := encList encNat
private abbrev G := XORSAT.encoding
private abbrev C := encCNF
private abbrev S := encPair G C
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev D := encPair R R
private abbrev T := encList D
private abbrev O := encOracle
private abbrev Seed := encPair C T
private abbrev Size := encPair C C
private abbrev Prepared := encPair Seed O
private abbrev Result := encOption S
private abbrev Cut := encPair C K
private abbrev Verdict := encOption B
private abbrev Task := encPair encUnary C

private theorem no_head_poly : ComputableInPolyTime (fun r : SplitRow => r.1.isEmpty) D B :=
  (beq (fst R R) (const (encOut := R) [])).of_enc_eq (fun r => by cases r.1 <;> rfl)

theorem body_poly : ComputableInPolyTime body T C := by
  let keep := filterWithInput (test := fun (_ : Block) (r : SplitRow) => r.1.isEmpty) id'
    (no_head_poly.comp (snd T D))
  exact (map (snd R R)).comp keep

theorem demands_poly : ComputableInPolyTime demands T T :=
  filterWithInput (test := fun (_ : Block) (r : SplitRow) => !r.1.isEmpty) id'
    (bool_not.comp (no_head_poly.comp (snd T D)))

theorem narrow_poly : ComputableInPolyTime narrow C B :=
  allWithInput (test := fun (_ : CNF Nat) (r : Clause Nat) => decide (r.length ≤ 2)) id'
    (unary_le' ((length_list L).comp (snd C R)) (const 2))

theorem guard_union_poly :
    ComputableInPolyTime (fun p : SplitRow × SplitRow => guardUnion p.1 p.2) (encPair D D) R :=
  (AutarkyProfile.dedup_poly L).comp (listAppend' (fst D D).fst' (snd D D).fst')

attribute [local irreducible] key guardUnion ProjectedPins.Shared.compatible in
theorem collisions_poly :
    ComputableInPolyTime (fun p : Oracle × Block => collisions p.1 p.2) (encPair O T) C := by
  let Input := encPair O T
  let RowInput := encPair Input D
  let env := fst RowInput D
  let keys := ParallelBinaryPivotPackets.key_poly
  let args := env.fst'.fst'.prod ((keys.comp env.snd').prod (keys.comp (snd RowInput D)))
  let bad := bool_not.comp (ProjectedPins.Shared.compatible_poly.comp args)
  let blocked := filterWithInput
    (test := fun (p : (Oracle × Block) × SplitRow) (s : SplitRow) =>
      !ProjectedPins.Shared.compatible p.1.1 (key p.2) (key s)) (fst Input D).snd' bad
  let unions := mapWithInput (f := fun (r : SplitRow × Block) s => guardUnion r.1 s) (snd D T)
    (guard_union_poly.comp ((fst (encPair D T) D).fst'.prod (snd (encPair D T) D)))
  let emit := unions.comp ((snd Input D).prod blocked)
  exact flatMapWithInput (f := fun (p : Oracle × Block) r =>
    (p.2.filter fun s => !ProjectedPins.Shared.compatible p.1 (key r) (key s)).map (guardUnion r))
    (snd O T) emit

attribute [local irreducible] entails in
theorem trim_poly :
    ComputableInPolyTime (fun p : CNF Nat × CNF Nat => trim p.1 p.2) Size C := by
  have pass : ComputableInPolyTime
      (fun p : (CNF Nat × CNF Nat) × Clause Nat => !entails p.1.1 p.2) (encPair Size R) B :=
    bool_not.comp (BinaryExactClosurePackets.entails_poly.comp ((fst Size R).fst'.prod (snd Size R)))
  exact filterWithInput (test := fun (p : CNF Nat × CNF Nat) (r : Clause Nat) => !entails p.1 r)
    (snd C C) pass

attribute [local irreducible] collisions narrow trim demands in
theorem build_summary_poly :
    ComputableInPolyTime (fun p : (CNF Nat × Block) × Oracle => buildSummary p.1.1 p.1.2 p.2)
      Prepared (encOption C) := by
  let ctx := fst Seed O
  let oracle := snd Seed O
  let rows := collisions_poly.comp (oracle.prod (demands_poly.comp ctx.snd'))
  let more := trim_poly.comp (ctx.fst'.prod rows)
  let combined := (optionSome C).comp (listAppend' ctx.fst' more)
  exact ite' oracle.fst' (const (some ([[]] : CNF Nat)))
    (ite' (narrow_poly.comp more) combined (const none))

attribute [local irreducible] live narrow unitOnly demands build buildSummary body in
theorem compile_poly :
    ComputableInPolyTime (fun p : CNF Nat × Block => compile p.1 p.2) Seed (encOption C) := by
  let rest := ParallelBinaryPivotPackets.live_poly
  let hidden := body_poly.comp rest
  let demandsUnit := ParallelBinaryPivotPackets.unit_only_poly.comp (demands_poly.comp rest)
  let test := bool_and' (narrow_poly.comp hidden) demandsUnit
  let prepared := ((fst C T).prod rest).prod (GuardImplicationTable.build_poly.comp hidden)
  exact ite' test (build_summary_poly.comp prepared) (const none)

attribute [local irreducible] compile ParallelBinaryPivotPackets.summary in
theorem certify_poly : ComputableInPolyTime certify T (encOption C) := by
  let first := compile_poly.comp ((const (encOut := C) []).prod (id' (encIn := T)))
  let retry := compile_poly.comp (ParallelBinaryPivotPackets.summary_poly.prod id')
  let test := optionElimWithInput (body := fun (_ : Block) rows => some rows) first retry
    ((optionSome C).comp (snd T C))
  exact test.of_enc_eq (fun b => by cases h : compile [] b <;> simp [certify,h,Function.comp_apply])


attribute [local irreducible] certify ParallelBinaryPivotPackets.report in
theorem report_poly : ComputableInPolyTime report T Result := by
  let value := (const (encOut := G) []).prod (snd T C)
  let choice := optionElimWithInput (body := fun (_ : Block) rows => some ([],rows)) certify_poly
    ParallelBinaryPivotPackets.report_poly ((optionSome S).comp value)
  exact choice.of_enc_eq (fun b => by cases h : certify b <;> simp [report,h])

theorem prepare_poly : ComputableInPolyTime prepare Cut Result :=
  AffinePairPackets.merge_poly.comp ((map report_poly).comp PrivatePivotBinaryInterface.blocks_poly)

theorem decide_cut_poly : ComputableInPolyTime decideCut Cut Verdict := by
  let choice := optionElimWithInput (body := fun (_ : Query) p => AffinePairPackets.finish p)
    prepare_poly (const none) (AffinePairPackets.finish_poly.comp (snd Cut S))
  exact choice.of_enc_eq (fun q => by cases h : prepare q <;> simp [decideCut,h])

theorem locate_poly : ComputableInPolyTime locate C Verdict :=
  findSome_poly CoveredPairClosure.candidates_poly decide_cut_poly

attribute [local irreducible] locate ParallelBinaryPivotPackets.solveWith in
theorem solve_with_poly :
    ComputableInPolyTime (fun p : Nat × CNF Nat => solveWith p.1 p.2) Task Verdict := by
  let choice := optionElimWithInput (body := fun (_ : Nat × CNF Nat) b => some b)
    (locate_poly.comp (snd encUnary C)) ParallelBinaryPivotPackets.solve_with_poly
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

end CanonicalResidual.PinSummary.ExteriorScope.GuardedPrivateBinaryPackets

