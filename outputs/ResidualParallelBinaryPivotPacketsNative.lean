import ResidualParallelBinaryPivotPackets
import ResidualBinaryPivotClosurePacketsNative

namespace CanonicalResidual.PinSummary.ExteriorScope.ParallelBinaryPivotPackets

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open GuardComponents (Query Block)
open BinaryExactClosurePackets (entails)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.SharedScaffold.BinaryInterface
  (boundaryCNF boundary_cnf_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 500000
set_option maxRecDepth 21000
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
private abbrev Verified := encPair C T
private abbrev PairInput := encPair C (encPair D D)
private abbrev Result := encOption S
private abbrev Cut := encPair C K
private abbrev Verdict := encOption B
private abbrev Task := encPair encUnary C

attribute [local irreducible] entails in
theorem live_poly :
    ComputableInPolyTime (fun p : CNF Nat × Block => live p.1 p.2) Verified T := by
  let read := (fst Verified D).fst'.prod (snd Verified D).fst'
  have pass : ComputableInPolyTime
      (fun p : (CNF Nat × Block) × SplitRow => !entails p.1.1 p.2.1) (encPair Verified D) B :=
    bool_not.comp (BinaryExactClosurePackets.entails_poly.comp read)
  exact filterWithInput (test := fun (p : CNF Nat × Block) (r : SplitRow) => !entails p.1 r.1)
    (snd C T) pass

theorem unit_only_poly : ComputableInPolyTime unitOnly T B := by
  let test := beq ((length_list L).comp (snd T D).snd') (const 1)
  exact allWithInput (test := fun (_ : Block) r => r.2.length == 1) id' test

theorem key_poly : ComputableInPolyTime key D L :=
  listHeadDWithInput (snd R R) (const (encOut := L) (0,false))

theorem opposed_poly :
    ComputableInPolyTime (fun p : Literal Nat × Literal Nat => opposed p.1 p.2) (encPair L L) B := by
  let l := fst L L
  let r := snd L L
  exact bool_and' (beq l.fst' r.fst') (bool_not.comp (beq l.snd' r.snd'))

attribute [local irreducible] key opposed entails in
theorem pair_pass_poly :
    ComputableInPolyTime (fun p : CNF Nat × (SplitRow × SplitRow) => pairPass p.1 p.2.1 p.2.2) PairInput B := by
  let l := (snd C (encPair D D)).fst'
  let r := (snd C (encPair D D)).snd'
  let test := opposed_poly.comp ((key_poly.comp l).prod (key_poly.comp r))
  let denial := BinaryExactClosurePackets.entails_poly.comp
    ((fst C (encPair D D)).prod (listAppend' l.fst' r.fst'))
  exact ite' test denial (const true)

attribute [local irreducible] pairPass in
theorem jointly_poly :
    ComputableInPolyTime (fun p : CNF Nat × Block => jointly p.1 p.2) Verified B := by
  let Outer := encPair Verified D
  let env := fst Outer D
  let args := env.fst'.fst'.prod (env.snd'.prod (snd Outer D))
  let test := pair_pass_poly.comp args
  let checks := allWithInput
    (test := fun (p : (CNF Nat × Block) × SplitRow) s => pairPass p.1.1 p.2 s)
    (fst Verified D).snd' test
  exact allWithInput (test := fun (p : CNF Nat × Block) r => p.2.all fun s => pairPass p.1 r s)
    (snd C T) checks

attribute [local irreducible] live unitOnly jointly in
theorem verifies_poly :
    ComputableInPolyTime (fun p : CNF Nat × Block => verifies p.1 p.2) Verified B :=
  bool_and' (unit_only_poly.comp live_poly) (jointly_poly.comp ((fst C T).prod live_poly))

attribute [local irreducible] boundaryCNF BinaryPivotClosurePackets.collect in
theorem summary_poly : ComputableInPolyTime summary T C :=
  boundary_cnf_poly.comp
    ((BinaryPivotClosurePackets.collect_poly.comp PrivatePivotBinaryInterface.raw_poly).prod
      BinaryComponentInterface.inside_poly)

attribute [local irreducible] summary verifies in
theorem certify_poly : ComputableInPolyTime certify T (encOption C) := by
  let data := summary_poly.prod id'
  exact ite' (verifies_poly.comp data) ((optionSome C).comp data.fst') (const none)

attribute [local irreducible] certify BinaryPivotClosurePackets.report in
theorem report_poly : ComputableInPolyTime report T Result := by
  let value := (const (encOut := G) []).prod (snd T C)
  let choice := optionElimWithInput (body := fun (_ : Block) rows => some ([],rows)) certify_poly
    BinaryPivotClosurePackets.report_poly ((optionSome S).comp value)
  exact choice.of_enc_eq (fun b => by cases h : certify b <;> simp [report,h])

theorem prepare_poly : ComputableInPolyTime prepare Cut Result :=
  AffinePairPackets.merge_poly.comp ((map report_poly).comp PrivatePivotBinaryInterface.blocks_poly)

theorem decide_cut_poly : ComputableInPolyTime decideCut Cut Verdict := by
  let choice := optionElimWithInput (body := fun (_ : Query) p => AffinePairPackets.finish p)
    prepare_poly (const none) (AffinePairPackets.finish_poly.comp (snd Cut S))
  exact choice.of_enc_eq (fun q => by cases h : prepare q <;> simp [decideCut,h])

theorem locate_poly : ComputableInPolyTime locate C Verdict :=
  findSome_poly CoveredPairClosure.candidates_poly decide_cut_poly

attribute [local irreducible] locate BinaryPivotClosurePackets.solveWith in
theorem solve_with_poly :
    ComputableInPolyTime (fun p : Nat × CNF Nat => solveWith p.1 p.2) Task Verdict := by
  let choice := optionElimWithInput (body := fun (_ : Nat × CNF Nat) b => some b)
    (locate_poly.comp (snd encUnary C)) BinaryPivotClosurePackets.solve_with_poly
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

end CanonicalResidual.PinSummary.ExteriorScope.ParallelBinaryPivotPackets
