import ResidualColourPaletteBoundaryGateWitnessSemanticRootsSolver
import ResidualColourPaletteBoundaryGateWitnessFunctionalRootsNative

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle encOracle encRows build_poly)
open Support (Scope Setup)
open CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.Shortening (Lit)

set_option maxRecDepth 6500
set_option maxHeartbeats 2100000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev U := encUnary
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev D := encRows
private abbrev Z := encPair R N
private abbrev Zs := encList Z
private abbrev A := encPair Z Z
private abbrev As := encList A
private abbrev J := encPair D Zs
private abbrev O := encOracle
private abbrev H := encPair D C
private abbrev Q := encPair J As
private abbrev K := encPair O A
private abbrev F := encPair C (encPair O C)
private abbrev Raw := encPair B (encPair H R)
private abbrev Result := encOption B

private theorem option_name_poly : ComputableInPolyTime WitnessBinary.name L N := by
  have bit : ComputableInPolyTime (fun p : Lit => if p.2 then 1 else 0) L N := (snd N B).ite (const 1) (const 0)
  exact binary_add' (binary_mul' (const 2) (fst N B)) bit

theorem demand_poly : ComputableInPolyTime demand Z R :=
  (map (option_name_poly.prod (const true))).comp (fst R N)

theorem entails_poly : ComputableInPolyTime (fun p : Oracle × Row × Row => entails p.1 p.2.1 p.2.2) K B := by
  let rows := snd O A
  exact CoverFacts.covers_poly.comp ((fst O A).prod ((demand_poly.comp rows.fst').prod (demand_poly.comp rows.snd')))

private theorem strict_poly :
    ComputableInPolyTime (fun p : Oracle × Row × Row => strict (entails p.1) p.2.1 p.2.2) K B := by
  let rows := snd O A
  let reverse := (fst O A).prod (rows.snd'.prod rows.fst')
  let smaller := binary_lt' rows.fst'.snd' rows.snd'.snd'
  exact bool_and' entails_poly (bool_or' (bool_not.comp (entails_poly.comp reverse)) smaller)

theorem minimal_poly :
    ComputableInPolyTime (fun p : List Row × Oracle => minimal (entails p.2) p.1) (encPair Zs O) Zs := by
  let env := encPair Zs O
  let arg := encPair env Z
  let prior := fst arg Z
  have check := strict_poly.comp (prior.fst'.snd'.prod ((snd arg Z).prod prior.snd'))
  have earlier := anyWithInput
    (test := fun (p : (List Row × Oracle) × Row) (u : Row) => strict (entails p.1.2) u p.2)
    (fst env Z).fst' check
  exact filterWithInput
    (test := fun (p : List Row × Oracle) (v : Row) => !(p.1.any fun u => strict (entails p.2) u v))
    (fst Zs O) (bool_not.comp earlier)

attribute [local irreducible] compiled minimal entails

theorem prepareWith_poly : ComputableInPolyTime prepareWith Q F := by
  let bRows := encPair C Zs
  let cached := encPair bRows O
  let formula := (fst bRows O).fst'
  let oracle := snd bRows O
  let all := (fst bRows O).snd'
  have retained := (map demand_poly).comp (minimal_poly.comp (all.prod oracle))
  have emit : ComputableInPolyTime
      (fun p : (CNF Nat × List Row) × Oracle => (p.1.1,p.2,(minimal (entails p.2) p.1.2).map demand)) cached F :=
    formula.prod (oracle.prod retained)
  have base := compiled_poly.prod (fst J As).snd'
  have save := id'.prod (build_poly.comp (fst C Zs))
  exact emit.comp (save.comp base)

private theorem index_poly : ComputableInPolyTime (fun rs : CNF Nat => rs.zipIdx) C Zs := by
  have row : ComputableInPolyTime (id (α := Row)) (encPair R U) Z :=
    ((fst R U).prod (unary_to_binary.comp (snd R U))).of_enc_eq (fun _ => rfl)
  exact ((map row).comp (zipIdx R)).of_enc_eq (fun _ => by simp)

theorem prepare_poly : ComputableInPolyTime prepare H F := by
  let seed := (fst D C).prod (index_poly.comp (snd D C))
  exact (prepareWith_poly.comp (id'.prod arcs_poly)).comp seed

private theorem merge_poly : ComputableInPolyTime (fun q : Prepared => q.1 ++ q.2.2) F C :=
  listAppend' (fst C (encPair O C)) (snd C (encPair O C)).snd'

theorem fold_poly : ComputableInPolyTime fold H C := merge_poly.comp prepare_poly

attribute [local irreducible] Roots.solveFolded

theorem solveWith_poly : ComputableInPolyTime solveWith F Result := by
  let rows := (snd C (encPair O C)).snd'
  have noRows : ComputableInPolyTime (List.isEmpty : CNF Nat → Bool) C B := by fun_prop
  let count := (length_list R).comp rows
  let first := listGetDWithInput rows (const 0) ([] : Clause Nat)
  have second : ComputableInPolyTime (fun q : Prepared => q.2.2.getD 1 (q.2.2.getD 0 [])) F R := by
    let atOne := listGetDWithInput rows (const 1) ([] : Clause Nat)
    apply ((unary_le' count (const 1)).ite first atOne).of_enc_eq
    rintro ⟨b,o,_ | ⟨d,_ | ⟨e,rs⟩⟩⟩ <;> rfl
  have paired := PairTest.incompatible_poly.comp ((snd C (encPair O C)).fst'.prod (first.prod second))
  have answer := (optionSome B).comp (bool_not.comp paired)
  have otherwise := Roots.solveFolded_poly.comp merge_poly
  unfold solveWith
  exact (noRows.comp rows).ite (const (some true)) (ite_decide (unary_le' count (const 2)) answer otherwise)

theorem solve_poly : ComputableInPolyTime solve H Result := solveWith_poly.comp prepare_poly

private theorem preparedScope_poly : ComputableInPolyTime Roots.preparedScope Raw H := by
  let s := (snd B (encPair H R)).fst'
  exact s.fst'.prod (WitnessSplit.trim_poly.comp s)

theorem foldPrepared_poly : ComputableInPolyTime foldPrepared Raw C :=
  (fst B (encPair H R)).ite (const ([[]] : CNF Nat)) (fold_poly.comp preparedScope_poly)

theorem foldCNF_poly : ComputableInPolyTime foldCNF C C := foldPrepared_poly.comp WitnessSplit.prepare_poly

theorem attempt_poly : ComputableInPolyTime attempt Raw Result :=
  (fst B (encPair H R)).ite (const (some false)) (solve_poly.comp preparedScope_poly)

theorem run_poly : ComputableInPolyTime run C Result := by
  unfold run
  exact CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly (attempt_poly.comp WitnessSplit.prepare_poly) Roots.run_poly

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic
