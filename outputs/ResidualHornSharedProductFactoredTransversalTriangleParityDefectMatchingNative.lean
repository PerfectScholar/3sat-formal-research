import ResidualHornSharedProductFactoredTransversalTriangleParityDefectMatching
import ResidualHornSharedProductFactoredTransversalTriangleDualParityNative
import ResidualCNFParityEliminationMatchingNative
import ResidualColourSignedPairProjectionNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn Equations encSystem encEqn)
open AffineClauseVolume (Query encQuery)
open CanonicalResidual.SemanticSupport
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching (needsZero oneParity_poly)
open CanonicalResidual.ColourApexFold.SignedPairs (sum_bool_poly)

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev V := encList N
private abbrev M := encList V
private abbrev L := BatchBinary.encLit
private abbrev C := encCNF
private abbrev G := encSystem
private abbrev E := encEqn
private abbrev Q := encQuery
private abbrev O := encOption B

private theorem variable_poly : ComputableInPolyTime AffineEquation.vars E V :=
  encAffineEquation_vars_polyTime N (id' (encIn := E))

private theorem ordinary_menus_poly : ComputableInPolyTime ordinaryMenus C M := by
  exact map (map (fst N B))

theorem reference_poly :
    ComputableInPolyTime (fun p : CNF Nat × Nat => referenceBit p.1 p.2) (encPair C N) B := by
  let P := encPair C N
  let reads := beq (snd P L).fst' (fst P L).snd'
  let rows := (flatten L).comp (fst C N)
  let scan := findWithInput (test := fun (p : CNF Nat × Nat) l => l.1 == p.2) rows reads
  let default := (snd C N).prod (const (encOut := B) true)
  exact (snd N B).comp (optionGetDWithInput scan default)

private theorem reflect_parity_row_poly :
    ComputableInPolyTime (fun p : CNF Nat × Eqn => reflectParityRow p.1 p.2) (encPair C E) E := by
  let P := encPair C E
  let v := snd P N
  let f := (fst P N).fst'
  let atName := bool_not.comp (reference_poly.comp (f.prod v))
  let names := variable_poly.comp (snd C E)
  let bits := mapWithInput (f := fun (p : CNF Nat × Eqn) v => !referenceBit p.1 v) names atName
  let shifted := sum_bool_poly.comp bits
  let rhs := encAffineEquation_rhs_polyTime N (snd C E)
  exact encAffineEquation_mk_polyTime N names (bool_xor.comp (rhs.prod shifted))

theorem reflected_board_poly : ComputableInPolyTime reflectedBoard Q G := by
  let p := fst Q E
  exact mapWithInput (f := fun (q : Query) e => reflectParityRow q.2 e) (fst G C)
    (reflect_parity_row_poly.comp (p.snd'.prod (snd Q E)))

theorem defect_menus_poly : ComputableInPolyTime defectMenus G M := by
  let parity := oneParity_poly.comp variable_poly
  let rhs := encAffineEquation_rhs_polyTime N (id' (encIn := E))
  have needs : ComputableInPolyTime needsZero E B := bool_not.comp (beq parity rhs)
  exact (map variable_poly).comp (filter needs)

private theorem distinct_names_poly : ComputableInPolyTime (fun xs : List Nat => decide xs.Nodup) V B := by
  let len := length_list N
  let distinct := CanonicalResidual.AutarkyProfile.dedup_poly N
  exact (beq (len.comp distinct) len).of_enc_eq (fun xs => by
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply,beq_iff_eq,decide_eq_true_eq,List.nodup_iff_length_dedup_eq])

theorem parity_defect_ready_poly : ComputableInPolyTime parityDefectReady Q B := by
  let g := (CanonicalResidual.NAE.listFlatMap_poly variable_poly).comp (fst G C)
  let f := (flatten N).comp (ordinary_menus_poly.comp (snd G C))
  exact bool_and' (distinct_names_poly.comp g) (distinct_names_poly.comp f)

theorem parity_defect_match_poly : ComputableInPolyTime parityDefectMatch Q B := by
  let tag := (const (encOut := encUnary) 0).prod ((id' (encIn := N)).prod (const (encOut := B) false))
  let menus := listAppend' (defect_menus_poly.comp reflected_board_poly) (ordinary_menus_poly.comp (snd G C))
  exact ChoiceMatching.decideMatch_poly.comp ((map (map tag)).comp menus)

theorem solve_parity_defects_poly : ComputableInPolyTime solveParityDefects Q O :=
  parity_defect_ready_poly.ite ((optionSome B).comp parity_defect_match_poly) (const none)

def solveParityDefectsCNF (f : CNF Nat) : Option Bool :=
  (solveParityDefects (paritySource f)).orElse fun _ => solveDualParityCNF f

theorem solve_parity_defects_cnf_exact {f : CNF Nat} {out : Bool}
    (hit : solveParityDefectsCNF f = some out) : out = true ↔ f.Satisfiable := by
  cases trial : solveParityDefects (paritySource f) with
  | none => exact solve_dual_parity_cnf_exact (by simpa [solveParityDefectsCNF,trial] using hit)
  | some v =>
    have eq : v = out := by simpa [solveParityDefectsCNF,trial] using hit
    subst out
    exact (solve_parity_defects_exact trial).trans (parity_source_sat f)

attribute [local irreducible] solveParityDefects paritySource solveDualParityCNF in
theorem solve_parity_defects_cnf_poly : ComputableInPolyTime solveParityDefectsCNF C O :=
  BinaryTorsoPath.Mixed.orElse_poly (solve_parity_defects_poly.comp parity_source_poly) solve_dual_parity_cnf_poly

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass
