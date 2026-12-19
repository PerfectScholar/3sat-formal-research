import ResidualColourNeighbourhoodBoundaryNAEAffineGuideResidualProduct

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.ResidualProduct

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open FourBoundary.Affine (Board)
open RankSearch (System)
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection
  (projected_poly)

set_option maxRecDepth 21900
set_option maxHeartbeats 2350000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev R := encClause N
private abbrev C := encCNF
private abbrev K := encList N
private abbrev Ks := encList K
private abbrev E := encAffineEquation N
private abbrev G := XORSAT.encoding
private abbrev M := encPair G C
private abbrev Ms := encList M
private abbrev ScopeInput := encPair M K
private abbrev Pack := encPair G Ms
private abbrev O := encOption B

private theorem groups_poly : ComputableInPolyTime groups C Ks :=
  TwoTerminal.SignedIncidence.Components.discover_poly.comp
    (id'.prod (CNF.computableInPolyTime_distinctVars N))

private theorem visible_poly : ComputableInPolyTime visible M G :=
  projected_poly.comp ((fst G C).prod ((CNF.computableInPolyTime_distinctVars N).comp (snd G C)))

private theorem piece_poly :
    ComputableInPolyTime (fun p : Board × List Nat => piece p.1 p.2) ScopeInput M := by
  let ctx := fst M K
  let names := snd M K
  exact (projected_poly.comp (ctx.fst'.prod names)).prod
    (TwoTerminal.localRows_poly.comp (ctx.snd'.prod names))

theorem bundle_poly : ComputableInPolyTime bundle M Ms :=
  mapWithInput (f := piece) (groups_poly.comp (snd G C)) piece_poly

private theorem lifted_poly : ComputableInPolyTime lift M M := by
  let raw := snd G C
  exact (listAppend' (chart_poly.comp raw) (fst G C)).prod raw

theorem test_bundle_poly (k : Nat) :
    ComputableInPolyTime (testBundle k) Pack B := by
  let data := snd G Ms
  let allEqs := (flatten E).comp ((map (fst G C)).comp data)
  let ctx := fst Pack E
  let e := snd Pack E
  let checkEq := PhaseJoin.AffineWidthTwo.implies_poly.comp ((allEqs.comp ctx).prod e)
  have exactProduct := allWithInput
    (test := fun (p : System × List Board) e => PhaseJoin.AffineWidthTwo.implies (p.2.flatMap Prod.fst,e))
    (fst G Ms) checkEq
  let every := allWithInput (test := fun (_ : System × List Board) b => RankSearch.check k (lift b))
    data ((RankSearch.check_poly k).comp (lifted_poly.comp (snd Pack M)))
  exact bool_and' exactProduct every

theorem certified_poly (k : Nat) : ComputableInPolyTime (certified k) M B := by
  have rowTest : ComputableInPolyTime (fun p : Formula × Row => !p.2.isEmpty) (encPair C R) B :=
    bool_not.comp ((listIsEmpty' (encPair N B)).comp (snd C R))
  let nonempty := allWithInput (test := fun (_ : Formula) (r : Row) => !r.isEmpty) (id' (encIn := C)) rowTest
  exact bool_and' (nonempty.comp (snd G C)) ((test_bundle_poly k).comp (visible_poly.prod bundle_poly))

theorem preprocess_poly (k : Nat) : ComputableInPolyTime (preprocess k) C B :=
  (certified_poly k).comp (Propagation.close_poly.comp (chart_poly.prod id'))

def solve (k : Nat) (f : Formula) : Option Bool :=
  if preprocess k f then some true else Propagation.solve k f

theorem solve_exact {k : Nat} {f : Formula} {b : Bool} (found : solve k f = some b) :
    b = true ↔ f.NAESatisfiable := by
  by_cases yes : preprocess k f = true
  · have answer : true = b := by simpa [solve,yes] using found
    exact iff_of_true answer.symm (preprocess_sound yes)
  · exact Propagation.solve_exact (by simpa [solve,yes] using found)

theorem solves_prior {k : Nat} {f : Formula} {b : Bool} (prior : Propagation.solve k f = some b) :
    solve k f = some b := by
  by_cases yes : preprocess k f = true
  · have answer := (Propagation.solve_exact prior).mpr (preprocess_sound yes)
    simp [solve,yes,answer]
  · simpa [solve,yes] using prior

theorem solve_poly (k : Nat) : ComputableInPolyTime (solve k) C O :=
  (preprocess_poly k).ite (const (some true)) (Propagation.solve_poly k)

def decision (k : Nat) (f : Formula) : Bool := FiveBoundary.widthCheck f && (solve k f).getD false

theorem P_eq_NP_of_total_ternary {k : Nat}
    (total : ∀ f : Formula, (∀ row ∈ f, row.length ≤ 3) → ∃ answer, solve k f = some answer)
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  have time : ComputableInPolyTime (decision k) C B :=
    bool_and' FiveBoundary.widthCheck_poly (optionGetDWithInput (solve_poly k) (const false))
  apply NAEThreeSAT_npComplete.P_eq_NP_of_mem_P _ enc
  refine mem_P.mpr ⟨decision k,time,fun f => ?_⟩
  change ((∀ row ∈ f, row.length ≤ 3) ∧ f.NAESatisfiable) ↔ decision k f = true
  by_cases valid : ∀ row ∈ f, row.length ≤ 3
  · obtain ⟨answer,found⟩ := total f valid
    have width := (FiveBoundary.widthCheck_exact f).mpr valid
    rw [and_iff_right valid]
    simpa [decision,width,found] using (solve_exact found).symm
  · have invalid : FiveBoundary.widthCheck f = false :=
      Bool.eq_false_of_not_eq_true (fun yes => valid ((FiveBoundary.widthCheck_exact f).mp yes))
    simp [decision,valid,invalid]

#print axioms bundle_poly
#print axioms test_bundle_poly
#print axioms preprocess_poly
#print axioms solve_exact
#print axioms solves_prior
#print axioms solve_poly
#print axioms P_eq_NP_of_total_ternary

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.ResidualProduct
