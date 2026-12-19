import ResidualColourNeighbourhoodBoundaryNAEAffineGuideCoupledComponents
import ResidualColourNeighbourhoodBoundaryNAEAffineGuideResidualProductNative

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.CoupledComponents

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open FourBoundary.Affine (Board)
open FourBoundary.Affine.Joint (carrier_poly localBoard_poly)
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection
  (projected_poly)

set_option maxRecDepth 22500
set_option maxHeartbeats 7000000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev R := encClause N
private abbrev C := encCNF
private abbrev K := encList N
private abbrev Ks := encList K
private abbrev G := XORSAT.encoding
private abbrev M := encPair G C
private abbrev Ms := encList M
private abbrev O := encOption B

theorem visible_board_poly : ComputableInPolyTime visibleBoard M M := by
  let raw := snd G C
  let names := (CNF.computableInPolyTime_distinctVars N).comp raw
  exact (projected_poly.comp ((fst G C).prod names)).prod raw

theorem components_poly : ComputableInPolyTime components M Ks :=
  TwoTerminal.SignedIncidence.Components.discover_poly.comp
    (carrier_poly.prod ((CNF.computableInPolyTime_distinctVars N).comp carrier_poly))

theorem bundle_poly : ComputableInPolyTime bundle M Ms :=
  mapWithInput (f := FourBoundary.Affine.Joint.localBoard) components_poly localBoard_poly

theorem local_check_poly (k : Nat) : ComputableInPolyTime (localCheck k) M B := by
  let raw := snd G C
  have lifted : ComputableInPolyTime ResidualProduct.lift M M :=
    (listAppend' (chart_poly.comp raw) (fst G C)).prod raw
  exact bool_or' (ResidualProduct.certified_poly k) ((RankSearch.check_poly k).comp lifted)

theorem certified_poly (k : Nat) : ComputableInPolyTime (certified k) M B := by
  have rowTest : ComputableInPolyTime (fun p : Formula × Row => !p.2.isEmpty) (encPair C R) B :=
    bool_not.comp ((listIsEmpty' (encPair N B)).comp (snd C R))
  let nonempty := allWithInput (test := fun (_ : Formula) (r : Row) => !r.isEmpty) (id' (encIn := C)) rowTest
  let feasible := XORSAT.computableInPolyTime_solve.comp (fst G C)
  let allLocal := allWithInput (test := fun (_ : Board) b => localCheck k b) bundle_poly
    ((local_check_poly k).comp (snd M M))
  exact (bool_and' (bool_and' (nonempty.comp (snd G C)) feasible) allLocal).comp visible_board_poly

def preprocess (k : Nat) (f : Formula) : Bool := certified k (Propagation.close (Propagation.init f))

theorem preprocess_sound {k : Nat} {f : Formula} (yes : preprocess k f = true) : f.NAESatisfiable := by
  obtain ⟨a,model⟩ := certified_sound yes
  exact ⟨a,((Propagation.close_exact (Propagation.init f) a).mp model).2⟩

theorem preprocess_complete_at_coupled_width {k : Nat} {f : Formula}
    (width : ∀ r ∈ f,r.length ≤ 3)
    (small : let s := Propagation.close (Propagation.init f)
      ∀ h ∈ components (visibleBoard s),ResidualProduct.ternaryCount (TwoTerminal.localRows s.2 h) ≤ k) :
    preprocess k f = true ↔ FourBoundary.Affine.BoardSat (Propagation.init f) := by
  let s := Propagation.close (Propagation.init f)
  refine ⟨fun yes => ?_,fun ⟨a,start⟩ => ?_⟩
  · obtain ⟨a,model⟩ := certified_sound yes
    exact ⟨a,(Propagation.close_exact (Propagation.init f) a).mp model⟩
  · have sat := (Propagation.close_exact (Propagation.init f) a).mpr start
    have sub : s.2 ⊆ f := (Propagation.close_raw_sublist (Propagation.init f)).subset
    have charted : RankSearch.Charted s := by
      intro e used
      obtain ⟨r,owned,rfl⟩ := List.mem_map.mp used
      exact Propagation.close_extends (Propagation.init f) (List.mem_map_of_mem (sub owned))
    have legal : ∀ r ∈ s.2,r ≠ [] := by
      intro r used nil
      have doesMix := (models_iff ..).mp sat.2 r used
      simp [nil,Mix,Clause.eval_nil] at doesMix
    exact (complete_at_coupled_width charted (fun r used => width r (sub used)) legal small).mpr ⟨a,sat⟩

theorem preprocess_poly (k : Nat) : ComputableInPolyTime (preprocess k) C B :=
  (certified_poly k).comp (Propagation.close_poly.comp (chart_poly.prod id'))

def solve (k : Nat) (f : Formula) : Option Bool :=
  if preprocess k f then some true else ResidualProduct.solve k f

theorem solve_exact {k : Nat} {f : Formula} {b : Bool} (found : solve k f = some b) :
    b = true ↔ f.NAESatisfiable := by
  by_cases yes : preprocess k f = true
  · have answer : true = b := by simpa [solve,yes] using found
    exact iff_of_true answer.symm (preprocess_sound yes)
  · exact ResidualProduct.solve_exact (by simpa [solve,yes] using found)

theorem solves_prior {k : Nat} {f : Formula} {b : Bool} (prior : ResidualProduct.solve k f = some b) :
    solve k f = some b := by
  by_cases yes : preprocess k f = true
  · have answer := (ResidualProduct.solve_exact prior).mpr (preprocess_sound yes)
    simp [solve,yes,answer]
  · simpa [solve,yes] using prior

theorem solve_poly (k : Nat) : ComputableInPolyTime (solve k) C O :=
  (preprocess_poly k).ite (const (some true)) (ResidualProduct.solve_poly k)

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

#print axioms visible_board_poly
#print axioms components_poly
#print axioms bundle_poly
#print axioms local_check_poly
#print axioms certified_poly
#print axioms preprocess_sound
#print axioms preprocess_complete_at_coupled_width
#print axioms preprocess_poly
#print axioms solve_exact
#print axioms solves_prior
#print axioms solve_poly
#print axioms P_eq_NP_of_total_ternary

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.CoupledComponents
