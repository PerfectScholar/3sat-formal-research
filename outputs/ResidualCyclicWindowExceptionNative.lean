import ResidualCyclicWindowException
import ResidualProbeSharedSeedPairCoverEliminateBlockOrderNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.NAE.LowOccurrence (Formula)
open CanonicalResidual.NAE.LowOccurrence.NeutralWires
open CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open CommonNeighbors (proposed proposed_poly cycleProbe cycleProbe_poly cycleProbe_exact cycleSolve cycleSolve_exact
  contextSolve contextSolve_poly contextSolve_exact)

set_option maxRecDepth 22500
set_option maxHeartbeats 4200000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev U := encUnary
private abbrev C := encCNF
private abbrev L := encPair N B
private abbrev R := encClause N
private abbrev Q := encPair N (encPair N (encPair N N))
private abbrev Ns := encList N
private abbrev S := encPair B (encPair B B)
private abbrev M := encPair S S
private abbrev T := encList M
private abbrev Ts := encList T
private abbrev Entry := encPair Q T
private abbrev BankCode := encList Entry
private abbrev Job := encPair R C
private abbrev O := encOption B

theorem prepare_poly : ComputableInPolyTime (fun p : Formula × List Nat => prepare p.1 p.2)
    (encPair C Ns) BankCode := by
  let A := encPair C Ns
  let tableAt := table_poly.comp ((fst A Q).fst'.prod (snd A Q))
  exact mapWithInput (f := fun (p : Formula × List Nat) q => (q,table p.1 q))
    (bags_poly.comp (snd C Ns)) ((snd A Q).prod tableAt)

theorem filter_unit_poly : ComputableInPolyTime (fun p : Literal Nat × (Bag × Table) => filterUnit p.1 p.2)
    (encPair L Entry) T := by
  let A := encPair L Entry
  let F := fst A M
  let move := snd A M
  let value := valuation_poly.comp ((F.snd'.fst'.prod move).prod F.fst'.fst')
  let passes := beq value F.fst'.snd'
  let keep := filterWithInput (test := fun (p : Literal Nat × (Bag × Table)) (m : State × State) =>
    p.1.eval (valuation p.2.1 m.1 m.2)) (snd L Entry).snd' passes
  let fields := names_poly.comp (snd L Entry).fst'
  let relevant := contains fields (fst L Entry).fst'
  exact relevant.ite keep (snd L Entry).snd'

private theorem accepts_poly : ComputableInPolyTime (fun p : Bank × Literal Nat => accepts p.1 p.2)
    (encPair BankCode L) B := by
  let A := encPair BankCode L
  let each := filter_unit_poly.comp ((fst A Entry).snd'.prod (snd A Entry))
  let code := mapWithInput (f := fun (p : Bank × Literal Nat) e => filterUnit p.2 e) (fst BankCode L) each
  exact exhaust_code_poly.comp code

private theorem extra_body_poly : ComputableInPolyTime (fun p : Clause Nat × Bank => p.1.any (accepts p.2))
    (encPair R BankCode) B := by
  let A := encPair R BankCode
  exact anyWithInput (test := fun (p : Clause Nat × Bank) l => accepts p.2 l)
    (fst R BankCode) (accepts_poly.comp ((fst A L).snd'.prod (snd A L)))

theorem inspectExtra_poly : ComputableInPolyTime
    (fun p : (Clause Nat × Formula) × List Nat => inspectExtra p.1 p.2) (encPair Job Ns) O := by
  let source := fst Job Ns
  let baseAndOrder := source.snd'.prod (snd Job Ns)
  let bank := prepare_poly.comp baseAndOrder
  let verdict := extra_body_poly.comp (source.fst'.prod bank)
  exact (valid_poly.comp baseAndOrder).ite ((optionSome B).comp verdict) (const none)

theorem recoverExtra_poly : ComputableInPolyTime recoverExtra Job O :=
  findSome_poly (proposed_poly.comp (snd R C)) inspectExtra_poly

private theorem split_at_poly : ComputableInPolyTime (fun p : Formula × Nat => splitAt p.1 p.2)
    (encPair C U) Job := by
  let f := fst C U
  let i := snd C U
  let row := listGetDWithInput f i []
  let before := listTakeWithInput f i
  let after := listDropWithInput f (unary_add' i (const 1))
  exact row.prod (listAppend' before after)

theorem splits_poly : ComputableInPolyTime splits C (encList Job) :=
  mapWithInput (f := splitAt) (range.comp (length_list R)) split_at_poly

theorem extraProbe_poly : ComputableInPolyTime extraProbe C O :=
  findSome_poly splits_poly (recoverExtra_poly.comp (snd C Job))

def extraSolve (tailCap : Nat) (f : Formula) : Option Bool :=
  (cycleProbe f).orElse (fun _ => (extraProbe f).orElse (fun _ => contextSolve tailCap f))

theorem extraSolve_exact {tailCap : Nat} {f : Formula} {b : Bool} (found : extraSolve tailCap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases cyclic : cycleProbe f with
  | some v => exact cycleProbe_exact (cyclic.trans (by simpa [extraSolve,cyclic] using found))
  | none =>
    cases repaired : extraProbe f with
    | some v => exact extraProbe_exact (repaired.trans (by simpa [extraSolve,cyclic,repaired] using found))
    | none => exact contextSolve_exact (by simpa [extraSolve,cyclic,repaired] using found)

theorem extraSolve_poly (tailCap : Nat) : ComputableInPolyTime (extraSolve tailCap) C O :=
  FourBoundary.Affine.Joint.Mixed.verdictOrElse_poly cycleProbe_poly
    (FourBoundary.Affine.Joint.Mixed.verdictOrElse_poly extraProbe_poly (contextSolve_poly tailCap))

theorem extraSolve_preserves {tailCap : Nat} {f : Formula} {b : Bool}
    (old : cycleSolve tailCap f = some b) : extraSolve tailCap f = some b := by
  cases cyclic : cycleProbe f with
  | some v => simpa [extraSolve,cycleSolve,cyclic] using old
  | none =>
    cases repaired : extraProbe f with
    | none => simpa [extraSolve,cycleSolve,cyclic,repaired] using old
    | some v =>
      have same := Bool.eq_iff_iff.mpr ((extraProbe_exact repaired).trans (cycleSolve_exact old).symm)
      simp [extraSolve,cyclic,repaired,same]

def extraDecision (tailCap : Nat) (f : Formula) : Bool :=
  FiveBoundary.widthCheck f && (extraSolve tailCap f).getD false

theorem extra_P_eq_NP_of_total_ternary {tailCap : Nat}
    (total : ∀ f : Formula, (∀ row ∈ f,row.length ≤ 3) → ∃ answer,extraSolve tailCap f = some answer)
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  have time : ComputableInPolyTime (extraDecision tailCap) C B :=
    bool_and' FiveBoundary.widthCheck_poly (optionGetDWithInput (extraSolve_poly tailCap) (const false))
  apply ThreeSAT_npComplete.P_eq_NP_of_mem_P _ enc
  refine mem_P.mpr ⟨extraDecision tailCap,time,fun f => ?_⟩
  change ((∀ row ∈ f,row.length ≤ 3) ∧ f.Satisfiable) ↔ extraDecision tailCap f = true
  by_cases valid : ∀ row ∈ f,row.length ≤ 3
  · obtain ⟨b,found⟩ := total f valid
    rw [and_iff_right valid]
    simpa [extraDecision,(FiveBoundary.widthCheck_exact f).mpr valid,found] using (extraSolve_exact found).symm
  · have bad : FiveBoundary.widthCheck f = false :=
      Bool.eq_false_of_not_eq_true (fun yes => valid ((FiveBoundary.widthCheck_exact f).mp yes))
    simp [extraDecision,valid,bad]

#print axioms prepare_poly
#print axioms inspectExtra_poly
#print axioms recoverExtra_poly
#print axioms splits_poly
#print axioms extraProbe_poly
#print axioms extraSolve_exact
#print axioms extraSolve_poly
#print axioms extraSolve_preserves
#print axioms extra_P_eq_NP_of_total_ternary

end CanonicalResidual.SettledCutBarriers.CyclicWindow
