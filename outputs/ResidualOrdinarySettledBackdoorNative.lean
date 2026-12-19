import ResidualOrdinarySettledBackdoorBits
import ResidualOrdinaryBalancedPairBackdoorNative

namespace CanonicalResidual.OrdinarySettledBackdoor

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.NAE.LowOccurrence (Formula)
open CanonicalResidual.NAE.LowOccurrence.NeutralWires
open CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide
open CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.BalancedSections
  (Verdict Section value N B C G M O Tok Code)
open OrdinaryBalancedBackdoor (Packet separate_poly leaf_poly rounds_base)
open OrdinaryBalancedPairBackdoor (Plan planCode fitsHalves share fits_poly pairs_poly share_poly plan_code_poly value_poly
  code_budget_poly)
open ParityElimination.WidthTwo.IsolatedTriangles (settleSource_poly)

set_option maxRecDepth 22500
set_option maxHeartbeats 2400000
attribute [local irreducible] ComputableInPolyTime

private abbrev Ms := encList M
private abbrev S := encOption Ms
private abbrev F := encPair Ms (encPair Ms Ms)
private abbrev Pa := encSum F S
private abbrev Pp := encPair Pa Pa
private abbrev Pl := encSum Pa Pp
private abbrev Ends := encPair N N
private abbrev Mark := encSum O B

theorem settled_section_poly : ComputableInPolyTime settledSection C S :=
  separate_poly.comp settleSource_poly

private theorem first_side_poly (b : Bool) : ComputableInPolyTime
    (fun q : Packet × Nat => firstSide q.1 q.2 b) (encPair M N) S := by
  let formula := (fst M N).snd'
  let bit := (snd M N).prod (const (encOut := B) b)
  exact settled_section_poly.comp (TwoTerminal.restrict_poly.comp (formula.prod bit))

private theorem second_side_poly (a b : Bool) : ComputableInPolyTime
    (fun q : Packet × (Nat × Nat) => secondSide q.1 q.2.1 q.2.2 a b) (encPair M Ends) S := by
  let formula := (fst M Ends).snd'
  let first := (snd M Ends).fst'.prod (const (encOut := B) a)
  let second := (snd M Ends).snd'.prod (const (encOut := B) b)
  let mid := TwoTerminal.restrict_poly.comp (formula.prod first)
  exact settled_section_poly.comp (TwoTerminal.restrict_poly.comp (mid.prod second))

private theorem pair_at_poly (a : Bool) : ComputableInPolyTime
    (fun q : Packet × (Nat × Nat) => pairAt q.1 q.2.1 q.2.2 a) (encPair M Ends) Pa :=
  share_poly.comp ((second_side_poly a false).prod (second_side_poly a true))

attribute [local irreducible] pairAt in
private theorem two_plan_poly : ComputableInPolyTime
    (fun q : Packet × (Nat × Nat) => twoPlan q.1 q.2) (encPair M Ends) Pl :=
  ((sumInr Pa Pp).comp ((pair_at_poly false).prod (pair_at_poly true))).of_enc_eq (fun _ => rfl)

attribute [local irreducible] firstSide in
private theorem one_plan_poly : ComputableInPolyTime
    (fun q : Packet × Nat => onePlan q.1 q.2) (encPair M N) Pl :=
  ((sumInl Pa Pp).comp (share_poly.comp ((first_side_poly false).prod (first_side_poly true)))).of_enc_eq
    (fun _ => rfl)

theorem choose_one_poly : ComputableInPolyTime chooseOne M (encOption N) :=
  findWithInput (test := fun (s : Packet) v => fitsHalves s (onePlan s v))
    ((CNF.computableInPolyTime_distinctVars N).comp (snd G C))
    (fits_poly.comp ((fst M N).prod one_plan_poly))

theorem choose_pair_poly : ComputableInPolyTime choosePair M (encOption Ends) :=
  findWithInput (test := fun (s : Packet) e => fitsHalves s (twoPlan s e))
    (pairs_poly.comp ((CNF.computableInPolyTime_distinctVars N).comp (snd G C)))
    (fits_poly.comp ((fst M Ends).prod two_plan_poly))

theorem choose_plan_poly : ComputableInPolyTime choosePlan M (encOption Pl) := by
  let second := optionMapWithInput (f := fun s e => twoPlan s e) choose_pair_poly two_plan_poly
  let first := optionElimWithInput (body := fun s v => some (onePlan s v)) choose_one_poly
    second ((optionSome Pl).comp one_plan_poly)
  exact first.of_enc_eq (fun p => by cases h : chooseOne p <;> simp [choosePlan,h])

private theorem offer_poly : ComputableInPolyTime offer M Code := by
  let guard := optionElimWithInput (body := fun (_ : Packet) p => planCode p)
    choose_plan_poly (const [value none]) (plan_code_poly.comp (snd M Pl))
  exact (optionElimWithInput (body := fun (_ : Packet) b => [value (some b)]) leaf_poly
    guard (cons' (value_poly.comp ((optionSome B).comp (snd M B))) (const []))).of_enc_eq
      (fun s => by cases h : OrdinaryBalancedBackdoor.leaf s <;> cases found : choosePlan s <;> simp [offer,h,found])

private theorem expand_poly : ComputableInPolyTime expand Code Code :=
  ((flatten Tok).comp (map (sumElim offer_poly (cons' (sumInr M Mark) (const []))))).of_enc_eq
    (fun xs => by simp [expand,List.flatMap_def]; rfl)

theorem program_poly : ComputableInPolyTime program C Code := by
  let rounds := unary_add' rounds_base (const 1)
  let start := BalancedSections.section_code_poly.comp settled_section_poly
  exact ComputableInPolyTime.iterate rounds start expand_poly code_budget_poly
    (fun f n _ => waves_bits n f)

theorem run_poly : ComputableInPolyTime run C O := BalancedSections.eval_poly.comp program_poly

def solve (tailCap : Nat) (f : Formula) : Verdict :=
  (run f).orElse (fun _ => OrdinaryBalancedPairBackdoor.solve tailCap f)

theorem solve_exact {tailCap : Nat} {f : Formula} {b : Bool} (answer : solve tailCap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases present : run f with
  | none => exact OrdinaryBalancedPairBackdoor.solve_exact (by simpa [solve,present] using answer)
  | some r => exact run_exact (present.trans (by simpa [solve,present] using answer))

theorem solve_poly (tailCap : Nat) : ComputableInPolyTime (solve tailCap) C O :=
  FourBoundary.Affine.Joint.Mixed.verdictOrElse_poly run_poly (OrdinaryBalancedPairBackdoor.solve_poly tailCap)

theorem solve_preserves_pair {tailCap : Nat} {f : Formula} {b : Bool}
    (old : OrdinaryBalancedPairBackdoor.solve tailCap f = some b) : solve tailCap f = some b := by
  cases hit : run f with
  | none => simpa [solve,hit] using old
  | some a =>
    have same : a = b := Bool.eq_iff_iff.mpr ((run_exact hit).trans (OrdinaryBalancedPairBackdoor.solve_exact old).symm)
    simp [solve,hit,same]

def decision (tailCap : Nat) (f : Formula) : Bool :=
  FiveBoundary.widthCheck f && (solve tailCap f).getD false

theorem P_eq_NP_of_total_ternary {tailCap : Nat}
    (total : ∀ f : Formula, (∀ row ∈ f,row.length ≤ 3) → ∃ answer,solve tailCap f = some answer)
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  have time : ComputableInPolyTime (decision tailCap) C B :=
    bool_and' FiveBoundary.widthCheck_poly (optionGetDWithInput (solve_poly tailCap) (const false))
  apply ThreeSAT_npComplete.P_eq_NP_of_mem_P _ enc
  refine mem_P.mpr ⟨decision tailCap,time,fun f => ?_⟩
  change ((∀ row ∈ f,row.length ≤ 3) ∧ f.Satisfiable) ↔ decision tailCap f = true
  by_cases valid : ∀ row ∈ f,row.length ≤ 3
  · obtain ⟨b,found⟩ := total f valid
    rw [and_iff_right valid]
    simpa [decision,(FiveBoundary.widthCheck_exact f).mpr valid,found] using (solve_exact found).symm
  · have bad : FiveBoundary.widthCheck f = false :=
      Bool.eq_false_of_not_eq_true (fun yes => valid ((FiveBoundary.widthCheck_exact f).mp yes))
    simp [decision,valid,bad]

#print axioms settled_section_poly
#print axioms choose_one_poly
#print axioms choose_pair_poly
#print axioms choose_plan_poly
#print axioms program_poly
#print axioms run_poly
#print axioms solve_exact
#print axioms solve_poly
#print axioms solve_preserves_pair
#print axioms P_eq_NP_of_total_ternary

end CanonicalResidual.OrdinarySettledBackdoor
