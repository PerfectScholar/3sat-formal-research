import ResidualOrdinaryBalancedBackdoorBits

namespace CanonicalResidual.OrdinaryBalancedBackdoor

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.NAE.LowOccurrence (Formula)
open CanonicalResidual.NAE.LowOccurrence.NeutralWires
open CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide
open CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.BalancedSections
  (Verdict Section Cut Token value sectionCode cutCode boards cutBoards N B K L R C G M O Tok Code)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceBackdoor
  (attempt_poly fromSAT from_sat_exact from_sat_poly)

set_option maxRecDepth 22500
set_option maxHeartbeats 1800000
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev Ms := encList M
private abbrev S := encOption Ms
private abbrev Cs := encPair S S
private abbrev Mark := encSum O B

private theorem packet_poly : ComputableInPolyTime packet C M :=
  (const (encOut := G) []).prod id'

private theorem groups_poly : ComputableInPolyTime ResidualProduct.groups C (encList K) :=
  TwoTerminal.SignedIncidence.Components.discover_poly.comp
    (id'.prod (CNF.computableInPolyTime_distinctVars N))

theorem parts_poly : ComputableInPolyTime parts C Ms :=
  mapWithInput (f := fun f h => packet (TwoTerminal.localRows f h)) groups_poly
    (packet_poly.comp TwoTerminal.localRows_poly)

theorem separate_poly : ComputableInPolyTime separate C S := by
  have rowTest : ComputableInPolyTime (fun p : Formula × Clause Nat => !p.2.isEmpty) (encPair C R) B :=
    bool_not.comp ((listIsEmpty' L).comp (snd C R))
  let good := allWithInput (test := fun (_ : Formula) (r : Clause Nat) => !r.isEmpty) (id' (encIn := C)) rowTest
  exact good.ite ((optionSome Ms).comp parts_poly) (const none)

theorem restrict_side_poly (bit : Bool) :
    ComputableInPolyTime (fun q : Packet × Nat => restrictSection q.1 q.2 bit) (encPair M N) S := by
  let formula := (fst M N).snd'
  let lit := (snd M N).prod (const (encOut := B) bit)
  exact separate_poly.comp (TwoTerminal.restrict_poly.comp (formula.prod lit))

attribute [local irreducible] restrictSection in
theorem cut_poly : ComputableInPolyTime (fun q : Packet × Nat => cut q.1 q.2) (encPair M N) Cs :=
  ((restrict_side_poly false).prod (restrict_side_poly true)).of_enc_eq (fun _ => rfl)

theorem boards_poly : ComputableInPolyTime boards S Ms :=
  optionGetDWithInput id' (const [])

theorem size_poly : ComputableInPolyTime size M U :=
  (length_list N).comp ((CNF.computableInPolyTime_distinctVars N).comp (snd G C))

private theorem balanced_poly : ComputableInPolyTime (fun p : Packet × Cut => balanced p.1 p.2)
    (encPair M Cs) B := by
  let Q := encPair M Cs
  let data := snd M Cs
  let all := (listAppend' (boards_poly.comp (fst S S)) (boards_poly.comp (snd S S))).comp data
  let child := size_poly.comp (snd Q M)
  let parent := size_poly.comp (fst Q M).fst'
  exact allWithInput (test := fun (q : Packet × Cut) (b : Packet) => decide (2*size b ≤ size q.1))
    all (unary_le' (unary_mul' (const 2) child) parent)

theorem choose_poly : ComputableInPolyTime choose M (encOption N) :=
  findWithInput (test := fun (s : Packet) v => balanced s (cut s v))
    ((CNF.computableInPolyTime_distinctVars N).comp (snd G C))
    (balanced_poly.comp ((fst M N).prod cut_poly))

theorem leaf_poly : ComputableInPolyTime leaf M O := attempt_poly.comp (snd G C)

private theorem value_poly : ComputableInPolyTime value O Tok :=
  (sumInr M Mark).comp (sumInl O B)

private theorem offer_poly : ComputableInPolyTime offer M Code := by
  let guard := optionElimWithInput (body := fun s v => cutCode (cut s v))
    choose_poly (const [value none]) (BalancedSections.cut_code_poly.comp cut_poly)
  exact (optionElimWithInput (body := fun (_ : Packet) b => [value (some b)]) leaf_poly
    guard (cons' (value_poly.comp ((optionSome B).comp (snd M B))) (const []))).of_enc_eq
      (fun s => by cases h : leaf s <;> cases found : choose s <;> simp [offer,h,found])

private theorem expand_poly : ComputableInPolyTime expand Code Code :=
  ((flatten Tok).comp (map (sumElim offer_poly (cons' (sumInr M Mark) (const []))))).of_enc_eq
    (fun xs => by simp [expand,List.flatMap_def]; rfl)

theorem rounds_base : ComputableInPolyTime (fun f : Formula => f.distinctVars.length) C U :=
  (length_list N).comp (CNF.computableInPolyTime_distinctVars N)

private theorem code_budget_poly : PolyBounded (fun f : Formula => (C f).length) codeBudget := by
  have n : PolyBounded (fun f : Formula => (C f).length) (fun f => f.distinctVars.length) := by
    simpa only [encUnary_apply,List.length_replicate] using rounds_base.polyBounded_length
  have n1 := n.add (.const 1)
  have envelope := (PolyBounded.const 12).mul (n1.mul n1)
  have w : PolyBounded (fun f : Formula => (C f).length) rootBudget := by
    apply envelope.mono
    intro f
    apply Nat.mul_le_mul_left
    have one : 1 ≤ f.distinctVars.length+1 := by omega
    exact max_le (Nat.mul_le_mul one one) (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _))
  have payload := (PolyBounded.self : PolyBounded (fun f : Formula => (C f).length) _).add (.const 4)
  exact w.mul (((PolyBounded.const 2).mul payload).add (.const 1))

theorem program_poly : ComputableInPolyTime program C Code := by
  let rounds := unary_add' rounds_base (const 1)
  let start := BalancedSections.section_code_poly.comp separate_poly
  exact ComputableInPolyTime.iterate rounds start expand_poly code_budget_poly
    (fun f n _ => waves_bits n f)

theorem run_poly : ComputableInPolyTime run C O := BalancedSections.eval_poly.comp program_poly

def solve (tailCap : Nat) (f : Formula) : Verdict := (run f).orElse (fun _ => fromSAT tailCap f)

theorem solve_exact {tailCap : Nat} {f : Formula} {b : Bool} (answer : solve tailCap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases present : run f with
  | none => exact from_sat_exact (by simpa [solve,present] using answer)
  | some r => exact run_exact (present.trans (by simpa [solve,present] using answer))

theorem solve_poly (tailCap : Nat) : ComputableInPolyTime (solve tailCap) C O :=
  FourBoundary.Affine.Joint.Mixed.verdictOrElse_poly run_poly (from_sat_poly tailCap)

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

#print axioms parts_poly
#print axioms cut_poly
#print axioms choose_poly
#print axioms program_poly
#print axioms run_poly
#print axioms solve_exact
#print axioms solve_poly
#print axioms P_eq_NP_of_total_ternary

end CanonicalResidual.OrdinaryBalancedBackdoor
