import ResidualOrdinaryBalancedPairBackdoorBits

namespace CanonicalResidual.OrdinaryBalancedPairBackdoor

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.NAE.LowOccurrence (Formula)
open CanonicalResidual.NAE.LowOccurrence.NeutralWires
open CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide
open CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.BalancedSections
  (Verdict Section Token value op sectionCode cutCode boards N B C G M O Tok Code)
open OrdinaryBalancedBackdoor (Packet size separate_poly restrict_side_poly boards_poly size_poly leaf_poly rounds_base)

set_option maxRecDepth 22500
set_option maxHeartbeats 2200000
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev Ms := encList M
private abbrev S := encOption Ms
private abbrev F := encPair Ms (encPair Ms Ms)
private abbrev Pa := encSum F S
private abbrev Pp := encPair Pa Pa
private abbrev Pl := encSum Pa Pp
private abbrev Ns := encList N
private abbrev Ends := encPair N N
private abbrev Mark := encSum O B

private theorem factor_poly : ComputableInPolyTime
    (fun q : List Packet × List Packet =>
      (q.1.filter q.2.contains,q.1.filter (fun x => !q.2.contains x),q.2.filter (fun y => !q.1.contains y)))
    (encPair Ms Ms) F := by
  let Q := encPair Ms Ms
  let testR := contains (fst Q M).snd' (snd Q M)
  let testL := contains (fst Q M).fst' (snd Q M)
  exact (filterWithInput (fst Ms Ms) testR).prod
    ((filterWithInput (fst Ms Ms) (bool_not.comp testR)).prod
      (filterWithInput (snd Ms Ms) (bool_not.comp testL)))

theorem share_poly : ComputableInPolyTime (fun q : Section × Section => share q.1 q.2) (encPair S S) Pa := by
  let Q := encPair S S
  let l := fst S S
  let r := snd S S
  let both := bool_and' (optionIsSome l) (optionIsSome r)
  let found := (sumInl F S).comp (factor_poly.comp ((boards_poly.comp l).prod (boards_poly.comp r)))
  let only := optionElimWithInput (body := fun (_ : Section × Section) xs => some xs)
    l r ((optionSome Ms).comp (snd Q Ms))
  exact (both.ite found ((sumInr F S).comp only)).of_enc_eq (fun q => by
    obtain ⟨a,b⟩ := q
    cases a <;> cases b <;> rfl)

private theorem pair_boards_poly : ComputableInPolyTime pairBoards Pa Ms :=
  (sumElim (listAppend' (listAppend' (fst Ms (encPair Ms Ms)) (snd Ms (encPair Ms Ms)).fst')
    (snd Ms (encPair Ms Ms)).snd') boards_poly).of_enc_eq
      (fun p => by rcases p with ⟨a,b,c⟩ | s <;> rfl)

private theorem plan_boards_poly : ComputableInPolyTime planBoards Pl Ms :=
  (sumElim pair_boards_poly (listAppend' (pair_boards_poly.comp (fst Pa Pa))
    (pair_boards_poly.comp (snd Pa Pa)))).of_enc_eq (fun p => by rcases p with a | ⟨a,b⟩ <;> rfl)

theorem fits_poly : ComputableInPolyTime (fun q : Packet × Plan => fitsHalves q.1 q.2)
    (encPair M Pl) B := by
  let Q := encPair M Pl
  let parts := plan_boards_poly.comp (snd M Pl)
  let child := size_poly.comp (snd Q M)
  let parent := size_poly.comp (fst Q M).fst'
  exact allWithInput (test := fun (q : Packet × Plan) (b : Packet) => decide (2*size b ≤ size q.1))
    parts (unary_le' (unary_mul' (const 2) child) parent)

private theorem second_side_poly (a b : Bool) : ComputableInPolyTime
    (fun q : Packet × (Nat × Nat) => secondSide q.1 q.2.1 q.2.2 a b) (encPair M Ends) S := by
  let formula := (fst M Ends).snd'
  let first := (snd M Ends).fst'.prod (const (encOut := B) a)
  let second := (snd M Ends).snd'.prod (const (encOut := B) b)
  let mid := TwoTerminal.restrict_poly.comp (formula.prod first)
  exact separate_poly.comp (TwoTerminal.restrict_poly.comp (mid.prod second))

private theorem pair_at_poly (a : Bool) : ComputableInPolyTime
    (fun q : Packet × (Nat × Nat) => pairAt q.1 q.2.1 q.2.2 a) (encPair M Ends) Pa :=
  share_poly.comp ((second_side_poly a false).prod (second_side_poly a true))

attribute [local irreducible] pairAt in
private theorem two_plan_poly : ComputableInPolyTime
    (fun q : Packet × (Nat × Nat) => twoPlan q.1 q.2) (encPair M Ends) Pl :=
  ((sumInr Pa Pp).comp ((pair_at_poly false).prod (pair_at_poly true))).of_enc_eq (fun _ => rfl)

attribute [local irreducible] OrdinaryBalancedBackdoor.restrictSection in
private theorem one_plan_poly : ComputableInPolyTime
    (fun q : Packet × Nat => onePlan q.1 q.2) (encPair M N) Pl :=
  ((sumInl Pa Pp).comp (share_poly.comp ((restrict_side_poly false).prod (restrict_side_poly true)))).of_enc_eq
    (fun _ => rfl)

theorem pairs_poly : ComputableInPolyTime pairs Ns (encList Ends) := by
  let Q := encPair Ns N
  let less := binary_lt' (fst Q N).snd' (snd Q N)
  let compatible := filterWithInput (test := fun (q : List Nat × Nat) v => decide (q.2 < v)) (fst Ns N) less
  let attach := mapWithInput (f := fun (q : List Nat × Nat) v => (q.2,v))
    compatible ((fst Q N).snd'.prod (snd Q N))
  let collect := mapWithInput (f := fun (xs : List Nat) u => (xs.filter (fun v => decide (u < v))).map (u,·))
    id' attach
  exact ((flatten Ends).comp collect).of_enc_eq (fun xs => by simp [pairs,List.flatMap_def])

theorem choose_pair_poly : ComputableInPolyTime choosePair M (encOption Ends) :=
  findWithInput (test := fun (s : Packet) e => fitsHalves s (twoPlan s e))
    (pairs_poly.comp ((CNF.computableInPolyTime_distinctVars N).comp (snd G C)))
    (fits_poly.comp ((fst M Ends).prod two_plan_poly))

theorem choose_plan_poly : ComputableInPolyTime choosePlan M (encOption Pl) := by
  let second := optionMapWithInput (f := fun s e => twoPlan s e) choose_pair_poly two_plan_poly
  let first := optionElimWithInput (body := fun s v => some (onePlan s v)) OrdinaryBalancedBackdoor.choose_poly
    second ((optionSome Pl).comp one_plan_poly)
  exact first.of_enc_eq (fun p => by cases h : OrdinaryBalancedBackdoor.choose p <;> simp [choosePlan,h])

attribute [local irreducible] sectionCode cutCode in
private theorem pair_code_poly : ComputableInPolyTime pairCode Pa Code := by
  let a := fst Ms (encPair Ms Ms)
  let b := (snd Ms (encPair Ms Ms)).fst'
  let c := (snd Ms (encPair Ms Ms)).snd'
  let rest := BalancedSections.cut_code_poly.comp
    (((optionSome Ms).comp b).prod ((optionSome Ms).comp c))
  let common := BalancedSections.section_code_poly.comp ((optionSome Ms).comp a)
  let factored := listAppend' (listAppend' common rest) (const (encIn := F) [op false])
  exact (sumElim factored BalancedSections.section_code_poly).of_enc_eq
    (fun p => by rcases p with ⟨a,b,c⟩ | s <;> rfl)

theorem plan_code_poly : ComputableInPolyTime planCode Pl Code := by
  let two := listAppend' (listAppend' (pair_code_poly.comp (fst Pa Pa)) (pair_code_poly.comp (snd Pa Pa)))
    (const (encIn := Pp) [op true])
  exact (sumElim pair_code_poly two).of_enc_eq (fun p => by rcases p with a | ⟨a,b⟩ <;> rfl)

theorem value_poly : ComputableInPolyTime value O Tok :=
  (sumInr M Mark).comp (sumInl O B)

private theorem offer_poly : ComputableInPolyTime offer M Code := by
  let guard := optionElimWithInput (body := fun (_ : Packet) p => planCode p)
    choose_plan_poly (const [value none]) (plan_code_poly.comp (snd M Pl))
  exact (optionElimWithInput (body := fun (_ : Packet) b => [value (some b)]) leaf_poly
    guard (cons' (value_poly.comp ((optionSome B).comp (snd M B))) (const []))).of_enc_eq
      (fun s => by cases h : OrdinaryBalancedBackdoor.leaf s <;> cases found : choosePlan s <;> simp [offer,h,found])

private theorem expand_poly : ComputableInPolyTime expand Code Code :=
  ((flatten Tok).comp (map (sumElim offer_poly (cons' (sumInr M Mark) (const []))))).of_enc_eq
    (fun xs => by simp [expand,List.flatMap_def]; rfl)

theorem code_budget_poly : PolyBounded (fun f : Formula => (C f).length) codeBudget := by
  have n : PolyBounded (fun f : Formula => (C f).length) (fun f => f.distinctVars.length) := by
    simpa only [encUnary_apply,List.length_replicate] using rounds_base.polyBounded_length
  have n1 := n.add (.const 1)
  have envelope := (PolyBounded.const 20).mul ((n1.mul n1).mul n1)
  have w : PolyBounded (fun f : Formula => (C f).length) rootBudget := by
    apply envelope.mono
    intro f
    apply Nat.mul_le_mul_left
    have one : 1 ≤ f.distinctVars.length+1 := by omega
    have step : f.distinctVars.length ≤ f.distinctVars.length+1 := Nat.le_succ _
    exact max_le (Nat.mul_le_mul (Nat.mul_le_mul one one) one) (Nat.mul_le_mul (Nat.mul_le_mul step step) step)
  have payload := (PolyBounded.self : PolyBounded (fun f : Formula => (C f).length) _).add (.const 4)
  exact w.mul (((PolyBounded.const 2).mul payload).add (.const 1))

theorem program_poly : ComputableInPolyTime program C Code := by
  let rounds := unary_add' rounds_base (const 1)
  let start := BalancedSections.section_code_poly.comp separate_poly
  exact ComputableInPolyTime.iterate rounds start expand_poly code_budget_poly
    (fun f n _ => waves_bits n f)

theorem run_poly : ComputableInPolyTime run C O := BalancedSections.eval_poly.comp program_poly

def solve (tailCap : Nat) (f : Formula) : Verdict :=
  (run f).orElse (fun _ => OrdinaryBalancedBackdoor.solve tailCap f)

theorem solve_exact {tailCap : Nat} {f : Formula} {b : Bool} (answer : solve tailCap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases present : run f with
  | none => exact OrdinaryBalancedBackdoor.solve_exact (by simpa [solve,present] using answer)
  | some r => exact run_exact (present.trans (by simpa [solve,present] using answer))

theorem solve_poly (tailCap : Nat) : ComputableInPolyTime (solve tailCap) C O :=
  FourBoundary.Affine.Joint.Mixed.verdictOrElse_poly run_poly (OrdinaryBalancedBackdoor.solve_poly tailCap)

#print axioms share_poly
#print axioms choose_pair_poly
#print axioms choose_plan_poly
#print axioms program_poly
#print axioms run_poly
#print axioms solve_exact
#print axioms solve_poly

end CanonicalResidual.OrdinaryBalancedPairBackdoor
