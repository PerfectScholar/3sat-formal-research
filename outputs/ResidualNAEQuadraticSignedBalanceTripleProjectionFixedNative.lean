import ResidualNAEQuadraticSignedBalanceTripleProjectionFixed
import ResidualNAEQuadraticSignedBalanceTripleProjectionSearchNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.TripleProjection.Search.Fixed

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Constraint (Balances encBalances encVertices)
open BoundaryProjection (OptionSat)
open BoundaryProjection.Closure (Pending Trial)
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

private abbrev R := encVertices
private abbrev RS := encBalances
private abbrev O := encOption RS
private abbrev U := encOption O
private abbrev B := encBool
private abbrev OB := encOption B

theorem advance_poly (run : Rule) (native : ComputableInPolyTime run RS U) :
    ComputableInPolyTime (advance run) O O := by
  let next := optionGetDWithInput native ((optionSome RS).comp id')
  refine (optionElimWithInput (body:=fun (_ : Pending) rs=>advance run (some rs)) id'
    (const (encOut:=O) none) (next.comp (snd O RS))).of_enc_eq ?_
  intro s
  cases s <;> rfl

def cap (rs : Balances) : Nat := bankCap rs+1

theorem cap_poly : PolyBounded (fun rs : Balances=>(RS rs).length) cap :=
  bank_cap_poly.add (.const 1)

theorem cap_reachable (run : Rule) (good : SafePlan run) (rs : Balances) (n : Nat) :
    (O ((advance run)^[n] (some rs))).length≤cap rs := by
  cases h : (advance run)^[n] (some rs) with
  | none => simp [O,cap]
  | some out =>
    obtain ⟨len,safe⟩ := reachable run good rs n out h
    have bound := bank_bits rs out len safe
    change (RS out).length≤bankCap rs at bound
    simp only [O,encOption_some,List.length_cons,cap]
    omega

theorem close_poly (run : Rule) (good : SafePlan run) (native : ComputableInPolyTime run RS U) :
    ComputableInPolyTime (close run) RS O := by
  let count := unary_add' (length_list R) (const 1)
  let init := (optionSome RS).comp (id' (encIn:=RS))
  exact iterateWith (step:=fun (_ : Balances) s=>advance run s) (id' (encIn:=RS)) count init
    ((advance_poly run native).comp (snd RS O)) cap_poly (fun rs i _=>cap_reachable run good rs i)

def jointPlan (k : Nat) (rs : Balances) : Trial :=
  (BoundaryProjection.Closure.plan k rs).orElse fun _=>plan k rs

theorem pair_progress (k : Nat) (orig rs out : Balances)
    (safe : ∀ r∈rs,RowSafe orig r) (hit : BoundaryProjection.Closure.plan k rs=some (some out)) :
    out.length<rs.length ∧ ∀ r∈out,RowSafe orig r := by
  obtain ⟨p,pm,ht⟩ := BoundaryProjection.Closure.plan_origin k rs (some out) hit
  have names := BoundaryProjection.Closure.candidate_support rs p pm
  refine ⟨(BoundaryProjection.Closure.trial_some k rs p out ht).1,?_⟩
  have pinSafe (b : Bool) : RowSafe orig (ModFour.pinRow (p,b)) := by
    refine Or.inr ⟨by simp [ModFour.pinRow],?_⟩
    intro l lm
    simp only [ModFour.pinRow,List.mem_cons,List.not_mem_nil,or_false] at lm
    rcases lm with rfl|rfl
    · exact safe_support orig rs safe names.1
    · exact safe_support orig rs safe names.2
  intro r rm
  rcases BoundaryProjection.Closure.trial_row k rs p out ht rm with before|rfl|rfl
  · exact safe r before
  · exact pinSafe false
  · exact pinSafe true

theorem joint_monotone (k : Nat) : SafePlan (jointPlan k) := by
  constructor
  · intro rs out hit
    cases h : BoundaryProjection.Closure.plan k rs with
    | none => exact plan_exact k rs out (by simpa [jointPlan,h] using hit)
    | some q =>
      have eq : q=out := by simpa [jointPlan,h] using hit
      subst q
      obtain ⟨p,_,hp⟩ := BoundaryProjection.Closure.plan_origin k rs out h
      exact BoundaryProjection.Closure.trial_exact k rs p out hp
  · intro orig rs out safe hit
    cases h : BoundaryProjection.Closure.plan k rs with
    | none => exact plan_progress k orig rs out safe (by simpa [jointPlan,h] using hit)
    | some q =>
      have eq : q=some out := by simpa [jointPlan,h] using hit
      subst q
      exact pair_progress k orig rs out safe h

theorem joint_poly (k : Nat) : ComputableInPolyTime (jointPlan k) RS U := by
  refine (optionElimWithInput (body:=fun (_ : Balances) out=>some out)
    (BoundaryProjection.Closure.plan_poly k) (plan_poly k) ((optionSome O).comp (snd RS O))).of_enc_eq ?_
  intro rs
  cases h : BoundaryProjection.Closure.plan k rs <;> simp [jointPlan,h]

def solve (k : Nat) (s : Feedback.State) : Option Bool :=
  BoundaryProjection.Closure.decidePending k (close (jointPlan k) (Components.prepare (Gram.rows s)))

theorem solve_exact (k : Nat) (s : Feedback.State) (b : Bool) (hit : solve k s=some b) :
    b=true↔∃ a,Feedback.Models s a :=
  (BoundaryProjection.Closure.decide_pending_exact k _ b hit).trans
    ((close_exact _ (joint_monotone k) _).trans (exists_congr (fun a=>
      (Components.prepare_exact (Gram.rows s) a).trans (Gram.models_rows s a))))

theorem solve_poly (k : Nat) : ComputableInPolyTime (solve k) Feedback.encState OB :=
  (BoundaryProjection.Closure.decide_pending_poly k).comp
    ((close_poly _ (joint_monotone k) (joint_poly k)).comp (Components.prepare_poly.comp Gram.rows_poly))

#print axioms cap_reachable
#print axioms close_poly
#print axioms joint_monotone
#print axioms joint_poly
#print axioms solve_exact
#print axioms solve_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.TripleProjection.Search.Fixed
