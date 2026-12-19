import ResidualNAEQuadraticSignedBalanceFourPortSearchNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.FourPortProjection.Search.Fixed

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Constraint (Balances encBalances encVertices)
open BoundaryProjection (OptionSat)
open BoundaryProjection.Closure (Pending Trial rank)
open TripleProjection.Search.Fixed (advance)
abbrev closeBanks := TripleProjection.Search.Fixed.close
open Growth (Bounded initialWidth initialBits)
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

theorem advance_exact (run : Rule) (good : BoundedPlan run) (s : Pending) :
    OptionSat (advance run s)↔OptionSat s := by
  cases s with
  | none => rfl
  | some rs =>
    cases h : run rs with
    | none => simp [advance,h]
    | some out => simpa [advance,h] using good.exactness rs out h

theorem advance_strict (run : Rule) (good : BoundedPlan run) (s : Pending) (changed : advance run s≠s) :
    rank (advance run s)<rank s := by
  cases s with
  | none => exact (changed rfl).elim
  | some rs =>
    cases h : run rs with
    | none => exact (changed (by simp [advance,h])).elim
    | some out =>
      cases out with
      | none => simp [advance,h,rank]
      | some q =>
        have short := good.progress rs q h
        simp [advance,h,rank,short]

theorem iterate_exact (run : Rule) (good : BoundedPlan run) (s : Pending) (n : Nat) :
    OptionSat ((advance run)^[n] s)↔OptionSat s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (advance_exact run good _).trans ih

theorem settle (run : Rule) (good : BoundedPlan run) (s : Pending) (n : Nat) (enough : rank s≤n) :
    advance run ((advance run)^[n] s)=(advance run)^[n] s := by
  induction n generalizing s with
  | zero =>
    change advance run s=s
    by_contra changed
    have lt := advance_strict run good s changed
    omega
  | succ n ih =>
    by_cases fixed : advance run s=s
    · rw [Function.iterate_fixed fixed _]
      exact fixed
    · rw [Function.iterate_succ_apply]
      exact ih (advance run s) (by have := advance_strict run good s fixed; omega)

theorem close_exact (run : Rule) (good : BoundedPlan run) (rs : Balances) :
    OptionSat (closeBanks run rs)↔OptionSat (some rs) := iterate_exact run good _ _

theorem close_fixed (run : Rule) (good : BoundedPlan run) (rs : Balances) :
    advance run (closeBanks run rs)=closeBanks run rs :=
  settle run good (some rs) _ (by rfl)

theorem advance_resources (run : Rule) (good : BoundedPlan run) (rs out : Balances)
    (w b : Nat) (safe : Bounded w b rs) (width : 5≤w) (zero : (encNat 0).length≤b)
    (hit : advance run (some rs)=some out) :
    out.length≤rs.length ∧ Bounded w (b+Growth.delta) out := by
  cases h : run rs with
  | none =>
    have eq : rs=out := by simpa [advance,h] using hit
    subst out
    exact ⟨le_rfl,Growth.weaken safe le_rfl (Nat.le_add_right _ _)⟩
  | some trialOut =>
    have eq : trialOut=some out := by simpa [advance,h] using hit
    subst trialOut
    exact ⟨(good.progress rs out h).le,good.resources rs out w b safe width zero h⟩

theorem reachable (run : Rule) (good : BoundedPlan run) (rs : Balances) (n : Nat) (out : Balances)
    (hit : (advance run)^[n] (some rs)=some out) :
    out.length≤rs.length ∧ Bounded (initialWidth rs) (initialBits rs+n*Growth.delta) out := by
  induction n generalizing out with
  | zero =>
    have eq : rs=out := Option.some.inj hit
    subst out
    exact ⟨le_rfl,by simpa using Growth.initial_bounded rs⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at hit
    cases h : (advance run)^[n] (some rs) with
    | none => simp [advance,h] at hit
    | some prior =>
      rw [h] at hit
      obtain ⟨len,safe⟩ := ih prior h
      obtain ⟨next,nsafe⟩ := advance_resources run good prior out _ _ safe
        (original_width rs) ((original_zero rs).trans (Nat.le_add_right _ _)) hit
      exact ⟨next.trans len,by simpa [Nat.succ_mul,Nat.add_assoc] using nsafe⟩

private abbrev RS := encBalances
private abbrev R := encVertices
private abbrev O := encOption RS
private abbrev U := encOption O
private abbrev OB := encOption encBool

def cap (rs : Balances) : Nat := bankCap rs+1

theorem cap_poly : PolyBounded (fun rs : Balances=>(RS rs).length) cap :=
  bank_cap_poly.add (.const 1)

theorem cap_reachable (run : Rule) (good : BoundedPlan run) (rs : Balances) (n : Nat)
    (limit : n≤rs.length+1) : (O ((advance run)^[n] (some rs))).length≤cap rs := by
  cases h : (advance run)^[n] (some rs) with
  | none => simp [O,cap]
  | some out =>
    obtain ⟨len,safe⟩ := reachable run good rs n out h
    have size : rs.length≤(encBalances rs).length := length_le_length_encList R rs
    have lt : n≤ initialBits rs := by unfold initialBits; omega
    have hbits : initialBits rs+n*Growth.delta≤horizonBits rs :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ lt) _
    have bound := Growth.bank_bits out (initialWidth rs) (horizonBits rs) (RS rs).length
      (Growth.weaken safe le_rfl hbits) (len.trans (show rs.length≤(RS rs).length from size))
    change (RS out).length≤bankCap rs at bound
    simp only [O,encOption_some,List.length_cons,cap]
    omega

theorem close_poly (run : Rule) (good : BoundedPlan run) (native : ComputableInPolyTime run RS U) :
    ComputableInPolyTime (closeBanks run) RS O := by
  let count := unary_add' (length_list R) (const 1)
  let init := (optionSome RS).comp (id' (encIn:=RS))
  exact iterateWith (step:=fun (_ : Balances) s=>advance run s) (id' (encIn:=RS)) count init
    ((TripleProjection.Search.Fixed.advance_poly run native).comp (snd RS O)) cap_poly
      (fun rs i hi=>cap_reachable run good rs i hi)

def solve (k : Nat) (s : Feedback.State) : Option Bool :=
  BoundaryProjection.Closure.decidePending k (closeBanks (jointPlan k) (Components.prepare (Gram.rows s)))

theorem solve_exact (k : Nat) (s : Feedback.State) (b : Bool) (hit : solve k s=some b) :
    b=true↔∃ a,Feedback.Models s a :=
  (BoundaryProjection.Closure.decide_pending_exact k _ b hit).trans
    ((close_exact _ (joint_good k) _).trans (exists_congr (fun a=>
      (Components.prepare_exact (Gram.rows s) a).trans (Gram.models_rows s a))))

theorem solve_poly (k : Nat) : ComputableInPolyTime (solve k) Feedback.encState OB :=
  (BoundaryProjection.Closure.decide_pending_poly k).comp
    ((close_poly _ (joint_good k) (joint_poly k)).comp (Components.prepare_poly.comp Gram.rows_poly))

#print axioms close_exact
#print axioms close_fixed
#print axioms reachable
#print axioms cap_reachable
#print axioms close_poly
#print axioms solve_exact
#print axioms solve_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.FourPortProjection.Search.Fixed
