import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullCenteredRestriction

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Centered.Restriction

open Cslib.Logic.PL Cslib.Complexity
open Gram (Vector)
open Direction (TallyRow TallyRows TallyState)
open TallyBank (ValidState)
set_option maxHeartbeats 2200000

abbrev Context := Nat×Energy

def context (ps : Reports) : Context := (origin ps,raw ps)

def askWith (k : Nat) (ctx : Context) (r : TallyRow) (t : Int) : Option Bool :=
  oracle k (Budget.normalize (force ctx.2 (targetVector ctx.1 r t)))

theorem ask_with_exact (k : Nat) (ps : Reports) (r : TallyRow) (t : Int) :
    askWith k (context ps) r t=ask k ps r t := rfl

def restrictRow (k : Nat) (ctx : Context) (r : TallyRow) : TallyRow :=
  (r.1,r.2.filter fun t=>askWith k ctx r t != some false)

theorem restrict_sublist (k : Nat) (ctx : Context) (r : TallyRow) : (restrictRow k ctx r).2.Sublist r.2 :=
  List.filter_sublist

def refine (k cap : Nat) (s : TallyState) : TallyState :=
  let ctx := context (reports cap s)
  (s.1,s.2.map (restrictRow k ctx))

theorem refine_valid (k cap : Nat) (s : TallyState) (valid : ValidState cap s) : ValidState cap (refine k cap s) := by
  intro r rm
  obtain ⟨q,qm,rfl⟩ := List.mem_map.mp rm
  exact valid q qm

theorem refine_exact (k cap : Nat) (s : TallyState) (valid : ValidState cap s) (a : Nat→Bool) :
    Direction.Models (refine k cap s) a↔Direction.Models s a := by
  let ctx := context (reports cap s)
  constructor
  · intro fit
    refine ⟨fit.1,?_⟩
    intro r rm
    have after : Direction.Holds a (restrictRow k ctx r) :=
      fit.2 _ (List.mem_map_of_mem rm)
    change Gram.read a r.1∈(restrictRow k ctx r).2 at after
    exact (restrict_sublist k ctx r).subset after
  · intro fit
    refine ⟨fit.1,?_⟩
    intro q qm
    obtain ⟨r,rm,rfl⟩ := List.mem_map.mp qm
    change Gram.read a r.1∈r.2.filter (fun t=>askWith k ctx r t != some false)
    apply List.mem_filter.mpr
    refine ⟨fit.2 r rm,?_⟩
    apply bne_iff_ne.mpr
    intro bad
    have no : ask k (reports cap s) r (Gram.read a r.1)=some false :=
      (ask_with_exact k _ _ _).symm.trans bad
    exact ask_reject_sound k cap s valid r rm _ no a fit rfl

def volume (rs : TallyRows) : Nat := (rs.map fun r=>r.2.length).sum

theorem restrict_volume (k : Nat) (ctx : Context) (rs : TallyRows) :
    volume (rs.map (restrictRow k ctx))≤volume rs ∧
      (volume (rs.map (restrictRow k ctx))=volume rs → rs.map (restrictRow k ctx)=rs) := by
  induction rs with
  | nil => exact ⟨Nat.le_refl _,fun _=>rfl⟩
  | cons r rs ih =>
    have head := restrict_sublist k ctx r
    have hlen := head.length_le
    refine ⟨?_,?_⟩
    · change (restrictRow k ctx r).2.length+volume (rs.map (restrictRow k ctx))≤r.2.length+volume rs
      omega
    · intro eq
      change (restrictRow k ctx r).2.length+volume (rs.map (restrictRow k ctx))=r.2.length+volume rs at eq
      have len : (restrictRow k ctx r).2.length=r.2.length := by omega
      have tail : volume (rs.map (restrictRow k ctx))=volume rs := by omega
      have same : restrictRow k ctx r=r := Prod.ext rfl (head.eq_of_length len)
      exact congrArg₂ List.cons same (ih.2 tail)

theorem refine_volume (k cap : Nat) (s : TallyState) : volume (refine k cap s).2≤volume s.2 :=
  (restrict_volume k (context (reports cap s)) s.2).1

theorem refine_strict (k cap : Nat) (s : TallyState) (diff : refine k cap s≠s) :
    volume (refine k cap s).2<volume s.2 := by
  have prior := restrict_volume k (context (reports cap s)) s.2
  exact lt_of_le_of_ne prior.1 (fun eq=>diff (Prod.ext rfl (prior.2 eq)))

theorem fixed_after (k cap n : Nat) (s : TallyState) (room : volume s.2<n) :
    refine k cap ((refine k cap)^[n] s)=((refine k cap)^[n] s) := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    by_cases h : refine k cap s=s
    · rw [Function.iterate_fixed h]; exact h
    · have smaller := refine_strict k cap s h
      rw [Function.iterate_succ_apply]
      exact ih _ (by omega)

def close (k cap : Nat) (s : TallyState) : TallyState :=
  ((refine k cap)^[volume s.2+1] s)

theorem iterate_valid (k cap n : Nat) (s : TallyState) (valid : ValidState cap s) :
    ValidState cap ((refine k cap)^[n] s) := by
  induction n with
  | zero => exact valid
  | succ n ih => rw [Function.iterate_succ_apply']; exact refine_valid k cap _ ih

theorem iterate_exact (k cap n : Nat) (s : TallyState) (valid : ValidState cap s) (a : Nat→Bool) :
    Direction.Models ((refine k cap)^[n] s) a↔Direction.Models s a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (refine_exact k cap _ (iterate_valid k cap n s valid) a).trans ih

theorem close_valid (k cap : Nat) (s : TallyState) (valid : ValidState cap s) : ValidState cap (close k cap s) :=
  iterate_valid k cap _ s valid

theorem close_exact (k cap : Nat) (s : TallyState) (valid : ValidState cap s) (a : Nat→Bool) :
    Direction.Models (close k cap s) a↔Direction.Models s a :=
  iterate_exact k cap _ s valid a

theorem close_fixed (k cap : Nat) (s : TallyState) : refine k cap (close k cap s)=close k cap s :=
  fixed_after k cap _ s (Nat.lt_succ_self _)

def solveClosed (k cap : Nat) (s : TallyState) : Option Bool := Centered.solve k cap (close k cap s)

def solve (k cap : Nat) (s : TallyState) : Option Bool :=
  (solveClosed k cap s).orElse (fun _=>Centered.solve k cap s)

theorem solve_closed_exact (k cap : Nat) (s : TallyState) (valid : ValidState cap s) (b : Bool)
    (hit : solveClosed k cap s=some b) : b=true↔∃ a,Direction.Models s a :=
  (Centered.solve_exact k cap _ (close_valid k cap s valid) b hit).trans (exists_congr (close_exact k cap s valid))

theorem solve_exact (k cap : Nat) (s : TallyState) (valid : ValidState cap s) (b : Bool)
    (hit : solve k cap s=some b) : b=true↔∃ a,Direction.Models s a := by
  cases h : solveClosed k cap s with
  | none => exact Centered.solve_exact k cap s valid b (by simpa [solve,h] using hit)
  | some c =>
    have eq : c=b := by simpa [solve,h] using hit
    subst c
    exact solve_closed_exact k cap s valid b h

#print axioms refine_valid
#print axioms refine_exact
#print axioms refine_strict
#print axioms close_exact
#print axioms close_fixed
#print axioms solve_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Centered.Restriction
