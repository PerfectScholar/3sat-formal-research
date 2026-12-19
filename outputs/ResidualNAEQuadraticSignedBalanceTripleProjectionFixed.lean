import ResidualNAEQuadraticSignedBalanceTripleProjectionSearch

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.TripleProjection.Search.Fixed

open Constraint (Balances)
open BoundaryProjection (OptionSat)
open BoundaryProjection.Closure (Pending Trial rank)
set_option maxHeartbeats 1900000
set_option maxRecDepth 18000

abbrev Rule := Balances→Trial

structure SafePlan (run : Rule) : Prop where
  exactness : ∀ rs out,run rs=some out→ (OptionSat out↔OptionSat (some rs))
  progress : ∀ orig rs out,(∀ r∈rs,RowSafe orig r)→ run rs=some (some out)→
    out.length<rs.length ∧ ∀ r∈out,RowSafe orig r

theorem plan_monotone (k : Nat) : SafePlan (plan k) :=
  ⟨plan_exact k,plan_progress k⟩

def advance (run : Rule) (s : Pending) : Pending :=
  match s with
  | none => none
  | some rs => (run rs).getD (some rs)

theorem advance_exact (run : Rule) (good : SafePlan run) (s : Pending) :
    OptionSat (advance run s)↔OptionSat s := by
  cases s with
  | none => rfl
  | some rs =>
    cases h : run rs with
    | none => simp [advance,h]
    | some out => simpa [advance,h] using good.exactness rs out h

theorem advance_strict (run : Rule) (good : SafePlan run) (s : Pending) (changed : advance run s≠s) :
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
        have len := (good.progress rs rs q (fun r rm=>Or.inl rm) h).1
        simp [advance,h,rank,len]

theorem iterate_exact (run : Rule) (good : SafePlan run) (s : Pending) (n : Nat) :
    OptionSat ((advance run)^[n] s)↔OptionSat s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (advance_exact run good _).trans ih

theorem settle (run : Rule) (good : SafePlan run) (s : Pending) (n : Nat) (enough : rank s≤n) :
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

def close (run : Rule) (rs : Balances) : Pending := (advance run)^[rs.length+1] (some rs)

theorem close_exact (run : Rule) (good : SafePlan run) (rs : Balances) :
    OptionSat (close run rs)↔OptionSat (some rs) := iterate_exact run good _ _

theorem close_fixed (run : Rule) (good : SafePlan run) (rs : Balances) :
    advance run (close run rs)=close run rs :=
  settle run good (some rs) _ (by rfl)

theorem advance_resources (run : Rule) (good : SafePlan run) (orig rs out : Balances)
    (safe : ∀ r∈rs,RowSafe orig r) (hit : advance run (some rs)=some out) :
    out.length≤rs.length ∧ ∀ r∈out,RowSafe orig r := by
  cases h : run rs with
  | none =>
    have eq : rs=out := by simpa [advance,h] using hit
    subst out
    exact ⟨le_rfl,safe⟩
  | some trialOut =>
    have eq : trialOut=some out := by simpa [advance,h] using hit
    subst trialOut
    obtain ⟨len,yes⟩ := good.progress orig rs out safe h
    exact ⟨len.le,yes⟩

theorem reachable (run : Rule) (good : SafePlan run) (rs : Balances) (n : Nat) (out : Balances)
    (hit : (advance run)^[n] (some rs)=some out) :
    out.length≤rs.length ∧ ∀ r∈out,RowSafe rs r := by
  induction n generalizing out with
  | zero =>
    have eq : rs=out := Option.some.inj hit
    subst out
    exact ⟨le_rfl,fun r rm=>Or.inl rm⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at hit
    cases h : (advance run)^[n] (some rs) with
    | none => simp [advance,h] at hit
    | some prior =>
      rw [h] at hit
      obtain ⟨len,safe⟩ := ih prior h
      obtain ⟨next,nsafe⟩ := advance_resources run good rs prior out safe hit
      exact ⟨next.trans len,nsafe⟩

#print axioms close_exact
#print axioms close_fixed
#print axioms reachable

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.TripleProjection.Search.Fixed
