import ResidualAffinePhaseMaskGramDifference

/-! When both sides span the same affine envelope, adding more levels of
alternating affine set difference on that envelope cannot help. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open Cofactor (Assignment)

def Spans (H : Equations) (S : Assignment → Prop) : Prop :=
  ∀ F : Equations, (∀ a, H.Holds a → S a → F.Holds a) → Nested F H

def alternates : List Equations → Assignment → Prop
  | [],_ => False
  | F::rest,a => F.Holds a ∧ ¬ alternates rest a

theorem alternating_barrier {H : Equations} (live : XORSAT.Satisfiable H)
    (levels : List Equations) (S : Assignment → Prop)
    (support : Spans H S) (missing : Spans H (fun a => ¬ S a)) :
    ¬ ∀ a, H.Holds a → (alternates levels a ↔ S a) := by
  classical
  induction levels generalizing S with
  | nil =>
    intro law
    let dead : Equations := [⟨[],true⟩]
    have contain : Nested dead H := support dead fun a on sat => ((law a on).mpr sat).elim
    obtain ⟨a,on⟩ := live
    have impossible := contain a on
    simp [dead,AffineSystem.Holds,AffineEquation.Holds,Bool.zero_eq_false] at impossible
  | cons first rest ih =>
    intro law
    have filled : Nested first H := support first fun a on sat => ((law a on).mpr sat).1
    apply ih (fun a => ¬ S a) missing
    · intro F ext
      exact support F fun a on sat => ext a on fun no => no sat
    · intro a on
      have part := law a on
      simp only [alternates,filled a on,true_and] at part
      tauto

theorem equal_hulls_bar_alternation {ts : Table} {H K : Equations}
    (indicatorTable : ∀ a : Assignment, value a ts = 0 ∨ value a ts = 1)
    (outer : Support.hull ts = some H) (inner : Support.hull (defect (ts,(H,1))) = some K)
    (same : ∀ a, H.Holds a ↔ K.Holds a) (levels : List Equations) :
    ¬ ∀ a, H.Holds a → (alternates levels a ↔ value a ts ≠ 0) := by
  obtain ⟨closed,least,live⟩ := Support.hull_exact outer
  have support : Spans H (fun a => value a ts ≠ 0) :=
    fun F contains => least F fun a nz => contains a (closed a nz) nz
  have inside : Support.Closed (defect (ts,(H,1)),H) := defect_scope closed
  have missing : Spans H (fun a => ¬ value a ts ≠ 0) := by
    intro F includes
    have defectClosed : Support.Closed (defect (ts,(H,1)),F) := by
      intro a nz
      have h := inside a nz
      apply includes a h
      intro also
      have yes := (indicatorTable a).resolve_left also
      have z : value a (defect (ts,(H,1))) = 0 := by
        rw [defect_value]
        simp [indicator,h,yes]
      exact nz z
    exact fun a on => (Support.hull_exact inner).2.1 F defectClosed a ((same a).mp on)
  exact alternating_barrier live levels _ support missing

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference
