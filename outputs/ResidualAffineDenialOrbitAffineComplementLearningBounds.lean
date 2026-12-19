import ResidualAffineDenialOrbitAffineComplement
import ResidualAffineDenialOrbitPeriodReclassifyMeasure

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open AffineCoverLeaf (Query)
open AffineClauseVolume (Covered)
open CollectiveCover (Fiber)

set_option maxRecDepth 18500
set_option maxHeartbeats 3900000

def allowance (t : Table) : Nat := t.1.length + 1

private theorem chart_head_sublist (q : Query) :
    (table q).1.Sublist (zeroRows (q.2.headD [])).reverse :=
  AffineRelativeBasis.select_sublist ..

private theorem table_good (q : Query) : PeriodQuotient.Good (table q) := by
  refine ⟨List.nodup_dedup _,?_⟩
  intro w h
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp h)
  simp [wordOf,table]

private theorem head_render_cases (t : Table) :
    (PeriodQuotient.render t).headD [] = [] ∨
      ∃ w, (PeriodQuotient.render t).headD [] = TwoKernels.pinned t.1 w := by
  cases h : t.2 with
  | nil => exact Or.inl (by simp [PeriodQuotient.render,h])
  | cons w ws => exact Or.inr ⟨w,by simp [PeriodQuotient.render,h]⟩

private theorem key_length (p : Fiber) (t : Table) :
    (table (localQuery (p,t))).1.length ≤ t.1.length := by
  have take := (chart_head_sublist (localQuery (p,t))).length_le
  have bound : ((PeriodQuotient.render (CollectiveCover.restrict p t)).headD []).length ≤ t.1.length := by
    rcases head_render_cases (CollectiveCover.restrict p t) with empty | ⟨w,found⟩
    · rw [empty]; exact Nat.zero_le _
    · rw [found]
      change (TwoKernels.pinned t.1 w).length ≤ t.1.length
      simp [TwoKernels.pinned,List.length_zip]
  exact (by simpa only [List.length_reverse,zeroRows,List.length_map] using take :
    (table (localQuery (p,t))).1.length ≤ ((localQuery (p,t)).2.headD []).length).trans bound

private theorem key_scope {s : Finset Nat} (p : Fiber) (t : Table) (chartScope : Covered s t.1) :
    Covered s (table (localQuery (p,t))).1 := by
  have head : Covered s ((localQuery (p,t)).2.headD []) := by
    rcases head_render_cases (CollectiveCover.restrict p t) with empty | ⟨w,found⟩
    · change Covered s ((PeriodQuotient.render (CollectiveCover.restrict p t)).headD [])
      rw [empty]
      simp [Covered]
    · change Covered s ((PeriodQuotient.render (CollectiveCover.restrict p t)).headD [])
      rw [found]
      exact PeriodQuotient.pin_scope chartScope w
  intro e he v hv
  have src := List.mem_reverse.mp ((chart_head_sublist (localQuery (p,t))).subset he)
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp src
  exact head r hr v hv

theorem learn_length {p : Fiber} {t : Table} {rs : Equations}
    (hit : learn (p,t) = some rs) : rs.length ≤ allowance t := by
  have bound := ((PeriodQuotient.compress_shape (table_good (localQuery (p,t)))).1).trans (key_length p t)
  unfold learn complement at hit
  split at hit
  · obtain rfl := (Option.some.inj hit).symm
    exact Nat.zero_le _
  · split at hit
    · obtain rfl := (Option.some.inj hit).symm
      exact Nat.le_add_left 1 _
    · split at hit
      · obtain rfl := (Option.some.inj hit).symm
        have len : (TwoKernels.pinned (prepare (p,t)).1 (recover (prepare (p,t)))).length ≤ (prepare (p,t)).1.length := by
          simp [TwoKernels.pinned,List.length_zip]
        exact len.trans (bound.trans (Nat.le_succ _))
      · contradiction

theorem learn_scope {s : Finset Nat} {p : Fiber} {t : Table} {rs : Equations}
    (chartScope : Covered s t.1) (hit : learn (p,t) = some rs) : Covered s rs := by
  unfold learn complement at hit
  split at hit
  · obtain rfl := (Option.some.inj hit).symm
    simp [Covered]
  · split at hit
    · obtain rfl := (Option.some.inj hit).symm
      simp [Covered]
    · split at hit
      · obtain rfl := (Option.some.inj hit).symm
        exact PeriodQuotient.pin_scope (PeriodQuotient.compress_scope (key_scope p t chartScope)) _
      · contradiction

theorem prepare_scope {s : Finset Nat} (p : Fiber) {t : Table} (chartScope : Covered s t.1) :
    Covered s (prepare (p,t)).1 :=
  PeriodQuotient.compress_scope (key_scope p t chartScope)

#print axioms prepare_scope
#print axioms learn_length
#print axioms learn_scope
end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement
