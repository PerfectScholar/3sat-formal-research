import ResidualMonotoneSelectorBoundarySplit
import ResidualPhaseAffineProjection

/-! Project the common board onto the variables observed by ordinary clauses
or by an actual branch. This single board interprets every branch context. -/
namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone.Shared.Boundary.AffineInterface

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.OppositeBinaryBalance (Assignment)
open CanonicalResidual.PhaseJoin
open AffineRows (Eqn Equations)

set_option maxRecDepth 8500
set_option maxHeartbeats 2500000

def visible (p : Plan) (c : Closed) : Names := c.2.vars ++ deltaSeeds p

def visibleLabels (rows : Equations) (kept : Names) : Names :=
  (XORSAT.labels rows).filter kept.contains

def hiddenLabels (rows : Equations) (kept : Names) : Names :=
  (XORSAT.labels rows).filter (fun n => !kept.contains n)

def trim (c : Closed) (kept : Names) : Closed :=
  (AffineRows.project c.1 (hiddenLabels c.1 kept),c.2)

def observe (p : Plan) (c : Closed) : Closed := trim c (visible p c)

theorem hiddenLabels_exact (rows : Equations) (kept : Names) (n : Nat) :
    n ∈ hiddenLabels rows kept ↔ n ∈ XORSAT.labels rows ∧ n ∉ kept := by
  simp [hiddenLabels]

theorem trim_board (c : Closed) (kept : Names) :
    AffineRows.Board (visibleLabels c.1 kept) (trim c kept).1 := by
  intro e used
  change e ∈ AffineRows.project c.1 (hiddenLabels c.1 kept) at used
  have sub := (AffineRows.project_board c.1 (hiddenLabels c.1 kept)) e used
  have keep : e.vars.filter kept.contains = e.vars := by
    apply List.filter_eq_self.mpr
    intro n appears
    by_contra! absent
    have gone := (hiddenLabels_exact c.1 kept n).mpr ⟨sub.subset appears,
      fun seen => absent (List.contains_iff_mem.mpr seen)⟩
    exact AffineRows.project_omits c.1 (hiddenLabels c.1 kept) gone e used appears
  have h := sub.filter kept.contains
  rwa [keep] at h

theorem trim_rows_bound (c : Closed) (kept : Names) : (trim c kept).1.length ≤ c.1.length :=
  AffineRows.project_length c.1 _

theorem observe_visibles_exact (p : Plan) (c : Closed) (n : Nat) :
    n ∈ visible p c ↔ n ∈ c.2.vars ∨ ∃ k ∈ p.2.2,n ∈ (select p.2.1 k).vars := by
  simp only [visible,List.mem_append,deltaSeeds_exact]

theorem trim_context_exact {c : Closed} {extra : CNF Nat} {kept : Names}
    (coreScope : c.2.vars ⊆ kept) (extraScope : extra.vars ⊆ kept) (a : Assignment) :
    AffineUnitPropagation.Holds (attach (trim c kept) extra) a ↔
      ∃ b : Assignment, Cofactor.AgreesOutside (hiddenLabels c.1 kept) b a ∧
        AffineUnitPropagation.Holds (attach c extra) b := by
  change ((AffineRows.project c.1 (hiddenLabels c.1 kept)).Holds a ∧
      (c.2 ++ extra : CNF Nat).eval a = true) ↔ _
  have preserve {b : Assignment} (agree : Cofactor.AgreesOutside (hiddenLabels c.1 kept) b a) :
      (c.2 ++ extra : CNF Nat).eval b = (c.2 ++ extra : CNF Nat).eval a := by
    rw [CNF.eval_append,CNF.eval_append]
    have agreeCore : c.2.eval b = c.2.eval a :=
      CNF.eval_congr (fun n used => agree n (fun gone =>
        ((hiddenLabels_exact c.1 kept n).mp gone).2 (coreScope used)))
    have agreeExtra : extra.eval b = extra.eval a :=
      CNF.eval_congr (fun n used => agree n (fun gone =>
        ((hiddenLabels_exact c.1 kept n).mp gone).2 (extraScope used)))
    rw [agreeCore,agreeExtra]
  rw [AffineRows.project_exact]
  constructor
  · rintro ⟨⟨b,agree,board⟩,fit⟩
    exact ⟨b,agree,board,(preserve agree).trans fit⟩
  · rintro ⟨b,agree,board,fit⟩
    exact ⟨⟨b,agree,board⟩,(preserve agree).symm.trans fit⟩

theorem observe_branch_exact {p : Plan} {c : Closed} {k : Keys} (chosen : k ∈ p.2.2)
    (a : Assignment) :
    AffineUnitPropagation.Holds (attach (observe p c) (select p.2.1 k)) a ↔
      ∃ b : Assignment, Cofactor.AgreesOutside (hiddenLabels c.1 (visible p c)) b a ∧
        AffineUnitPropagation.Holds (attach c (select p.2.1 k)) b := by
  exact trim_context_exact (fun _ h => List.mem_append_left _ h)
    (fun _ h => List.mem_append_right _ (deltaSeeds_cover chosen h)) a

theorem observe_branch_sat {p : Plan} {c : Closed} {k : Keys} (chosen : k ∈ p.2.2) :
    AffineClauseVolume.Satisfiable (attach (observe p c) (select p.2.1 k)) ↔
      AffineClauseVolume.Satisfiable (attach c (select p.2.1 k)) := by
  constructor
  · rintro ⟨a,fit⟩
    obtain ⟨b,_,restored⟩ := (observe_branch_exact (c := c) chosen a).mp fit
    exact ⟨b,restored⟩
  · rintro ⟨a,fit⟩
    exact ⟨a,(observe_branch_exact (c := c) chosen a).mpr ⟨a,fun _ _ => rfl,fit⟩⟩

theorem observe_keeps_only_visible {p : Plan} {c : Closed} {e : Eqn} (used : e ∈ (observe p c).1)
    {n : Nat} (label : n ∈ e.vars) : n ∈ visible p c := by
  have known := ((trim_board c (visible p c)) e used).subset label
  exact List.contains_iff_mem.mp (List.mem_filter.mp known).2

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone.Shared.Boundary.AffineInterface
