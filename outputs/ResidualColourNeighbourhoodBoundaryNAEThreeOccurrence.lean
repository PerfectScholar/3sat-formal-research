import ResidualColourNeighbourhoodBoundaryNAELowOccurrenceQueue

namespace CanonicalResidual.NAE.LowOccurrence

open Cslib.Logic.PL

set_option maxRecDepth 18000
set_option maxHeartbeats 1700000

/-- A family of nonempty subsets of Bool has a common member as soon as
every pair has a common member. -/
theorem two_value_helly {α : Type} (fits : α → Bool → Prop) (rows : List α)
    (each : ∀ r ∈ rows, ∃ b, fits r b)
    (pairs : rows.Pairwise (fun r s => ∃ b, fits r b ∧ fits s b)) :
    ∃ b, ∀ r ∈ rows, fits r b := by
  classical
  induction rows with
  | nil => exact ⟨false,fun _ h => (List.not_mem_nil h).elim⟩
  | cons r tail ih =>
    obtain ⟨joins,rest⟩ := List.pairwise_cons.mp pairs
    obtain ⟨b,common⟩ := ih (fun s hs => each s (List.mem_cons_of_mem _ hs)) rest
    by_cases agrees : fits r b
    · exact ⟨b,fun s hs => (List.mem_cons.mp hs).elim (fun eq => eq.symm ▸ agrees) (common s)⟩
    have other (c : Bool) (hc : fits r c) : c = !b := by
      cases b <;> cases c <;> simp_all
    obtain ⟨c,hc⟩ := each r List.mem_cons_self
    refine ⟨!b,fun s hs => ?_⟩
    rcases List.mem_cons.mp hs with rfl | inTail
    · exact (other c hc) ▸ hc
    · obtain ⟨d,first,next⟩ := joins s inTail
      exact (other d first) ▸ next

/-- The exact projection of an incident list, represented as cleaned
two-row overlaps. Each unordered index pair is used once. -/
def pairFusions (v : Nat) : Formula → Formula
  | [] => []
  | r :: rest => (rest.flatMap (fun s => clean (fused v r s))) ++ pairFusions v rest

private theorem head_fusions_exact (v : Nat) (a : Nat → Bool) (r : Row) (tail : Formula) :
    CNF.evalNAE a (tail.flatMap (fun s => clean (fused v r s))) = true ↔
    ∀ s ∈ tail, Mix a (fused v r s) := by
  rw [models_iff]
  constructor
  · intro models s used
    apply (clean_exact a _).mp
    exact (models_iff a _).mpr (fun clause within =>
      models clause (List.mem_flatMap.mpr ⟨s,used,within⟩))
  · intro models clause used
    obtain ⟨s,within,inClean⟩ := List.mem_flatMap.mp used
    exact (models_iff a _).mp ((clean_exact a _).mpr (models s within)) clause inClean

theorem pair_fusions_pairwise {v : Nat} {rows : Formula} (shape : DistinctNames rows) (wide : Wide rows)
    (hit : ∀ r ∈ rows, carries v r = true) (a : Nat → Bool) :
    (pairFusions v rows).evalNAE a = true ↔
      rows.Pairwise (fun r s => ∃ b, Mix (assignAt a v b) r ∧ Mix (assignAt a v b) s) := by
  induction rows with
  | nil => exact iff_of_true rfl List.Pairwise.nil
  | cons r tail ih =>
    rw [pairFusions,models_append,List.pairwise_cons,head_fusions_exact,
      ih (fun s hs => shape s (List.mem_cons_of_mem _ hs))
        (fun s hs => wide s (List.mem_cons_of_mem _ hs))
        (fun s hs => hit s (List.mem_cons_of_mem _ hs))]
    apply and_congr_left'
    apply forall₂_congr
    intro s hs
    have hr := List.mem_cons_self (a := r) (l := tail)
    have h := List.mem_cons_of_mem r hs
    exact (two_rows_fuse (shape r hr) (shape s h) (hit r hr) (hit s h) (wide r hr) (wide s h) a).symm

theorem pair_fusions_exact {v : Nat} {rows : Formula} (shape : DistinctNames rows) (wide : Wide rows)
    (hit : ∀ r ∈ rows, carries v r = true) (a : Nat → Bool) :
    (pairFusions v rows).evalNAE a = true ↔ ∃ b, rows.evalNAE (assignAt a v b) = true := by
  rw [pair_fusions_pairwise shape wide hit]
  constructor
  · intro commonPairs
    obtain ⟨b,works⟩ := two_value_helly (fun r b => Mix (assignAt a v b) r) rows
      (fun r hr => single_row_free (shape r hr) (hit r hr) (wide r hr) a) commonPairs
    exact ⟨b,(models_iff _ _).mpr works⟩
  · rintro ⟨b,works⟩
    have good := (models_iff _ _).mp works
    exact List.pairwise_of_forall_mem_list (fun r hr s hs => ⟨b,good r hr,good s hs⟩)

theorem pair_fusions_distinct (v : Nat) (rows : Formula) : DistinctNames (pairFusions v rows) := by
  induction rows with
  | nil => exact fun _ h => (List.not_mem_nil h).elim
  | cons r tail ih =>
    intro q used
    rcases List.mem_append.mp used with fromHead | fromTail
    · obtain ⟨s,_,found⟩ := List.mem_flatMap.mp fromHead
      exact clean_distinct _ q found
    · exact ih q fromTail

theorem pair_fusions_omits (v : Nat) (rows : Formula) : v ∉ (pairFusions v rows).vars := by
  induction rows with
  | nil => exact List.not_mem_nil
  | cons r tail ih =>
    rw [pairFusions,vars_append,List.mem_append,not_or]
    refine ⟨fun used => ?_,ih⟩
    obtain ⟨q,inHead,b,inRow⟩ := CNF.mem_vars.mp used
    obtain ⟨s,_,fromClean⟩ := List.mem_flatMap.mp inHead
    exact fused_omits v r s ((clean_names _).subset (CNF.mem_vars.mpr ⟨q,fromClean,b,inRow⟩))

def projectByPairs (f : Formula) (v : Nat) : Formula :=
  pairFusions v (hitRows f v) ++ restRows f v

theorem project_by_pairs_exact {f : Formula} (shape : DistinctNames f) (wide : Wide f)
    (v : Nat) (a : Nat → Bool) :
    (projectByPairs f v).evalNAE a = true ↔ ∃ b, f.evalNAE (assignAt a v b) = true := by
  have original (b : Bool) :
      f.evalNAE (assignAt a v b) = true ↔
      (hitRows f v).evalNAE (assignAt a v b) = true ∧ (restRows f v).evalNAE a = true := by
    have joined : (hitRows f v ++ restRows f v).evalNAE (assignAt a v b) = true ↔
        f.evalNAE (assignAt a v b) = true := by
      simp only [models_iff,(hit_rest_perm f v).mem_iff]
    rw [← joined,models_append,rest_assignment_exact]
  rw [projectByPairs,models_append,
    pair_fusions_exact (fun r hr => shape r (mem_hitRows.mp hr).1)
      (fun r hr => wide r (mem_hitRows.mp hr).1) (fun _ hr => (mem_hitRows.mp hr).2)]
  simp_rw [original,exists_and_right]

theorem project_by_pairs_omits (f : Formula) (v : Nat) : v ∉ (projectByPairs f v).vars := by
  rw [projectByPairs,vars_append,List.mem_append,not_or]
  refine ⟨pair_fusions_omits v _,fun used => ?_⟩
  obtain ⟨r,rest,b,hit⟩ := CNF.mem_vars.mp used
  exact Bool.false_ne_true
    (((mem_restRows.mp rest).2).symm.trans (carries_exact.mpr ⟨(v,b),hit,rfl⟩))

theorem project_by_pairs_projects {f : Formula} (shape : DistinctNames f) (wide : Wide f) (v : Nat) :
    Projects f (projectByPairs f v) := by
  intro a
  constructor
  · intro yes
    obtain ⟨b,original⟩ := (project_by_pairs_exact shape wide v a).mp yes
    exact ⟨assignAt a v b,original,fun x used =>
      ite_eq_right (fun same => project_by_pairs_omits f v (by simpa [same] using used))⟩
  · rintro ⟨b,original,agree⟩
    have idle : assignAt b v (b v) = b := by
      funext x
      by_cases h : x = v <;> simp [assignAt,h]
    have kept := (project_by_pairs_exact shape wide v b).mpr ⟨b v,idle.symm ▸ original⟩
    exact (CNF.evalNAE_congr agree).symm.trans kept

#print axioms two_value_helly
#print axioms pair_fusions_exact
#print axioms project_by_pairs_exact
#print axioms project_by_pairs_projects

end CanonicalResidual.NAE.LowOccurrence

