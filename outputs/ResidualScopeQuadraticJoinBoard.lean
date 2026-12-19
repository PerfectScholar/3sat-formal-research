import ResidualScopeQuadraticJoinSample

/-! Compile the exact common initial quadratic hull without forming full joint tables. -/
namespace CanonicalResidual.NAE.QuadraticMoments.JoinSample

open Cslib.Logic.PL Cslib.Complexity
open SameScopeTrim (Table)
open ScopeConsistency (Tables)
open ScopeAffineSamples (AffineReads board visible)
open TableHull (expand)

def tailSamples (ts : Tables) (p : Table × Nat) : Tables :=
  (ts.drop (p.2+1)).map (fun u => expand (sample p.1 u))

def allSamples (ts : Tables) : Tables := ts.map expand ++ ts.zipIdx.flatMap (tailSamples ts)

theorem family_exact (ts : Tables) (m : Point) :
    (∀ t ∈ allSamples ts, AffineReads t m) ↔ ∀ t ∈ TableHull.lifted ts, AffineReads t m := by
  simp only [allSamples,TableHull.lifted,ScopePairLift.lift,List.map_append,List.forall_mem_append,
    List.forall_mem_map,List.forall_mem_flatMap,tailSamples,ScopePairLift.tailJoins,sampled_quadratic_hull]

private theorem all_models (ts : Tables) :
    XORSAT.Satisfiable (board ts) ↔ ∃ m : Point, ∀ t ∈ ts, AffineReads t m := by
  constructor
  · rintro ⟨m,model⟩
    exact ⟨m ∘ visible,(ScopeAffineSamples.board_exact ..).mp ⟨m,model,fun _ => rfl⟩⟩
  · rintro ⟨a,hulls⟩
    obtain ⟨m,model,_⟩ := (ScopeAffineSamples.board_exact ..).mpr hulls
    exact ⟨m,model⟩

theorem identical_initial_answer (ts : Tables) :
    XORSAT.solve (board (allSamples ts)) = XORSAT.solve (board (TableHull.lifted ts)) := by
  apply Bool.eq_iff_iff.mpr
  rw [XORSAT.solve_eq_true_iff,XORSAT.solve_eq_true_iff,all_models,all_models]
  exact exists_congr (family_exact ts)

def refutes (ts : Tables) : Bool := !(XORSAT.solve (board (allSamples ts)))

theorem refutes_sound {ts : Tables} (hit : refutes ts = true) (a : Nat → Bool) :
    ¬ ScopeConsistency.Models ts a := by
  intro model
  have eq : ∀ t ∈ TableHull.lifted ts, AffineReads t (interpret a) := by
    intro t used
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp used
    have precursor := (ScopePairLift.lift_models ts a).mpr model
    exact ScopeAffineSamples.reads_affine ((TableHull.reads_expand u a).mpr (precursor u hu))
  have yes := (XORSAT.solve_eq_true_iff _).mpr
    ((all_models _).mpr ⟨interpret a,(family_exact ts _).mpr eq⟩)
  simp [refutes,yes] at hit

end CanonicalResidual.NAE.QuadraticMoments.JoinSample
