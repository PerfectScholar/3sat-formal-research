import ResidualScopeQuadraticTableHull

/-! A cycle carried by products is visible in the lifted coordinates. -/
namespace CanonicalResidual.NAE.QuadraticMoments.TableHull

open Cslib.Logic.PL Cslib.Complexity
open SameScopeTrim (Table value)
open ScopeConsistency (Tables Word)

private def productTable (x y u v : Nat) (different : Bool) : Table :=
  let names := [x,y,u,v]
  let words := (List.range 16).map (fun w => (List.range 4).map w.testBit)
  (names, words.filter fun w =>
    decide ((value names w x && value names w y) + (value names w u && value names w v) = different))

def cycle (odd : Bool) : Tables :=
  [productTable 0 1 2 3 false,productTable 2 3 4 5 false,productTable 4 5 0 1 odd]

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 18000 in
theorem cycle_first_moments_fixed : ScopeAffineFeedback.advance (cycle true) = cycle true := by
  decide +kernel

private theorem cycle_relation {g : Nat → Bool} (each : ∀ t ∈ (cycle true).map expand, ScopeAffineSamples.AffineReads t g) :
    False := by
  let p₁ : AffineEquation Nat := ⟨[pair 0 1,pair 2 3],false⟩
  let p₂ : AffineEquation Nat := ⟨[pair 2 3,pair 4 5],false⟩
  let p₃ : AffineEquation Nat := ⟨[pair 4 5,pair 0 1],true⟩
  have first : p₁.Holds g :=
    ScopeAffineSamples.equation_transfer (each (expand (productTable 0 1 2 3 false)) (by decide +kernel))
      p₁ (by decide +kernel) (by decide +kernel)
  have middle : p₂.Holds g :=
    ScopeAffineSamples.equation_transfer (each (expand (productTable 2 3 4 5 false)) (by decide +kernel))
      p₂ (by decide +kernel) (by decide +kernel)
  have last : p₃.Holds g :=
    ScopeAffineSamples.equation_transfer (each (expand (productTable 4 5 0 1 true)) (by decide +kernel))
      p₃ (by decide +kernel) (by decide +kernel)
  simp only [p₁,p₂,p₃,AffineEquation.Holds,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero] at first middle last
  have combined : (g (pair 0 1) + g (pair 2 3)) + (g (pair 2 3) + g (pair 4 5)) +
      (g (pair 4 5) + g (pair 0 1)) = true := by
    rw [first,middle,last]
    decide
  have cancels (x y z : Bool) : (x+y) + (y+z) + (z+x) = false := by cases x <;> cases y <;> cases z <;> rfl
  rw [cancels] at combined
  contradiction

private theorem first_sweep_empty {ts : Tables} {t : Table} (seen : t ∈ ts)
    (bad : ∀ m : Nat → Bool, (∀ u ∈ ts, ScopeAffineSamples.AffineReads u m) → False) :
    ScopeConsistency.emptyTable (ScopeAffineFeedback.advance ts) = true := by
  have dead : (ScopeAffineFeedback.retain ts t).2 = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro w used
    change w ∈ t.2.filter (fun w => ScopeConsistency.supported ts t w &&
      ScopeAffineFeedback.testWord (ScopeAffineFeedback.projectFor (ScopeAffineSamples.board ts) t) t w)
      at used
    have check := (Bool.and_eq_true_iff.mp (List.mem_filter.mp used).2).2
    obtain ⟨g,model,_⟩ := (ScopeAffineFeedback.testWord_exact ..).mp check
    exact bad (g ∘ ScopeAffineSamples.visible) ((ScopeAffineSamples.board_exact ts (g ∘ ScopeAffineSamples.visible)).mp
      ⟨g,model,fun _ => rfl⟩)
  exact List.any_eq_true.mpr
    ⟨ScopeAffineFeedback.retain ts t,List.mem_map_of_mem seen,by simp [dead]⟩

theorem cycle_quadratic_step_refutes :
    ScopeConsistency.emptyTable (ScopeAffineFeedback.advance ((cycle true).map expand)) = true :=
  first_sweep_empty (List.mem_map_of_mem List.mem_cons_self) (fun _ => cycle_relation)

theorem cycle_even_model : ScopeConsistency.Models (cycle false) (fun _ => false) := by
  unfold ScopeConsistency.Models ScopeConsistency.Reads
  decide +kernel

private def freeLeft : Table := ([0],[[false],[true]])

private def freeRight : Table := ([1],[[false],[true]])

theorem affine_samples_lose_product :
    ScopeAffineSamples.AffineReads (expand (ScopePairLift.fuse freeLeft freeRight))
      (interpret (fun _ => true)) ∧
    ¬ ScopeAffineSamples.AffineReads (expand (ScopeAffineSamples.sample freeLeft freeRight))
      (interpret (fun _ => true)) := by
  constructor
  · have read : ScopeConsistency.Reads (ScopePairLift.fuse freeLeft freeRight) (fun _ => true) := by
      unfold ScopeConsistency.Reads
      decide +kernel
    exact ScopeAffineSamples.reads_affine ((reads_expand _ _).mpr read)
  · intro hull
    let alwaysZero : AffineEquation Nat := ⟨[pair 0 1],false⟩
    have claimed := ScopeAffineSamples.equation_transfer hull alwaysZero (by decide +kernel) (by decide +kernel)
    change interpret (fun _ => true) (pair 0 1) + 0 = false at claimed
    have clash : (true : Bool) = false := by simpa only [interpret_pair,add_zero,Bool.and_self] using claimed
    cases clash

end CanonicalResidual.NAE.QuadraticMoments.TableHull
