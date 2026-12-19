import ResidualJointPhaseCover
import ResidualJointPivotNative

/-! Recognize universally extendable pairs without emitting their distributed projection. -/
namespace CanonicalResidual.PairUniversalErase

open Cslib.Logic.PL
open PairProjection (Input localRows outsideRows)

set_option maxHeartbeats 700000

def assign (p : Nat × Nat) (a : Nat → Bool) (x y : Bool) : Nat → Bool :=
  Function.update (Function.update a p.2 y) p.1 x

def Total (p : Input) : Prop := ∀ a : Nat → Bool, ∃ x y : Bool,(localRows p).eval (assign p.2 a x y) = true

def safe (p : Input) : Bool := (p.2.1 != p.2.2) && JointPhaseCover.covers ([],JointPivot.pool p)

theorem assign_away (p : Nat × Nat) (a : Nat → Bool) (x y : Bool) {z : Nat}
    (otherX : z ≠ p.1) (otherY : z ≠ p.2) : assign p a x y z = a z := by
  rw [assign,Function.update_of_ne otherX,Function.update_of_ne otherY]

theorem assign_left (p : Nat × Nat) (a : Nat → Bool) (x y : Bool) : assign p a x y p.1 = x := by
  simp [assign]

theorem assign_right (p : Nat × Nat) (a : Nat → Bool) (x y : Bool) (apart : p.1 ≠ p.2) : assign p a x y p.2 = y := by
  simp [assign,Ne.symm apart]

theorem local_mem {p : Input} {r : Clause Nat} :
    r ∈ localRows p ↔ r ∈ p.1 ∧ ∃ l ∈ r,l.1 = p.2.1 ∨ l.1 = p.2.2 := by
  simp [PairProjection.localRows,PairProjection.touches,List.any_eq_true,Bool.or_eq_true]

theorem outside_eq_erase (p : Input) : outsideRows p = UniformAutarky.erase [p.2.1,p.2.2] p.1 := by
  unfold PairProjection.outsideRows UniformAutarky.erase
  apply List.filter_congr
  intro r _
  have eq : PairProjection.touches p.2 r = UniformAutarky.touches [p.2.1,p.2.2] r := by
    apply Bool.eq_iff_iff.mpr
    simp [PairProjection.touches,UniformAutarky.touches_iff,List.any_eq_true,Bool.or_eq_true]
  rw [eq]

theorem safe_iff (p : Input) : safe p = true ↔ p.2.1 ≠ p.2.2 ∧ Total p := by
  rw [safe,Bool.and_eq_true,bne_iff_ne,JointPhaseCover.covers_spec _ _ (by rfl)
    (fun r h => (List.not_mem_nil h).elim)]
  simp only [CNF.eval_nil,forall_true_left,JointPivot.pool_eval,PairProjection.localProjection_eval,
    PairProjection.phase,CNF.eval_restrict,Total,assign]

theorem total_restrict {f g : CNF Nat} {p : Nat × Nat} (sub : g ⊆ f) (ready : Total (f,p)) : Total (g,p) := by
  intro a
  obtain ⟨x,y,hit⟩ := ready a
  refine ⟨x,y,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro r hr
  obtain ⟨used,incident⟩ := local_mem.mp hr
  exact (CNF.eval_eq_true_iff ..).mp hit r (local_mem.mpr ⟨sub used,incident⟩)

theorem safe_restrict {f g : CNF Nat} {p : Nat × Nat} (sub : g ⊆ f) (ready : safe (f,p) = true) : safe (g,p) = true := by
  obtain ⟨apart,total⟩ := (safe_iff _).mp ready
  exact (safe_iff _).mpr ⟨apart,total_restrict sub total⟩

theorem outside_exact {p : Input} (ready : safe p = true) (a : Nat → Bool) :
    (outsideRows p).eval a = true ↔ ∃ b : Nat → Bool,
      (∀ v, v ≠ p.2.1 → v ≠ p.2.2 → b v = a v) ∧ p.1.eval b = true := by
  have localModel : (PairProjection.localProjection p).eval a = true := by
    apply (PairProjection.localProjection_eval p a).mpr
    obtain ⟨x,y,hit⟩ := ((safe_iff p).mp ready).2 a
    exact ⟨x,y,by simpa only [PairProjection.phase,CNF.eval_restrict,assign] using hit⟩
  rw [← PairProjection.project_exact p a,PairProjection.project,CNF.eval_append,Bool.and_eq_true,and_iff_left localModel]

end CanonicalResidual.PairUniversalErase
