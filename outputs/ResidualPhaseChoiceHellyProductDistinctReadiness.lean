import ResidualPhaseChoiceHellyProductDistinctEntry

namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.Barrier.DistinctEntry

open Cslib.Logic.PL Cslib.Complexity
open BinaryAffine (Lit)
open BoundaryStates (Fits)
open CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial.Affine.Exchange

/-! On a row with distinct names, failing readiness requires an actual live
triple. Appending distinct infeasible names cannot provide that witness. -/
theorem normalized_not_ready_iff_live_triple {base : CNF Nat} {ns : List Lit} {e : AffineEquation Nat}
    (thin : ∀ r ∈ base, r.length ≤ 2) (scope : ∀ v ∈ e.vars, (v,false) ∈ ns) (distinct : e.vars.Nodup) :
    DemandRadius.ready (BinaryAffine.summary base ns) e = false ↔
      ∃ x ∈ e.vars, ∃ y ∈ e.vars, ∃ z ∈ e.vars, DemandRadius.apart x y z = true ∧
        ∃ u : Nat → Bool, base.eval u = true ∧ Fits u [(x,true),(y,true),(z,true)] := by
  classical
  let table := BinaryAffine.summary base ns
  have covered (x y z : Nat) (hx : x ∈ e.vars) (hy : y ∈ e.vars) (hz : z ∈ e.vars) :
      BinaryAffine.blocked table [(x,true),(y,true),(z,true)] = true ↔
        ¬ ∃ u : Nat → Bool, base.eval u = true ∧ Fits u [(x,true),(y,true),(z,true)] := by
    apply BinaryAffine.summary_blocks_iff (base := base) thin (names := ns)
    intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact scope x hx
    · exact scope y hy
    · exact scope z hz
  constructor
  · intro off
    by_contra none
    have small : DemandRadius.small table e.vars = true := by
      apply List.all_eq_true.mpr
      intro x hx
      apply List.all_eq_true.mpr
      intro y hy
      apply List.all_eq_true.mpr
      intro z hz
      by_cases apart : DemandRadius.apart x y z = true
      · have excluded := (covered x y z hx hy hz).mpr (fun possible => none ⟨x,hx,y,hy,z,hz,apart,possible⟩)
        simp only [DemandRadius.tripleTest,apart,Bool.not_true,Bool.false_or,excluded]
      · have notApart := Bool.eq_false_iff.mpr apart
        simp only [DemandRadius.tripleTest,notApart,Bool.not_false,Bool.true_or]
    exact Bool.false_ne_true (off.symm.trans (DemandRadius.ready_exact.mpr ⟨distinct,small⟩))
  · rintro ⟨x,hx,y,hy,z,hz,apart,u,model,fit⟩
    apply Bool.eq_false_iff.mpr
    intro yes
    have small := (DemandRadius.ready_exact.mp yes).2
    have check := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp small x hx) y hy) z hz
    have excludes : BinaryAffine.blocked table [(x,true),(y,true),(z,true)] = true := by
      simpa only [DemandRadius.tripleTest,apart,Bool.not_true,Bool.false_or] using check
    exact (covered x y z hx hy hz).mp excludes ⟨u,model,fit⟩

end CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.Barrier.DistinctEntry
