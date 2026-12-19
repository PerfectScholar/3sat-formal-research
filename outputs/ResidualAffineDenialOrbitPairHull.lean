import ResidualAffineOracleHull
import ResidualAffineDenialOrbitAffineComplementFeedback

/-! Two explicit witness banks admit exact existence queries on any affine restriction.
Those queries suffice to find every common parity consequence on a chosen scope. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairHull

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations Board)
open AffineRelativeBasis (holds_append)
open PeriodQuotient (Good)
open AffineOracleHull (Exact Least)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support (Pins pins)

set_option maxHeartbeats 5200000
set_option maxRecDepth 21500

abbrev Input := TwoKernels.Input
abbrev Request := Input × List Nat

def GoodInput (p : Input) : Prop := Good p.2.1 ∧ Good p.2.2

def Models (p : Input) (a : Assignment) : Prop :=
  p.1.Holds a ∧ signature p.2.1.1 a ∉ p.2.1.2 ∧ signature p.2.2.1 a ∉ p.2.2.2

@[simp] theorem bare_conditioned (F : Equations) : CollectiveCover.conditioned (Feedback.bare F) = F := by
  simp [CollectiveCover.conditioned,Feedback.bare,TwoKernels.leftRegion,TwoKernels.pinned]

def rebase (p : Equations × Table) : Table := table (localQuery (Feedback.bare p.1,p.2))

private theorem rebased_data {F : Equations} {t : Table} (live : XORSAT.Satisfiable F) (good : Good t) :
    (rebase (F,t)).2.Nodup ∧
    (∀ w ∈ (rebase (F,t)).2, w.length = (rebase (F,t)).1.length ∧
      XORSAT.Satisfiable (TwoKernels.leftRegion F (rebase (F,t)).1 w)) ∧
    ∀ a, F.Holds a → (signature (rebase (F,t)).1 a ∈ (rebase (F,t)).2 ↔ signature t.1 a ∈ t.2) := by
  have liveBare : XORSAT.Satisfiable (CollectiveCover.conditioned (Feedback.bare F)) := by simpa using live
  have size : (Feedback.bare F).2.length = (Feedback.bare F).1.2.length := rfl
  have done := table_compiles size liveBare good
  obtain ⟨nd,_,wide⟩ := compile_sparse done
  have cropped := (local_shape size liveBare good).1
  refine ⟨nd,?_,?_⟩
  · intro w hw
    have width := wide w hw
    obtain ⟨a,ha,code⟩ := compile_surjective done liveBare width
    have fit : F.Holds a := by
      change (CollectiveCover.conditioned (Feedback.bare F)).Holds a at ha
      simpa using ha
    exact ⟨width,⟨a,(holds_append ..).mpr ⟨fit,(TwoKernels.pinned_exact width a).mpr code⟩⟩⟩
  · intro a fit
    have fitBare : (CollectiveCover.conditioned (Feedback.bare F)).Holds a := by simpa using fit
    exact (compile_models done fitBare).trans ((PeriodQuotient.render_exact cropped a).trans
      (CollectiveCover.restricted_event fitBare size good.2))

def decidePair (p : Input) : Bool :=
  XORSAT.solve p.1 && TwoKernels.compare (p.1,(rebase (p.1,p.2.1),rebase (p.1,p.2.2)))

theorem decidePair_exact {p : Input} (good : GoodInput p) : decidePair p = true ↔ ∃ a, Models p a := by
  rw [decidePair,Bool.and_eq_true,XORSAT.solve_eq_true_iff]
  constructor
  · rintro ⟨live,yes⟩
    obtain ⟨ndA,worldA,matchesA⟩ := rebased_data live good.1
    obtain ⟨ndB,worldB,matchesB⟩ := rebased_data live good.2
    obtain ⟨a,ha,aClear,bClear⟩ := (TwoKernels.compare_exact live ndA ndB worldA worldB).mp yes
    exact ⟨a,ha,fun h => aClear ((matchesA a ha).mpr h),fun h => bClear ((matchesB a ha).mpr h)⟩
  · rintro ⟨a,ha,aClear,bClear⟩
    have live : XORSAT.Satisfiable p.1 := ⟨a,ha⟩
    obtain ⟨ndA,worldA,matchesA⟩ := rebased_data live good.1
    obtain ⟨ndB,worldB,matchesB⟩ := rebased_data live good.2
    exact ⟨live,(TwoKernels.compare_exact live ndA ndB worldA worldB).mpr
      ⟨a,ha,fun h => aClear ((matchesA a ha).mp h),fun h => bClear ((matchesB a ha).mp h)⟩⟩

def ask (p : Input) (extra : Equations) (ps : Pins) : Bool :=
  decidePair (extra ++ (pins ps ++ p.1),p.2)

theorem ask_exact {p : Input} (good : GoodInput p) : Exact (ask p) (Models p) := by
  intro extra ps
  unfold ask
  rw [decidePair_exact (p := (extra ++ (pins ps ++ p.1),p.2)) good]
  apply exists_congr
  intro a
  simp only [Models,holds_append]
  tauto

def hull (p : Request) : Equations := AffineOracleHull.hull (ask p.1) p.2

theorem hull_exact {p : Request} (good : GoodInput p.1) (distinct : p.2.Nodup) :
    AffineOracleHull.Covers (Models p.1) p.2 (hull p) ∧ Least (Models p.1) p.2 (hull p) :=
  AffineOracleHull.hull_exact (ask_exact good) distinct

theorem hull_board (p : Request) : Board p.2 (hull p) := AffineOracleHull.hull_board _ _

theorem hull_sound {p : Request} (good : GoodInput p.1) (distinct : p.2.Nodup)
    {a : Assignment} (survives : Models p.1 a) : (hull p).Holds a :=
  (hull_exact good distinct).1 a ⟨a,survives,fun _ _ => rfl⟩

end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairHull
