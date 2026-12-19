import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierSeparatorGroundRows
import BinaryCoreBarrier

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.GroundRows

open SignedSharing (Triple rowHolds)
open BoundaryStates Cslib.Logic.PL

set_option maxHeartbeats 1800000
set_option maxRecDepth 2000

theorem three_free_not_majority {t : Triple} (xy : t.1 ≠ t.2.1) (xz : t.1 ≠ t.2.2) (yz : t.2.1 ≠ t.2.2) :
    ¬ MajorityClosed (rowHolds t) := by
  let a : Nat → Bool := fun _ => false
  let b : Nat → Bool := fun v => (v == t.1) || (v == t.2.1)
  let c : Nat → Bool := fun v => (v == t.1) || (v == t.2.2)
  have aa : rowHolds t a := Or.inl rfl
  have bb : rowHolds t b := Or.inl (by simp [b])
  have cc : rowHolds t c := Or.inr (by simp [c])
  intro closed
  have mixed := closed a b c aa bb cc
  simp [rowHolds,a,b,c,BoundaryStates.majority,beq_iff_eq,
    xy.symm,xz.symm,yz,yz.symm] at mixed

theorem three_free_no_binary_projection {t : Triple} (xy : t.1 ≠ t.2.1)
    (xz : t.1 ≠ t.2.2) (yz : t.2.1 ≠ t.2.2) {g : CNF Nat}
    (width : ∀ r ∈ g,r.length ≤ 2) :
    ¬ ∀ a, GuardedCoreProjection.Projects g (Pivot.rowNames t) a ↔ rowHolds t a := by
  intro meaning
  apply three_free_not_majority xy xz yz
  intro a b c aa bb cc
  have closed := BinaryCoreSummary.projected_majority g (Pivot.rowNames t) width
  exact (meaning _).mp (closed a b c ((meaning _).mpr aa) ((meaning _).mpr bb) ((meaning _).mpr cc))

def anchoredChain : Query := ([(0,2,3),(0,3,4),(0,4,5),(0,5,6)],(0,1))

def triangleControl : Query := (anchoredChain.1 ++ [(2,3,4)],anchoredChain.2)

def selectedNames : List Nat := [2,3,4,5,6]

theorem anchoredChain_all_ground :
    (Shared.layout anchoredChain selectedNames).2.2 = (anchoredChain.1,[]) := by decide

theorem anchoredChain_old_skips : Binary.solve 0 anchoredChain selectedNames = none := by decide

theorem anchoredChain_rowwise_decides : solve 0 anchoredChain selectedNames = some true := by decide

theorem triangleControl_skips : solve 0 triangleControl selectedNames = none := by decide

theorem triangleControl_pinned : Pinned triangleControl := by
  let a : Nat → Bool := fun x => x != 1
  refine ⟨a,?_,by decide,by decide⟩
  intro t used
  simp only [triangleControl,anchoredChain,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false]
    at used
  rcases used with rfl | rfl | rfl | rfl | rfl <;> exact Or.inl rfl

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.GroundRows
