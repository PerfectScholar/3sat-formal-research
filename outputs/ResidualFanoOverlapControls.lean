import ResidualFanoOverlapNative

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Controls

open Cslib.Logic.PL
open Projection (packet)
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

def first : Site := ((4,5,6),7,1,2,3)
def second : Site := ((4,5,6),8,11,12,13)
def twoShared : Site := ((4,5,9),8,11,12,13)

def pins : CNF Nat := [[(1,false)],[(11,true)]]
def pinned : CNF Nat := packet first ++ packet second ++ pins

theorem separately_shared_names_stay :
    Projection.hidden (pinned,first) = [7] ∧ Projection.hidden (pinned,second) = [8] := by decide +kernel

theorem first_completion_hides_second : second ∉ (analyze pinned).2 := by
  intro h
  obtain ⟨seed,_,tag⟩ := List.mem_map.mp (List.mem_filter.mp h).1
  have same : seed = second.1 := congrArg Prod.fst tag
  subst seed
  have different : fill (index (GlobalCut.recover pinned),second.1) ≠ second := by decide +kernel
  exact different tag

theorem first_completion_misses_other_ports :
    ∀ s ∈ (analyze pinned).2, anchor s ∈ ([1,2,3] : List Nat) := by decide +kernel

theorem both_found : discover pinned = some [first,second] := by decide +kernel

theorem batch_reduced : prepare pinned =
    pins ++ Projection.equations first ++ link 1 11 ++ Projection.equations second := by
  rw [prepare,both_found]
  decide +kernel

theorem batch_decided : solve pinned = some false := by
  rw [solve,batch_reduced]
  decide +kernel

theorem three_shared_accept_common (b : Bool) :
    ∃ a : Nat → Bool, (packet first ++ packet second).eval a = true ∧ a 1 = b ∧ a 11 = b := by
  refine ⟨fun x => if ([4,5,6,7,8] : List Nat).contains x then !b else b,?_⟩
  cases b <;> decide

theorem two_shared_can_disagree :
    (Projection.inside first).filter (Projection.inside twoShared).contains = [4,5] ∧
    ∃ a : Nat → Bool, (packet first ++ packet twoShared).eval a = true ∧ a 1 = false ∧ a 11 = true := by
  refine ⟨by decide +kernel, fun x => ([4,6,7,11,12,13] : List Nat).contains x, by decide +kernel⟩

end CanonicalResidual.NAE.FanoIndex.Overlap.Controls
