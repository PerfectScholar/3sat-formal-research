import ResidualWidePairReificationConditioning

/-! The pinned false switch makes an exported ban into an explicit new
unit. Only the subsequent unit preparation changes the capacity verdict. -/
namespace CanonicalResidual.WidePairSupport.Reification.Conditioning.Replay

open Cslib.Logic.PL
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open ImplicationCover (base)
open TwoClauseConsequences (wideRows denial)
open TwoWideBinaryClosure.Cached (Support)
open OneRowAbsorption (ready Consequence ready_append_iff seed_model_iff)
open ConditionalCapacity (residual)

set_option maxHeartbeats 1700000
set_option maxRecDepth 16000

def target : Clause Nat := [(0,true)]
def gate : Clause Nat := [(1,true),(2,true),(3,true)]
def mark : Clause Nat := [(0,true),(1,true)]
def forbidden : Support := ((0,false),(1,false))
def input : CNF Nat := [[(0,true),(2,false)],[(0,true),(3,false)],
  [(5,false),(7,false)],[(7,false),(9,false)],[(6,false),(8,false)],[(8,false),(10,false)],
  gate,[(0,false),(1,false),(4,true)],
  [(1,true),(5,true),(6,true)],[(1,true),(7,true),(8,true)],[(1,true),(9,true),(10,true)]]

theorem gate_consequence : Consequence input gate mark := by
  intro a frame gateHolds
  cases switch : a 0 with
  | true => simp [mark,Clause.eval,Literal.eval,switch]
  | false =>
    have dry2 := (CNF.eval_eq_true_iff ..).mp frame [(0,true),(2,false)] (by decide +kernel)
    have dry3 := (CNF.eval_eq_true_iff ..).mp frame [(0,true),(3,false)] (by decide +kernel)
    have zero2 : a 2 = false := by simpa [Clause.eval,Literal.eval,switch] using dry2
    have zero3 : a 3 = false := by simpa [Clause.eval,Literal.eval,switch] using dry3
    have on : a 1 = true := by simpa [gate,Clause.eval,Literal.eval,zero2,zero3] using gateHolds
    simp [mark,Clause.eval,Literal.eval,on]

theorem mark_compiled : mark ∈ compile input := by
  have missing : forbidden ∉ ready input := by
    intro hit
    have moved := (ready_append_iff (f := input) (q := mark) (r := gate) (by decide +kernel)
      (by decide) gate_consequence forbidden).mpr hit
    obtain ⟨_,_,a,frame,left,right⟩ := seed_model_iff.mp ((close_sublist _ _).subset moved)
    have source : mark ∈ base (input ++ [mark]) := by decide +kernel
    have holds := (CNF.eval_eq_true_iff ..).mp frame mark source
    change a 0 = false at left
    change a 1 = false at right
    simp [mark,Clause.eval,Literal.eval,left,right] at holds
  exact List.mem_append_right _ (blocks_mem.mpr ⟨forbidden,by decide +kernel,by decide +kernel,missing,rfl⟩)

theorem compiled_unit : (1,true) ∈ sourceUnits ((compile input).restrictList (denial target)) := by
  have seen : [(1,true)] ∈ (compile input).restrict 0 false :=
    CNF.mem_restrict.mpr ⟨mark,mark_compiled,by decide,rfl⟩
  exact List.mem_map.mpr ⟨[(1,true)],List.mem_filter.mpr ⟨seen,rfl⟩,rfl⟩

theorem original_unit_absent : (1,true) ∉ sourceUnits (input.restrictList (denial target)) := by decide +kernel

theorem branch_sat : (input.restrictList (denial target)).Satisfiable := by
  exact ⟨fun v => v == 1,by decide +kernel⟩

def verify : IO Unit := do
  let c := compile input
  let before := input.restrictList (denial target)
  let after := c.restrictList (denial target)
  let plain := (Capacity.inspect before,Capacity.inspect after)
  let full := residual c target
  let compact := replayUnits (input,target)
  let prepared := (Capacity.inspect (residual input target),Capacity.inspect full)
  let result := inspectBranch (input,target)
  if plain != (none,none) || prepared != (none,some true) || result != some true || Capacity.inspect compact != result ||
      (sourceUnits before).contains (1,true) || !(sourceUnits after).contains (1,true) then
    throw (IO.userError s!"Unexpected branch profile: {repr (plain,prepared,result)}")
  IO.println s!"Direct cofactors {repr plain}; prepared cofactors {repr prepared}; branch entry {repr result}"
  IO.println s!"Source units before {repr (sourceUnits before)}; after {repr (sourceUnits after)}"
  IO.println s!"Prepared row counts, full compilation / unit replay: {full.length} / {compact.length}"

#eval verify

end CanonicalResidual.WidePairSupport.Reification.Conditioning.Replay
