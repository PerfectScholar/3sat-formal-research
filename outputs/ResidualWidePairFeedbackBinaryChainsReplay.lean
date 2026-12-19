import ResidualWidePairFeedbackBinaryChains
import ResidualWidePairConditionalFeedbackReplay

namespace CanonicalResidual.WidePairSupport.ConditionalCapacity.Feedback.BinaryChains.Replay

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open ConditionalCapacity.Feedback.Replay (input first goal control lift right)
open ConditionalCapacity.Replay (twoGuards)
open ImplicationCover (base)
open TwoClauseConsequences (candidates_exact)
open CachedDenials (viable keys key)

set_option maxHeartbeats 1650000
set_option maxRecDepth 18000

def bridge : Clause Nat := [(13,false),(26,true)]

def selected : CNF Nat := [first,bridge,goal]

private theorem y_mem : 12 ∈ input.vars := by
  have source : [(12,true),(0,false),(3,false)] ∈ twoGuards := by decide +kernel
  exact CNF.mem_vars.mpr ⟨_,List.mem_append_left _ source,true,by simp⟩

private theorem z_mem : 13 ∈ input.vars := by
  have source : [(13,true),(7,false),(10,false)] ∈ twoGuards := by decide +kernel
  exact CNF.mem_vars.mpr ⟨_,List.mem_append_left _ source,true,by simp⟩

private theorem w_mem : 26 ∈ input.vars := by
  let r : Clause Nat := [(12,true),(0,false),(3,false)]
  have source : r ∈ twoGuards := by decide +kernel
  have moved : r.map lift ∈ right := List.mem_map_of_mem source
  exact CNF.mem_vars.mpr ⟨_,List.mem_append_right _ moved,true,by decide⟩

attribute [local irreducible] input atRound

theorem selected_keys : selected ⊆ keys input := by
  have inKeys (r : Clause Nat) (id : key r = r) (size : r.length ≤ 2) (scope : ∀ l ∈ r,l.1 ∈ input.vars) :
      r ∈ keys input := id ▸ List.mem_dedup.mpr (List.mem_map_of_mem (candidates_exact.mpr ⟨size,scope⟩))
  intro r used
  simp only [selected,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl
  · apply inKeys first (by decide) (by decide)
    intro l hl
    rcases List.mem_pair.mp hl with rfl | rfl
    · exact y_mem
    · exact z_mem
  · apply inKeys bridge (by decide) (by decide)
    intro l hl
    rcases List.mem_pair.mp hl with rfl | rfl
    · exact z_mem
    · exact w_mem
  · apply inKeys goal (by decide) (by decide)
    intro l hl
    rcases List.mem_pair.mp hl with rfl | rfl
    · exact y_mem
    · exact w_mem

theorem full_projection :
    atRound (input,selected) 1 = selected.filter ((atRound (prepare input) 1).contains) := by
  change atRound (input,selected) 1 = selected.filter ((atRound (input,keys input) 1).contains)
  exact round_one_project (f := input) (small := selected) (large := keys input) selected_keys

/-- A checked three-query run suffices to determine the full first round
on those queries and every later answer of the binary precheck at the endpoint. -/
theorem full_relay_skip (seen : atRound (input,selected) 1 = [first,bridge]) (later : Nat) :
    goal ∉ atRound (prepare input) (1+later) ∧
      viable (GuardImplicationTable.build (base (augmented (prepare input) (atRound (prepare input) (1+later)))))
        goal = false := by
  have result : selected.filter ((atRound (prepare input) 1).contains) = [first,bridge] :=
    full_projection.symm.trans seen
  have learned {q : Clause Nat} (listed : q ∈ [first,bridge]) : q ∈ atRound (prepare input) 1 := by
    rw [← result] at listed
    exact List.contains_iff_mem.mp (List.mem_filter.mp listed).2
  have firstLearned : Links (atRound (prepare input) 1) (12,false) (13,true) :=
    learned (show first ∈ [first,bridge] from List.mem_cons_self ..)
  have bridgeLearned : Links (atRound (prepare input) 1) (13,true) (26,true) :=
    learned (show bridge ∈ [first,bridge] from List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have chain : Relation.ReflTransGen (Links (atRound (prepare input) 1)) (12,false) (26,true) :=
    .tail (.single firstLearned) bridgeLearned
  have absent : goal ∉ atRound (prepare input) 1 := by
    intro used
    have listed := List.mem_filter.mpr ⟨(by simp [selected] : goal ∈ selected),List.contains_iff_mem.mpr used⟩
    rw [result] at listed
    exact (by decide : goal ∉ [first,bridge]) listed
  exact recorded_chain_skips chain absent later

theorem full_relay_no_residual (seen : atRound (input,selected) 1 = [first,bridge])
    (later : Nat) (r : CNF Nat) :
    (goal,some r) ∉ queries (prepare input) (atRound (prepare input) (1+later)) :=
  dead_query (full_relay_skip seen later).2 r

def verify : IO Unit := do
  let small : Problem := (input,selected)
  let out := atRound small 1
  if out != [first,bridge] then
    throw (IO.userError s!"Projected full round did not learn both links: {repr out}")
  let before := Capacity.inspect (residual input goal)
  let shortcut := viable (GuardImplicationTable.build (base (augmented small out))) goal
  let next := step small out
  if before != none || shortcut || next != out || close small != out then
    throw (IO.userError s!"Projected full round did not short-circuit the goal: {repr (before,shortcut,next)}")
  let limited := atRound control 1
  let later := step control limited
  if limited != [first] || later != [first,goal] then
    throw (IO.userError "The two-candidate comparison did not reproduce the old relay")
  IO.println s!"Projection onto three queries: {repr out}; goal initially undecided, then denied by the binary frame"
  IO.println s!"Two-query control: {repr limited} then {repr later}; projected full list keeps only the two adjacent links"

#eval verify

end CanonicalResidual.WidePairSupport.ConditionalCapacity.Feedback.BinaryChains.Replay
