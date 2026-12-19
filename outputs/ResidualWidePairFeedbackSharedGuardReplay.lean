import ResidualWidePairFeedbackSharedGuard

/-! Adding one more hidden link and gate to the two-round relay does not
produce a third round when the final denial opens both gates together. -/
namespace CanonicalResidual.WidePairSupport.ConditionalCapacity.Feedback.BinaryChains.SharedGuardReplay

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open ImplicationCover (base)
open CachedDenials (key keys viable)
open TwoClauseConsequences (candidates_exact)
open ConditionalCapacity.Replay (twoGuards)
open Feedback.Replay (first)
open BinaryChains.Replay (bridge)
open SharedGuard (endpoint Visible)

set_option maxHeartbeats 2200000
set_option maxRecDepth 20000

def lift (l : Literal Nat) : Literal Nat :=
  if l.1 == 12 then (40,l.2) else if l.1 == 13 then (27,!l.2) else (l.1+28,l.2)

def extra : CNF Nat := twoGuards.map (List.map lift)
def freshGate : Clause Nat := [(12,true),(41,true),(40,false)]
def beforeOuterGate : CNF Nat := GuardedRelay.wrapped ++ extra
def extended : CNF Nat := beforeOuterGate ++ [freshGate]
def escape : Clause Nat := endpoint 12 41
def secondBridge : Clause Nat := [(27,false),(40,true)]
def chosen : CNF Nat := [first,bridge,GuardedRelay.target,secondBridge,escape]
def firstBatch : CNF Nat := [first,bridge,secondBridge]

private def witness (x : Nat) : Bool :=
  [0,5,7,10,13,14,17,21,25,26,27,28,31,35,39,40].contains x

private theorem common_model : beforeOuterGate.eval witness = true := by decide +kernel
private theorem model_y : extended.eval (Function.update witness 12 true) = true := by decide +kernel
private theorem model_u : extended.eval (Function.update witness 41 true) = true := by decide +kernel

theorem extended_sat : extended.Satisfiable := ⟨_,model_y⟩

theorem extended_width : ∀ c ∈ extended, c.length ≤ 3 := by
  have widths : extended.all (fun c => decide (c.length ≤ 3)) = true := by decide +kernel
  exact fun c used => of_decide_eq_true (List.all_eq_true.mp widths c used)

private theorem chosen_checks : chosen.all (fun c => (key c == c) && decide (c.length ≤ 2) &&
    c.all (fun l => decide (l.1 ∈ extended.vars))) = true := by decide +kernel

private theorem inner_gate_mem : GuardedRelay.gate ∈ extended := by
  apply List.mem_append_left _ (List.mem_append_left _ _)
  rw [GuardedRelay.wrapped]
  exact List.mem_append_right _ (by simp)

private theorem outer_gate_mem : freshGate ∈ extended := List.mem_append_right _ (by simp)

private theorem base_common : (base extended).eval witness = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c used
  obtain ⟨raw,width⟩ := List.mem_filter.mp used
  change c ∈ beforeOuterGate ++ [freshGate] at raw
  rcases List.mem_append.mp raw with old | guard
  · exact (CNF.eval_eq_true_iff ..).mp common_model c old
  · obtain rfl := List.mem_singleton.mp guard
    exact ((by decide : ¬ freshGate.length ≤ 2) (of_decide_eq_true width)).elim

attribute [local irreducible] extended atRound

theorem chosen_keys : chosen ⊆ keys extended := by
  intro c used
  obtain ⟨normal,scope⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp chosen_checks c used)
  obtain ⟨unchanged,short⟩ := Bool.and_eq_true_iff.mp normal
  have orig : c ∈ TwoClauseConsequences.candidates extended := candidates_exact.mpr
    ⟨of_decide_eq_true short,fun l hl => of_decide_eq_true (List.all_eq_true.mp scope l hl)⟩
  exact (beq_iff_eq.mp unchanged) ▸ List.mem_dedup.mpr (List.mem_map_of_mem orig)

theorem first_projection (seen : atRound (extended,chosen) 1 = firstBatch) :
    first ∈ atRound (prepare extended) 1 ∧ bridge ∈ atRound (prepare extended) 1 ∧
    secondBridge ∈ atRound (prepare extended) 1 ∧ GuardedRelay.target ∉ atRound (prepare extended) 1 ∧
    escape ∉ atRound (prepare extended) 1 := by
  have projected := (round_one_project (f := extended) (small := chosen) (large := keys extended) chosen_keys).symm.trans seen
  change chosen.filter ((atRound (prepare extended) 1).contains) = firstBatch at projected
  have exactAt {c : Clause Nat} (candidate : c ∈ chosen) : c ∈ atRound (prepare extended) 1 ↔ c ∈ firstBatch := by
    rw [← projected,List.mem_filter,List.contains_iff_mem]
    simp only [candidate,true_and]
  exact ⟨(exactAt (by simp [chosen])).mpr (by simp [firstBatch]),
    (exactAt (by simp [chosen])).mpr (by simp [firstBatch]),
    (exactAt (by simp [chosen])).mpr (by simp [firstBatch]),
    fun hit => (by decide : GuardedRelay.target ∉ firstBatch) ((exactAt (by simp [chosen])).mp hit),
    fun hit => (by decide : escape ∉ firstBatch) ((exactAt (by simp [chosen])).mp hit)⟩

private theorem link_free {v : Nat} {l r : Literal Nat} (left : l.1 ≠ v) (right : r.1 ≠ v) :
    SharedGuard.Free v (edge l r) := by
  intro k used
  rcases List.mem_pair.mp used with rfl | rfl
  · exact left
  · exact right

private theorem visible_bridge {f : CNF Nat} (used : bridge ∈ f) : Visible f 12 41 (13,true) (26,true) :=
  ⟨edge (13,true) (26,true),.inl rfl,link_free (by decide) (by decide),link_free (by decide) (by decide),.inl used⟩

private theorem visible_gate {f : CNF Nat} (used : GuardedRelay.gate ∈ f) :
    Visible f 12 41 (26,true) (27,true) := by
  refine ⟨[(27,true),(26,false)],.inr rfl,?_,?_,.inr used⟩
  all_goals
    intro k hk
    rcases List.mem_pair.mp hk with rfl | rfl <;> decide

private theorem visible_second_bridge {f : CNF Nat} (used : secondBridge ∈ f) :
    Visible f 12 41 (27,true) (40,true) :=
  ⟨edge (27,true) (40,true),.inl rfl,link_free (by decide) (by decide),link_free (by decide) (by decide),.inl used⟩

theorem full_second_round (seen : atRound (extended,chosen) 1 = firstBatch) :
    GuardedRelay.target ∉ atRound (prepare extended) 1 ∧ escape ∉ atRound (prepare extended) 1 ∧
    viable (GuardImplicationTable.build (base (augmented (prepare extended) (atRound (prepare extended) 1))))
      escape = true ∧ escape ∈ atRound (prepare extended) 2 := by
  obtain ⟨source,link,nextLink,innerAbsent,outerAbsent⟩ := first_projection seen
  have live := SharedGuard.binary_live_of_flips (i := 1) (y := 12) (u := 41) (by decide) (by decide)
    (by decide) base_common model_y model_u outerAbsent
  refine ⟨innerAbsent,outerAbsent,live,?_⟩
  refine SharedGuard.next_round (i := 1) (l := (13,true)) (r := (40,true))
    (chosen_keys (by simp [chosen,escape])) live (by decide) (by decide) (by decide) (by decide) (by decide)
    (List.mem_append_right _ source) (List.mem_append_left _ outer_gate_mem) ?_
  exact ((Relation.ReflTransGen.single (visible_bridge (List.mem_append_right _ link))).tail
    (visible_gate (List.mem_append_left _ inner_gate_mem))).tail
    (visible_second_bridge (List.mem_append_right _ nextLink))

def verify : IO Unit := do
  let prior := atRound (extended,chosen) 1
  if prior != firstBatch then
    throw (IO.userError s!"Unexpected first-round projection: {repr prior}")
  IO.println s!"Shared-guard relay first-round projection: {repr prior}"

#eval verify

end CanonicalResidual.WidePairSupport.ConditionalCapacity.Feedback.BinaryChains.SharedGuardReplay
