import ResidualConditionalHornGroupedClosure
import ResidualConditionalHornFusionClosureControls
import ResidualConditionalHornConflictLadder

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.Controls

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction

set_option maxRecDepth 23500
set_option maxHeartbeats 6500000

abbrev three := FusionClosure.Controls.threeAlternatives

theorem three_way_absorbed : FusionClosure.attempt three = none ∧ attempt three = some false :=
  ⟨FusionClosure.Controls.three_alternatives_escape.2,by decide +kernel⟩

def headL (n : Nat) : Lit := (2*n+2,true)
def headR (n : Nat) : Lit := (2*n+3,true)
def head (n : Nat) : Row := [headL n,headR n]

def arms (n : Nat) : Rows := (List.range n).map (fun i => [headL n,headR n,(2*i,true)])

def source (n : Nat) : Rows :=
  (arms n ++ Ladder.source n) ++ [[flip (headL n)],[flip (headR n)]]

theorem source_count (n : Nat) : (source n).length = 2*n+4 := by
  simp only [source,arms,Ladder.source_size,List.length_append,List.length_map,List.length_range,
    List.length_cons,List.length_nil]
  omega

theorem source_width (n : Nat) : WidthThree (source n) := by
  intro r used
  rcases List.mem_append.mp used with main | final
  · rcases List.mem_append.mp main with guard | ladder
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp guard
      exact le_rfl
    · exact (Ladder.source_horn_width n).2 r ladder
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at final
    rcases final with rfl | rfl <;> simp

private theorem arm_source {n i : Nat} (hi : i < n) : [headL n,headR n,(2*i,true)] ∈ source n :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.mpr hi)))

theorem head_pins_all_ports (n : Nat) :
    Ladder.ports n ⊆ (pins (layouts (source n)) (head n)).map Prod.fst := by
  intro v used
  obtain ⟨i,h,rfl⟩ := List.mem_map.mp used
  exact List.mem_map_of_mem (f := Prod.fst) (tail_offered (arm_source (List.mem_range.mp h)))

theorem forced_body_binary (n : Nat) :
    ∀ r ∈ (source n).restrictList (pins (layouts (source n)) (head n)),r.length ≤ 2 := by
  refine SourceBackdoor.restrict_cover_binary (source_width n) ?_ (head_pins_all_ports n)
  intro scope offered
  obtain ⟨r,used,three,rfl⟩ := SourceBackdoor.supports_mem.mp offered
  rcases List.mem_append.mp used with main | final
  · rcases List.mem_append.mp main with guard | ladder
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp guard
      exact ⟨2*i,by simp,List.mem_map_of_mem hi⟩
    · rcases List.mem_cons.mp ladder with rfl | tail
      · simp at three
      · rcases List.mem_append.mp tail with middle | endRow
        · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp middle
          exact ⟨2*i,by simp [Ladder.link],List.mem_map_of_mem hi⟩
        · obtain rfl := List.mem_singleton.mp endRow
          simp at three
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at final
    rcases final with rfl | rfl <;> simp at three

theorem original_entails_head {n : Nat} {a : Nat → Bool} (model : (source n).eval a = true) :
    (head n).eval a = true := by
  cases value : (head n).eval a
  · have restricted : (Ladder.source n).eval a = true :=
      (CNF.eval_eq_true_iff ..).mpr (fun r hr => (CNF.eval_eq_true_iff ..).mp model r
        (List.mem_append_left _ (List.mem_append_right _ hr)))
    obtain ⟨i,hi,off⟩ := (Ladder.projection_exact n a).mp ⟨a,restricted,fun _ _ => rfl⟩
    have forced := false_head_forces_pins model value (2*i,true) (tail_offered (arm_source hi))
    exact (Bool.false_ne_true (off.symm.trans forced)).elim
  · rfl

theorem arbitrary_group_promoted {n : Nat} (positive : 0 < n) :
    head n ∈ close (prepare (source n)) := by
  have offered : head n ∈ heads (layouts (source n)) := head_offered (arm_source positive)
  apply close_promotes offered
  exact (group_rejects_iff (forced_body_binary n) (after_width (source n) _)).mpr
    (fun _ model _ => original_entails_head model)

theorem arbitrary_group_refuted {n : Nat} (positive : 0 < n) :
    attempt (source n) = some false := by
  let f := source n
  let known := close (prepare f)
  have absent (l : Lit) (unit : [flip l] ∈ f) : [flip l] ∈ known :=
    seed_in_close (List.mem_filter.mpr ⟨unit,by simp⟩)
  have hasL : [flip (headL n)] ∈ known :=
    absent _ (List.mem_append_right _ List.mem_cons_self)
  have hasR : [flip (headR n)] ∈ known :=
    absent _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have no : TwoSAT.solve known = false := by
    apply Bool.eq_false_of_not_eq_true
    intro yes
    obtain ⟨a,proof⟩ := ((TwoSAT.solve_eq_true_iff _).mp yes).2
    have every := (CNF.eval_eq_true_iff ..).mp proof
    have atL : a (2*n+2) = false := by
      simpa [headL,flip,Clause.eval_cons,Clause.eval_nil,Literal.eval] using every _ hasL
    have atR : a (2*n+3) = false := by
      simpa [headR,flip,Clause.eval_cons,Clause.eval_nil,Literal.eval] using every _ hasR
    have target := every _ (arbitrary_group_promoted positive)
    simp [head,headL,headR,Clause.eval_cons,Clause.eval_nil,Literal.eval,atL,atR] at target
  have guard : f.all (fun r => decide (r.length ≤ 3)) = true :=
    List.all_eq_true.mpr (fun r hr => decide_eq_true (source_width n r hr))
  change (if f.all (fun r => decide (r.length ≤ 3)) then finish f known else none) = some false
  simp [guard,finish,no]

#print axioms three_way_absorbed
#print axioms source_count
#print axioms head_pins_all_ports
#print axioms forced_body_binary
#print axioms original_entails_head
#print axioms arbitrary_group_promoted
#print axioms arbitrary_group_refuted

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.Controls
