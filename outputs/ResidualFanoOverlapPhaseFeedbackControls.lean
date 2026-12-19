import ResidualFanoOverlapPhaseFeedbackNative

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Phase.Feedback.Controls

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth
open CanonicalResidual.ProjectionWidth.RelativeBorder
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain

set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

def startSite : Site := ((4,5,6),11,1,2,3)
def middleSite : Site := ((7,8,9),21,11,12,13)
def endSite : Site := ((4,14,15),16,21,22,23)
def chainSites : List Site := [startSite,middleSite,endSite]
def pins : CNF Nat := [[(1,false)],[(4,false)],[(7,true)]]
def chain : CNF Nat := Overlap.packetBank chainSites ++ pins
def barePins : CNF Nat := [[(4,false)],[(7,true)]]

private def catalogSites : List Site := [middleSite,startSite,endSite]

private def chainInput : Base := (pins,locate catalogSites)
private def chainPlan : Plan := plan (frame chainInput,chainInput.2)
private def bareInput : Base := (barePins,locate catalogSites)
private def barePlan : Plan := plan (frame bareInput,bareInput.2)

private def firstMarks : Clause Nat := [(1,false)]
private def secondMarks : Clause Nat := [(11,true),(1,false)]
private def finalMarks : Clause Nat := [(11,true),(1,false),(21,false)]
private def assignment (ones : List Nat) (v : Nat) : Bool := ones.contains v

private theorem step_with_witnesses {p : Plan} {prior next : Clause Nat}
    (binary : Binary p) (order : p.1.2.filter next.contains = next) (kept : prior ⊆ next)
    (lo hi : Nat → Bool) (loModel : (basis p prior).eval lo = true)
    (hiModel : (basis p prior).eval hi = true)
    (outside : ∀ l ∈ p.1.2,l ∉ next → lo l.1 ≠ l.2 ∨ hi l.1 ≠ l.2)
    (inside : ∀ l ∈ next,l ∈ prior ∨ ∀ a, (basis p prior).eval a = true → a l.1 = l.2) :
    step p prior = next := by
  apply Eq.trans ?_ order
  unfold step
  apply List.filter_congr
  intro l onDeck
  have exactUnit := unitForced_exact (basis_binary binary prior) l
  by_cases hit : l ∈ next
  · rcases inside l hit with old | forced
    · simp [old,hit]
    · simp [exactUnit.mpr forced,hit]
  · have absent : l ∉ prior := fun seen => hit (kept seen)
    have off : unitForced (GuardImplicationTable.build (basis p prior),l) = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      rcases outside l onDeck hit with no | no
      · exact no (exactUnit.mp h lo loModel)
      · exact no (exactUnit.mp h hi hiModel)
    simp [off,absent,hit]

private theorem forced_unit {f : CNF Nat} {v : Nat} {b : Bool} {a : Nat → Bool}
    (unit : [(v,b)] ∈ f) (model : f.eval a = true) : a v = b := by
  have row := (CNF.eval_eq_true_iff ..).mp model _ unit
  simp only [Clause.eval_cons,Clause.eval_nil,Bool.or_false] at row
  exact (Literal.eval_eq_true_iff ..).mp row

private theorem forced_pair {f : CNF Nat} {v w : Nat} {b c : Bool} {a : Nat → Bool}
    (unit : [(v,!b)] ∈ f) (pair : [(v,b),(w,c)] ∈ f) (model : f.eval a = true) : a w = c := by
  have value := forced_unit unit model
  have row := (CNF.eval_eq_true_iff ..).mp model _ pair
  cases b <;> simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval,value] using row

private theorem first_step : step chainPlan [] = firstMarks := by
  apply step_with_witnesses (plan_binary _) (by decide +kernel) (List.nil_subset _)
    (assignment [7]) (assignment [7,11,12,13,21,22,23])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro l used
  simp only [firstMarks,List.mem_cons,List.not_mem_nil,or_false] at used
  subst l
  exact Or.inr (fun _ => forced_unit (by decide +kernel))

private def winner : Nat → Bool := assignment [5,6,7,11,12,13,14,15,16]

private theorem second_step : step chainPlan firstMarks = secondMarks := by
  apply step_with_witnesses (plan_binary _) (by decide +kernel) (by decide +kernel)
    winner (assignment [5,6,7,11,12,13,14,15,16,21,22,23])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro l used
  simp only [secondMarks,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl
  · exact Or.inr (fun _ => forced_pair (v := 4) (b := true) (by decide +kernel) (by decide +kernel))
  · exact Or.inl (by decide +kernel)

private theorem third_step : step chainPlan secondMarks = finalMarks := by
  apply step_with_witnesses (plan_binary _) (by decide +kernel) (by decide +kernel)
    winner winner (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro l used
  simp only [finalMarks,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl
  · exact Or.inl (by decide +kernel)
  · exact Or.inl (by decide +kernel)
  · exact Or.inr (fun _ => forced_pair (v := 7) (b := false) (by decide +kernel) (by decide +kernel))

private theorem final_step : step chainPlan finalMarks = finalMarks := by
  apply step_with_witnesses (plan_binary _) (by decide +kernel) (fun _ used => used)
    winner winner (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact fun _ used => Or.inl used

private theorem chain_fuel : chainPlan.1.2.length = 6 := by decide +kernel

theorem successive_phases :
    step chainPlan [] = firstMarks ∧ step chainPlan firstMarks = secondMarks ∧
    step chainPlan secondMarks = finalMarks ∧
    (11,true) ∉ firstMarks ∧ (11,true) ∈ secondMarks ∧
    (21,false) ∉ secondMarks ∧ (21,false) ∈ finalMarks ∧
    step chainPlan finalMarks = finalMarks :=
  ⟨first_step,second_step,third_step,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,final_step⟩

theorem chain_closure : close chainPlan = finalMarks := by
  rw [close,chain_fuel]
  change (step chainPlan)^[Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))] [] = _
  simp only [Function.iterate_succ_apply,Function.iterate_zero,id_eq,first_step,second_step,third_step,final_step]

private theorem chain_render :
    resolve chainInput = render ((frame chainInput,chainInput.2),gateRows chainInput.2,finalMarks) := by
  change render ((frame chainInput,chainInput.2),gateRows chainInput.2,close chainPlan) = _
  rw [chain_closure]

theorem single_pass_leaves_ternary : (Phase.substitute chainInput).any (fun r => r.length > 2) = true := by
  let packetRow : Clause Nat := [(11,true),(7,true),(8,true)]
  have mid_unfixed : fixed (GuardImplicationTable.build chainPlan.1.1,11) = none := by
    have width := (plan_binary (frame chainInput,chainInput.2)).1
    exact (fixed_none_iff width 11).mpr
      ⟨⟨assignment [7],by decide +kernel,by decide +kernel⟩,
       ⟨assignment [7,11,12,13,21,22,23],by decide +kernel,by decide +kernel⟩⟩
  apply List.any_eq_true.mpr
  refine ⟨packetRow,?_ ,by decide +kernel⟩
  change packetRow ∈ frame chainInput ++ bodies (GuardImplicationTable.build chainPlan.1.1,chainInput.2)
  apply List.mem_append.mpr
  right
  apply List.mem_flatMap.mpr
  refine ⟨(middleSite,11),by decide +kernel,?_⟩
  change packetRow ∈ body (GuardImplicationTable.build chainPlan.1.1,(middleSite,11))
  simp only [body,mid_unfixed]
  decide +kernel

theorem chain_binary : ∀ r ∈ resolve chainInput,r.length ≤ 2 := by
  rw [chain_render]
  decide +kernel

theorem chain_solved : chain.Satisfiable ∧ decideSubstituted (resolve chainInput) = some true := by
  have model : chain.eval winner = true := by decide +kernel
  have prepared : (resolve chainInput).eval winner = true := by rw [chain_render]; decide +kernel
  have narrow : ClauseMinimum.narrow (resolve chainInput) = true := (ClauseMinimum.narrow_exact _).mpr chain_binary
  have result : TwoSAT.solve (resolve chainInput) = true :=
    (TwoSAT.solve_eq_true_iff _).mpr ⟨chain_binary,winner,prepared⟩
  exact ⟨⟨winner,model⟩,by simp [decideSubstituted,narrow,result]⟩

theorem unseeded_fixed : step barePlan [] = [] := by
  apply step_with_witnesses (plan_binary _) (by decide +kernel) (List.nil_subset _)
    (assignment [7]) (assignment [1,2,3,7,11,12,13,21,22,23])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact fun _ used => (List.not_mem_nil used).elim

theorem unseeded_leaves_ternary : (resolve bareInput).any (fun r => r.length > 2) = true := by
  have unchanged : ∀ n : Nat,(step barePlan)^[n] [] = [] := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply,unseeded_fixed,ih]
  have empty : close barePlan = [] := unchanged _
  change (render ((frame bareInput,bareInput.2),gateRows bareInput.2,close barePlan)).any _ = true
  rw [empty]
  decide +kernel

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Phase.Feedback.Controls
