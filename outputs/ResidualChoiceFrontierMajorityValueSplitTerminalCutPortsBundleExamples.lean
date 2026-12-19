import ResidualChoiceFrontierMajorityValueSplitTerminalCutPortsBundle

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports.Bundle

open SignedSharing (Form Source)
open Merge (Edges Arc connected connected_exact)

def undecidedBody : Form := [(6,4,1),(6,1,5),(5,4,6),(4,5,1)]

private def hard : Query := (undecidedBody,5,6)

theorem body_pinned : Pinned hard := by
  let b (x : Nat) : Bool := x == 4 || x == 5
  refine ⟨b,?_,rfl,rfl⟩
  intro r listed
  change r ∈ undecidedBody at listed
  simp only [undecidedBody,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl
  · exact .inr rfl
  · exact .inl rfl
  · exact .inl rfl
  · exact .inl rfl

private theorem cut_lower {marks : Edges} (valid : Cut hard marks) : 3 ≤ marks.length := by
  let b := cutModel hard marks
  have ⟨works,lo0,hi0⟩ := cutModel_correct valid
  have lo : b 5 = true := lo0
  have hi : b 6 = false := hi0
  have on : b 6 = b 1 ∨ b 6 = b 5 := works (6,1,5) (by decide)
  have off : b 5 = b 4 ∨ b 5 = b 6 := works (5,4,6) (by decide)
  have one : b 1 = false := (on.resolve_right (fun h => Bool.noConfusion (hi.symm.trans (h.trans lo)))).symm.trans hi
  have four : b 4 = true := (off.resolve_right (fun h => Bool.noConfusion (lo.symm.trans (h.trans hi)))).symm.trans lo
  have taken {x y : Nat} (seen : (x,y) ∈ support hard.1) (different : b x ≠ b y) : (x,y) ∈ marks := by
    by_contra omitted
    have arc : Arc (remove (support hard.1) marks) x y := .inl (mem_remove.mpr ⟨seen,omitted⟩)
    have same : b x = b y := by
      apply Bool.eq_iff_iff.mpr
      change connected _ _ x = true ↔ connected _ _ y = true
      rw [connected_exact,connected_exact]
      exact ⟨fun h => h.tail arc,fun h => h.tail arc.symm⟩
    exact different same
  let edges : Finset (Nat × Nat) := {(1,4),(4,6),(5,6)}
  have sub : edges ⊆ marks.toFinset := by
    intro p h
    simp only [edges,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with eq | eq | eq <;> subst p <;> apply List.mem_toFinset.mpr <;> apply taken (by decide)
    · rw [one,four]
      decide
    · rw [four,hi]
      decide
    · rw [lo,hi]
      decide
  have measured : edges.card = 3 := by decide
  exact measured ▸ (Finset.card_le_card sub).trans (List.toFinset_card_le marks)

private theorem earlier_none {q : Query} (qpin : Pinned q)
    (fixedBranch : Branch.pick q.1 q.2 (Branch.pivots q) = none) (fixedPivot : Pivot.pick q.1 q.2 = none)
    (big : ∀ marks,Cut q marks → 3 ≤ marks.length) : Branch.solve q = none := by
  let g := component (support q.1) q.2.1
  have no : finds q g = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨marks,listed,test⟩ := List.any_eq_true.mp h
    obtain ⟨sub,count⟩ := (candidates_exact g marks).mp listed
    obtain ⟨permit,separated⟩ := (tests_exact q g marks).mp test
    have accepted : Cut q marks :=
      ⟨fun _ seen => component_subset _ _ (sub seen),permit,fun h => separated (root_walk.mp h)⟩
    have lower := big marks accepted
    omega
  have outside : oneException g = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have yes := finds_complete h qpin
    rw [no] at yes
    exact Bool.noConfusion yes
  have cut : decide q = none := by
    change decideView q g = none
    rw [decideView,no,outside]
    rfl
  have bstep : Branch.step q.2 (Branch.pivots q) q.1 = q.1 := by simp [Branch.step,fixedBranch]
  have pstep : Pivot.step q.2 q.1 = q.1 := by simp [Pivot.step,fixedPivot]
  have bcore : Branch.core q = q := by simp only [Branch.core,Function.iterate_fixed bstep]
  have pcore : Pivot.core q = q := by simp only [Pivot.core,Function.iterate_fixed pstep]
  simp only [Branch.solve,bcore,Pivot.solve,pcore,cut,Option.none_or]

theorem body_undecided : Branch.solve hard = none := by
  apply earlier_none body_pinned (big := fun _ h => cut_lower h) <;> decide +kernel

def equalityWitness : Form := [(5,2,6),(6,2,5)]

def freeWitness : Form := [(5,2,6),(2,6,5)]

def withEquality : Query := (equalityWitness ++ undecidedBody,5,6)

def withFreedom : Query := (freeWitness ++ undecidedBody,5,6)

private def signal (q : Query) : Region := ((5,6),discover q.1 (5,6) 2)

private theorem covered_branch {q : Query} {b : Bool}
    (cover : oneException (component (support q.1) q.2.1) = true)
    (spec : b = true ↔ Pinned q) : Branch.solve q = some b := by
  obtain ⟨v,result⟩ := decide_total (q := q) cover
  have same := Bool.eq_iff_iff.mpr ((decide_sound result).trans spec.symm)
  rw [same] at result
  exact Branch.solve_retains (Pivot.solve_retains result)

private theorem certifiedEquality : Branch.solve (equalityWitness,5,6) = some false := by
  apply covered_branch (by decide +kernel)
  constructor
  · intro impossible
    cases impossible
  · rintro ⟨b,works,lo,hi⟩
    have u : b 5 = b 2 ∨ b 5 = b 6 := works (5,2,6) (by decide)
    have v : b 6 = b 2 ∨ b 6 = b 5 := works (6,2,5) (by decide)
    have equal := u.elim (fun h => v.elim (fun g => h.trans g.symm) Eq.symm) id
    exact Bool.noConfusion (lo.symm.trans (equal.trans hi))

private theorem certifiedFreedom : Branch.solve (freeWitness,5,6) = some true := by
  apply covered_branch (by decide +kernel)
  refine ⟨fun _ => ?_,fun _ => rfl⟩
  refine ⟨fun x => x != 6,?_,rfl,rfl⟩
  intro r listed
  simp only [freeWitness,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl
  · exact .inl rfl
  · exact .inr rfl

private theorem proposal_of {q : Query} {r : Region} {b : Bool}
    (member : r.2 ∈ withinPins q r.1) (hasRows : (body q.1 r.2).isEmpty = false)
    (accepted : Branch.solve (body q.1 r.2,r.1) = some b) :
    proposal q r = some (Closure.summarized q r.1 (selectedInside r.2 (gathered q r.1) b) b) := by
  have h := List.contains_iff_mem.mpr member
  simp only [proposal,h,ite_true,scopedProposal,hasRows,Bool.not_false,accepted,Option.map_some]

private theorem signal_active (q : Query) (pins : q.2 = (5,6))
    (seed : 2 ∈ interiorNames q.1 (5,6)) : (signal q).2 ∈ withinPins q (signal q).1 := by
  have part := (discover_valid seed).1
  apply withinPins_exact.mpr
  refine ⟨part,?_,?_⟩
  · intro h
    have neq := (parts_interior part h).2.1
    change q.2.1 ≠ 5 at neq
    exact neq (congrArg Prod.fst pins)
  · intro h
    have neq := (parts_interior part h).2.2
    change q.2.2 ≠ 6 at neq
    exact neq (congrArg Prod.snd pins)

theorem comparison_same_support : (support withEquality.1).toFinset = (support withFreedom.1).toFinset := by
  decide +kernel

theorem equality_absorbs_undecided_body :
    proposal withEquality (signal withEquality) = some ([],5,5) := by
  have used := signal_active withEquality rfl (by decide)
  have localEq : body withEquality.1 (signal withEquality).2 = equalityWitness := by decide +kernel
  have recognized : Branch.solve (body withEquality.1 (signal withEquality).2,(signal withEquality).1) = some false := by
    rw [localEq]
    exact certifiedEquality
  have trimmed := proposal_of used (by rw [localEq]; rfl) recognized
  have target : Closure.summarized withEquality (5,6) (gathered withEquality (5,6)) false = ([],5,5) := by
    decide +kernel
  rw [trimmed]
  exact congrArg some target

theorem freedom_keeps_undecided_body :
    proposal withFreedom (signal withFreedom) = some hard := by
  have used := signal_active withFreedom rfl (by decide)
  have localEq : body withFreedom.1 (signal withFreedom).2 = freeWitness := by decide +kernel
  have recognized : Branch.solve (body withFreedom.1 (signal withFreedom).2,(signal withFreedom).1) = some true := by
    rw [localEq]
    exact certifiedFreedom
  have trimmed := proposal_of used (by rw [localEq]; rfl) recognized
  have target : Closure.summarized withFreedom (5,6) (signal withFreedom).2 true = hard := by
    decide +kernel
  rw [trimmed]
  exact congrArg some target

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports.Bundle
