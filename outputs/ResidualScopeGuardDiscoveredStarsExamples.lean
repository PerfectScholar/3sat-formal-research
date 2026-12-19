import ResidualScopeGuardDiscoveredStarsNative

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.Discovered.Examples

open Cslib.Logic.PL
open GuardedCoreProjection (Projects)

private def aRow : Clause Nat := [(1,true),(0,true),(3,true)]
private def bRow : Clause Nat := [(1,false),(0,false),(4,true)]
private def cRow : Clause Nat := [(1,true),(4,false),(5,true)]
private def dRow : Clause Nat := [(2,true),(0,true),(4,false)]
private def eRow : Clause Nat := [(2,false),(0,false),(3,false)]

def left : CNF Nat := [aRow,bRow,cRow]
def right : CNF Nat := [dRow,eRow]
def cross : CNF Nat := [aRow,bRow,dRow,eRow]

private def taut (v : Nat) : Clause Nat := [(v,false),(v,true)]

def header (protect : Bool) : CNF Nat := (if protect then [taut 0] else []) ++ [taut 3,taut 4,taut 5]

def input (protect : Bool) : CNF Nat := header protect ++ left ++ right

theorem controls_equivalent (a : Nat → Bool) : (input true).eval a = (input false).eval a := by
  have yes : (taut 0).eval a = true := by
    cases h : a 0 <;> simp [taut,Clause.eval_cons,Literal.eval,h]
  change CNF.eval a (taut 0 :: input false) = CNF.eval a (input false)
  simp [CNF.eval_cons,yes]

private theorem left_star (p : Bool) : star (input p) 1 = left := by cases p <;> decide +kernel
private theorem right_star (p : Bool) : star (input p) 2 = right := by cases p <;> decide +kernel
private theorem cross_star : star (input false) 0 = cross := by decide +kernel

private theorem left_lift (a : Nat → Bool) :
    ∃ b, left.eval (Function.update a 1 b) = true := by
  refine ⟨!a 0 || a 4,?_⟩
  cases h : a 0 <;> cases j : a 4 <;>
    simp [left,aRow,bRow,cRow,CNF.eval_cons,Clause.eval_cons,Literal.eval,Function.update_of_ne,h,j]

private theorem right_lift (a : Nat → Bool) :
    ∃ b, right.eval (Function.update a 2 b) = true := by
  refine ⟨!a 0,?_⟩
  cases h : a 0 <;> simp [right,dRow,eRow,CNF.eval_cons,Clause.eval_cons,Literal.eval,Function.update_of_ne,h]

private theorem cross_lift (a : Nat → Bool) :
    ∃ b, cross.eval (Function.update a 0 b) = true := by
  refine ⟨!((a 1 || a 3) && (a 2 || !a 4)),?_⟩
  cases p : a 1 <;> cases q : a 2 <;> cases y : a 3 <;> cases z : a 4 <;>
    simp [cross,aRow,bRow,dRow,eRow,CNF.eval_cons,Clause.eval_cons,Literal.eval,Function.update_of_ne,p,q,y,z]

private theorem empty_projection {f : CNF Nat} {v : Nat} {names : List Nat} (absent : v ∉ names)
    (lift : ∀ a : Nat → Bool, ∃ b, f.eval (Function.update a v b) = true) (a : Nat → Bool) :
    CNF.eval a ([] : CNF Nat) = true ↔ Projects f names a := by
  refine ⟨fun _ => ?_,fun _ => rfl⟩
  obtain ⟨b,model⟩ := lift a
  refine ⟨_,model,?_⟩
  intro w hw
  have different : w ≠ v := by
    intro same
    exact absent (same ▸ hw)
  exact Function.update_of_ne different b a

private theorem eligible_of_lift {f : CNF Nat} {v : Nat}
    (off : (base f).distinctVars.contains v = false) (someRow : (star f v).isEmpty = false)
    (shape : BatchBinary.shape (LocalBinary.start (star f v)) = true)
    (pivot : CommonPivot.common (LocalBinary.start (star f v)).2 v = true)
    (lift : ∀ a : Nat → Bool, ∃ b, (star f v).eval (Function.update a v b) = true) :
    eligible f v = true := by
  have absent : v ∉ exterior f v := by
    intro used
    have impossible := (List.mem_filter.mp used).2
    simp at impossible
  have hit := Distributed.projectOne_complete (q := (star f v,exterior f v)) shape (Or.inr ⟨v,pivot⟩)
    (g := []) (fun r hr => (List.not_mem_nil hr).elim) (empty_projection absent lift)
  simp only [eligible,off,someRow,hit,Bool.not_false,Bool.true_and]

private theorem left_eligible (p : Bool) : eligible (input p) 1 = true := by
  apply eligible_of_lift (v := 1)
  · cases p <;> decide +kernel
  · rw [left_star]
    decide +kernel
  · rw [left_star]
    decide +kernel
  · rw [left_star]
    decide +kernel
  · rw [left_star]
    exact left_lift

private theorem right_eligible (p : Bool) : eligible (input p) 2 = true := by
  apply eligible_of_lift (v := 2)
  · cases p <;> decide +kernel
  · rw [right_star]
    decide +kernel
  · rw [right_star]
    decide +kernel
  · rw [right_star]
    decide +kernel
  · rw [right_star]
    exact right_lift

private theorem cross_eligible : eligible (input false) 0 = true := by
  apply eligible_of_lift (v := 0)
  · decide +kernel
  · rw [cross_star]
    decide +kernel
  · rw [cross_star]
    decide +kernel
  · rw [cross_star]
    decide +kernel
  · rw [cross_star]
    exact cross_lift

private def catalog (p : Bool) : List (CNF Nat) := if p then [left,right] else [left,right,cross]
private def picked (p : Bool) : List (CNF Nat) := if p then [left,right] else [left,cross]

attribute [local irreducible] eligible candidates groups coverage solve Distributed.projectOne
  Distributed.boundary Distributed.compile Distributed.solve

private theorem enters {f : CNF Nat} {v : Nat} (listed : v ∈ f.distinctVars) (good : eligible f v = true) :
    star f v ∈ candidates f := by
  unfold candidates
  exact List.mem_dedup.mpr (List.mem_map_of_mem (List.mem_filter.mpr ⟨listed,good⟩))

private theorem marked (p : Bool) (v : Nat) (h : (base (input p)).distinctVars.contains v = true) :
    eligible (input p) v = false := by simp only [eligible,h,Bool.not_true,Bool.false_and]

theorem unprotected_pivot_filter :
    (input false).distinctVars.filter (eligible (input false)) =
      (input false).distinctVars.filter ([0,1,2] : List Nat).contains := by
  apply List.filter_congr
  intro v hv
  have names : (input false).distinctVars ⊆ [0,1,2,3,4,5] := by decide +kernel
  have seen := names hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
  rcases seen with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cross_eligible.trans (by decide +kernel)
  · exact (left_eligible false).trans (by decide +kernel)
  · exact (right_eligible false).trans (by decide +kernel)
  · exact (marked false 3 (by decide +kernel)).trans (by decide +kernel)
  · exact (marked false 4 (by decide +kernel)).trans (by decide +kernel)
  · exact (marked false 5 (by decide +kernel)).trans (by decide +kernel)

theorem candidates_spec (p : Bool) (g : CNF Nat) : g ∈ candidates (input p) ↔ g ∈ catalog p := by
  have names : (input p).distinctVars ⊆ [0,1,2,3,4,5] := by cases p <;> decide +kernel
  have leftSeen : left ∈ candidates (input p) := (left_star p) ▸
    enters (v := 1) (by cases p <;> decide +kernel) (left_eligible p)
  have rightSeen : right ∈ candidates (input p) := (right_star p) ▸
    enters (v := 2) (by cases p <;> decide +kernel) (right_eligible p)
  constructor
  · intro has
    obtain ⟨v,active,good,rfl⟩ := candidate_origin has
    have whereFrom := names active
    simp only [List.mem_cons,List.not_mem_nil,or_false] at whereFrom
    rcases whereFrom with rfl | rfl | rfl | rfl | rfl | rfl
    · cases p
      · simp [catalog,cross_star]
      · rw [marked true 0 (by decide +kernel)] at good
        contradiction
    · cases p <;> simp [catalog,left_star]
    · cases p <;> simp [catalog,right_star]
    · have h : (base (input p)).distinctVars.contains 3 = true := by cases p <;> decide +kernel
      rw [marked p 3 h] at good
      contradiction
    · have h : (base (input p)).distinctVars.contains 4 = true := by cases p <;> decide +kernel
      rw [marked p 4 h] at good
      contradiction
    · have h : (base (input p)).distinctVars.contains 5 = true := by cases p <;> decide +kernel
      rw [marked p 5 h] at good
      contradiction
  · cases p with
    | false =>
      intro inCat
      simp only [catalog,Bool.false_eq_true,ite_false,List.mem_cons,List.not_mem_nil,or_false] at inCat
      rcases inCat with rfl | rfl | rfl
      · exact leftSeen
      · exact rightSeen
      · exact cross_star ▸ enters (v := 0) (by decide +kernel) cross_eligible
    | true =>
      intro inCat
      simp only [catalog,ite_true,List.mem_cons,List.not_mem_nil,or_false] at inCat
      rcases inCat with rfl | rfl
      · exact leftSeen
      · exact rightSeen

theorem groups_spec (p : Bool) (g : CNF Nat) : g ∈ groups (input p) ↔ g ∈ picked p := by
  have same : ((candidates (input p)).any (strict g)) = ((catalog p).any (strict g)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true,candidates_spec]
  have selected : maximal (catalog p) = picked p := by cases p <;> decide +kernel
  rw [← selected]
  simp only [groups,maximal,List.mem_filter,same,candidates_spec]

theorem source_covered (p : Bool) : coverage (input p) = true := by
  apply (coverage_iff _).mpr
  have rest : pending (input p) = left ++ right := by cases p <;> decide +kernel
  rw [rest]
  intro r used
  rcases List.mem_append.mp used with there | there
  · exact List.mem_flatten.mpr ⟨left,(candidates_spec _ _).mpr (by cases p <;> simp [catalog]),there⟩
  · exact List.mem_flatten.mpr ⟨right,(candidates_spec _ _).mpr (by cases p <;> simp [catalog]),there⟩

private theorem protected_laminar : Laminar (candidates (input true)) := by
  have disjoint : ∀ r ∈ left, r ∉ right := by decide +kernel
  intro g hg h hh hit
  have fromG := (candidates_spec _ _).mp hg
  have fromH := (candidates_spec _ _).mp hh
  simp only [catalog,ite_true,List.mem_cons,List.not_mem_nil,or_false] at fromG fromH
  rcases fromG with rfl | rfl <;> rcases fromH with rfl | rfl
  · exact Or.inl (List.Subset.refl _)
  · obtain ⟨r,here,there⟩ := hit
    exact (disjoint r here there).elim
  · obtain ⟨r,here,there⟩ := hit
    exact (disjoint r there here).elim
  · exact Or.inl (List.Subset.refl _)

theorem protected_decided : solve (input true) = some true := by
  have width : ∀ r ∈ input true, r.length ≤ 3 := by decide +kernel
  have ready := solve_complete width (source_covered true) protected_laminar
  cases h : solve (input true) with
  | none => simp [h] at ready
  | some b =>
    have model : (input true).Satisfiable := ⟨fun v => v != 0,by decide +kernel⟩
    rw [(solve_exact h).mpr model]

private theorem shared_left (v : Nat) (here : v ∈ left.vars) (there : v ∈ cross.vars) :
    v ∈ Distributed.boundary (layout (input false)) left := by
  exact (Distributed.boundary_mem (p := layout (input false)) (f := left)).mpr
    ⟨here,Or.inr ⟨cross,(groups_spec false cross).mpr (by simp [picked]),
    by decide +kernel,there⟩⟩

private def repairs (i v : Nat) : Bool := v == i || v == 4 || v == 5

theorem crossing_left_declines :
    Distributed.projectOne (left,Distributed.boundary (layout (input false)) left) = none := by
  cases h : Distributed.projectOne (left,Distributed.boundary (layout (input false)) left) with
  | none => rfl
  | some g =>
    obtain ⟨narrow,exactView⟩ := Distributed.projectOne_sound h
    have r0 : g.eval (repairs 0) = true := (exactView _).mpr ⟨repairs 0,by decide +kernel,fun _ _ => rfl⟩
    have r1 : g.eval (repairs 1) = true := (exactView _).mpr ⟨repairs 1,by decide +kernel,fun _ _ => rfl⟩
    have r3 : g.eval (repairs 3) = true := (exactView _).mpr ⟨repairs 3,by decide +kernel,fun _ _ => rfl⟩
    have closure := BinaryCoreSummary.widthTwo_majority g (fun r hr => (narrow r hr).1) _ _ _ r0 r1 r3
    let center (v : Nat) := BoundaryStates.majority (repairs 0 v) (repairs 1 v) (repairs 3 v)
    obtain ⟨w,model,pins⟩ := (exactView center).mp closure
    have x := (pins 0 (shared_left 0 (by decide +kernel) (by decide +kernel))).trans (show center 0 = false by rfl)
    have p := (pins 1 (shared_left 1 (by decide +kernel) (by decide +kernel))).trans (show center 1 = false by rfl)
    have y := (pins 3 (shared_left 3 (by decide +kernel) (by decide +kernel))).trans (show center 3 = false by rfl)
    have row := (CNF.eval_eq_true_iff ..).mp model aRow (by simp [left])
    simp [aRow,Clause.eval_cons,Literal.eval,x,p,y] at row

theorem crossing_declines : solve (input false) = none := by
  have seen : left ∈ (layout (input false)).2 := (groups_spec false left).mpr (by simp [picked])
  have absent : none ∈ Distributed.reports (layout (input false)) := by
    unfold Distributed.reports
    apply List.mem_map.mpr
    exact ⟨left,seen,crossing_left_declines⟩
  have bad : (Distributed.reports (layout (input false))).all Option.isSome = false := by
    cases h : (Distributed.reports (layout (input false))).all Option.isSome
    · rfl
    · have absurd := List.all_eq_true.mp h none absent
      cases absurd
  simp [solve,source_covered,Distributed.solve,Distributed.compile,bad]

def supplied : Distributed.Network := (header false,[left,right])

theorem supplied_exact : Distributed.formula supplied = input false := by
  change header false ++ (left ++ (right ++ [])) = (header false ++ left) ++ right
  rw [List.append_nil,List.append_assoc]

theorem supplied_decided : Distributed.solve supplied = some true := by
  have localReports : ∀ g ∈ supplied.2,
      (Distributed.projectOne (g,Distributed.boundary supplied g)).isSome = true := by
    intro g present
    change g ∈ [left,right] at present
    simp only [List.mem_cons,List.not_mem_nil,or_false] at present
    rcases present with rfl | rfl
    · have off : 1 ∉ Distributed.boundary supplied left := by decide +kernel
      exact Distributed.projectOne_complete
        (show BatchBinary.shape (LocalBinary.start left) = true by decide +kernel)
        (Or.inr ⟨1,show CommonPivot.common (LocalBinary.start left).2 1 = true by decide +kernel⟩)
        (g := []) (fun _ used => (List.not_mem_nil used).elim) (empty_projection off left_lift)
    · have off : 2 ∉ Distributed.boundary supplied right := by decide +kernel
      exact Distributed.projectOne_complete
        (show BatchBinary.shape (LocalBinary.start right) = true by decide +kernel)
        (Or.inr ⟨2,show CommonPivot.common (LocalBinary.start right).2 2 = true by decide +kernel⟩)
        (g := []) (fun _ used => (List.not_mem_nil used).elim) (empty_projection off right_lift)
  have short : ∀ r ∈ supplied.1, r.length ≤ 2 := by decide +kernel
  have ready := Distributed.compile_complete short localReports
  cases h : Distributed.compile supplied with
  | none => simp [h] at ready
  | some g =>
    have answer : Distributed.solve supplied = some (Cslib.Complexity.TwoSAT.solve g) := by simp [Distributed.solve,h]
    have model : (Distributed.formula supplied).Satisfiable := by
      rw [supplied_exact]
      exact ⟨fun v => v != 0,by decide +kernel⟩
    rw [(Distributed.solve_exact answer).mpr model] at answer
    exact answer

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.Discovered.Examples
