import ResidualChoiceFrontierMajorityValueSplitTerminalCutPortsSchedule

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports.Closure

open SignedSharing (Form)

def equalityDemo : Query := ([(2,5,4),(4,3,5),(5,3,4)],2,5)

private def equalityAfter : Query := ([(2,4,4)],2,4)

private def equalityEmpty : Query := ([],2,2)

private def localEq : Form := [(4,3,5),(5,3,4)]

private theorem bridge_equal {b : Nat → Bool} (model : SignedSharing.Source localEq b) : b 4 = b 5 := by
  have first : b 4 = b 3 ∨ b 4 = b 5 := model (4,3,5) (by decide)
  have second : b 5 = b 3 ∨ b 5 = b 4 := model (5,3,4) (by decide)
  exact first.elim (fun h => second.elim (fun g => h.trans g.symm) Eq.symm) id

private theorem local_eq_negative : Branch.solve (localEq,4,5) = some false := by
  have cover : oneException (component (support localEq) 4) = true := by decide +kernel
  obtain ⟨b,answer⟩ := decide_total (q := (localEq,4,5)) cover
  have no : ¬ Pinned (localEq,4,5) := by
    rintro ⟨h,valid,x,y⟩
    exact Bool.noConfusion (x.symm.trans ((bridge_equal valid).trans y))
  have off := Bool.eq_false_iff.mpr (fun yes => no ((decide_sound answer).mp yes))
  rw [off] at answer
  exact Branch.solve_retains (Pivot.solve_retains answer)

private theorem equality_demo_unsat : ¬ Pinned equalityDemo := by
  rintro ⟨b,works,lo,hi⟩
  have eq : b 4 = b 5 := bridge_equal (fun r h => works r (List.mem_cons_of_mem _ h))
  have contradictionRow : b 2 = b 5 ∨ b 2 = b 4 := works (2,5,4) (by decide)
  have impossible := contradictionRow.elim id (fun h => h.trans eq)
  exact Bool.noConfusion (lo.symm.trans (impossible.trans hi))

private theorem branch_no_of_fixed_unsat {q : Query} (br : Branch.pick q.1 q.2 (Branch.pivots q) = none)
    (pv : Pivot.pick q.1 q.2 = none) (no : ¬ Pinned q)
    (topology : oneException (component (support q.1) q.2.1) = false) : Branch.solve q = none := by
  have misses : finds q (component (support q.1) q.2.1) = false :=
    Bool.eq_false_iff.mpr (fun yes => no (finds_sound yes))
  have cut : decide q = none := by
    unfold decide decideView
    rw [misses,topology]
    rfl
  have bstep : Branch.step q.2 (Branch.pivots q) q.1 = q.1 := by simp [Branch.step,br]
  have pstep : Pivot.step q.2 q.1 = q.1 := by simp [Pivot.step,pv]
  have bcore : Branch.core q = q := by simp only [Branch.core,Function.iterate_fixed bstep]
  have pcore : Pivot.core q = q := by simp only [Pivot.core,Function.iterate_fixed pstep]
  simp only [Branch.solve,bcore,Pivot.solve,pcore,cut,Option.none_or]

private theorem no_branch_demo : Branch.solve equalityDemo = none := by
  apply branch_no_of_fixed_unsat (no := equality_demo_unsat) <;> decide +kernel

theorem equality_demo_previous : Ports.solve equalityDemo = none := by
  have facts : (Ports.parts equalityDemo.1 equalityDemo.2).map (Ports.body equalityDemo.1) =
      [equalityDemo.1] := by decide +kernel
  have report : Ports.reports equalityDemo = [none] := by
    change (Ports.parts equalityDemo.1 equalityDemo.2).map
      ((fun f : Form => Branch.solve (f,equalityDemo.2)) ∘ Ports.body equalityDemo.1) = _
    rw [← List.map_map,facts]
    exact congrArg (fun v => [v]) no_branch_demo
  have allowed : Ports.groundCheck equalityDemo.1 equalityDemo.2 = true := by decide
  have clear : (equalityDemo.2.1 == equalityDemo.2.2) = false := by decide
  rw [Ports.solve,Ports.componentSolve,clear,allowed,report,no_branch_demo]
  rfl

private def layout (r : Region) : Ends × Form × Form :=
  (r.1,Ports.body equalityDemo.1 r.2,Ports.exterior equalityDemo.1 r.2)

private theorem roster :
    (((regions equalityDemo).filter (fun r => Ports.checkRegion equalityDemo r.1 r.2)).map layout).toFinset =
      {((2,5),equalityDemo.1,[]),((4,5),localEq,[(2,5,4)])} := by decide +kernel

private def demonstrationRegion : Region := ((4,5),Ports.discover equalityDemo.1 (4,5) 3)

private theorem demonstration_present : demonstrationRegion ∈ regions equalityDemo := by
  apply regions_exact.mpr
  exact ⟨by decide,(Ports.discover_valid (by decide)).1⟩

theorem equality_demo_first : select equalityDemo = some equalityAfter := by
  have known : proposal equalityDemo demonstrationRegion = some equalityAfter := by
    have input : Ports.body equalityDemo.1 demonstrationRegion.2 = localEq := by decide +kernel
    have safe : Ports.checkRegion equalityDemo demonstrationRegion.1 demonstrationRegion.2 = true := by decide +kernel
    have ready : summarized equalityDemo demonstrationRegion.1 demonstrationRegion.2 false = equalityAfter := by decide +kernel
    unfold proposal
    rw [input,safe]
    change (Branch.solve (localEq,4,5)).map (summarized equalityDemo
      demonstrationRegion.1 demonstrationRegion.2) = _
    rw [local_eq_negative,Option.map_some,ready]
  cases result : select equalityDemo with
  | none =>
    have absent := ((select_none equalityDemo).mp result).2 demonstrationRegion demonstration_present
    rw [known] at absent
    cases absent
  | some out =>
    rcases select_cases result with early | ⟨r,listed,step⟩
    · have clean : cleanStep equalityDemo = none := by decide
      rw [clean] at early
      cases early
    · obtain ⟨_,valid,answer,chosen,value⟩ := proposal_known step
      have listedLayout : layout r ∈ ({((2,5),equalityDemo.1,[]),((4,5),localEq,[(2,5,4)])} :
          Finset (Ends × Form × Form)) := by
        rw [← roster]
        exact List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_filter.mpr ⟨listed,valid⟩))
      simp only [Finset.mem_insert,Finset.mem_singleton,layout,Prod.mk.injEq] at listedLayout
      rcases listedLayout with ⟨ends,whole,_⟩ | ⟨ends,group,outside⟩
      · rw [ends,whole] at chosen
        change Branch.solve equalityDemo = some answer at chosen
        rw [no_branch_demo] at chosen
        cases chosen
      · rw [ends,group,local_eq_negative] at chosen
        have off := Option.some.inj chosen
        subst answer
        rw [value]
        unfold summarized
        change some (quotient (Ports.exterior equalityDemo.1 r.2,equalityDemo.2) r.1) = some equalityAfter
        rw [outside,ends]
        rfl

theorem equality_demo_second : select equalityAfter = some equalityEmpty := by decide +kernel

theorem equality_demo_core : core equalityDemo = equalityEmpty := by
  have one : step equalityDemo = equalityAfter := by simp [step,equality_demo_first]
  have two : step equalityAfter = equalityEmpty := by simp [step,equality_demo_second]
  have stop : step equalityEmpty = equalityEmpty := by decide +kernel
  change (step^[3]) equalityDemo = equalityEmpty
  rw [Function.iterate_succ_apply,one,Function.iterate_succ_apply,two,Function.iterate_fixed stop]

theorem equality_demo_rejected : solve equalityDemo = some false := by
  have no : Ports.solve equalityEmpty = some false := by decide +kernel
  simp [solve,equality_demo_core,no]

def orderDemo : Query := ([(3,4,5),(3,2,5),(5,2,3)],5,4)

private def smallRegion : Region := ((3,5),Ports.discover orderDemo.1 (3,5) 2)

private def largeRegion : Region := ((4,5),Ports.discover orderDemo.1 (4,5) 3)

private def afterSmall : Query := ([(3,4,3)],3,4)

def leftFixed : Query := ([],3,4)

def rightFixed : Query := ([],5,4)

private theorem order_demo_clean : cleanStep orderDemo = none := by decide +kernel

private theorem admissible_small : smallRegion ∈ regions orderDemo := by
  refine regions_exact.mpr ⟨by decide,?_⟩
  exact (Ports.discover_valid (f := orderDemo.1) (ports := (3,5)) (seed := 2) (by decide)).1

private theorem admissible_large : largeRegion ∈ regions orderDemo := by
  refine regions_exact.mpr ⟨by decide,?_⟩
  exact (Ports.discover_valid (f := orderDemo.1) (ports := (4,5)) (seed := 3) (by decide)).1

private theorem covered_branch {q : Query} {b : Bool}
    (cover : oneException (component (support q.1) q.2.1) = true)
    (spec : b = true ↔ Pinned q) : Branch.solve q = some b := by
  obtain ⟨v,result⟩ := decide_total (q := q) cover
  have same := Bool.eq_iff_iff.mpr ((decide_sound result).trans spec.symm)
  rw [same] at result
  exact Branch.solve_retains (Pivot.solve_retains result)

private theorem known_proposal {q : Query} {r : Region} {answer : Bool}
    (rows : (Ports.body q.1 r.2).isEmpty = false)
    (good : Ports.checkRegion q r.1 r.2 = true)
    (known : Branch.solve (Ports.body q.1 r.2,r.1) = some answer) :
    proposal q r = some (summarized q r.1 r.2 answer) := by
  simp only [proposal,rows,good,Bool.not_false,Bool.and_self,ite_true,known,Option.map_some]

private theorem small_order_result : Branch.solve ([(3,2,5),(5,2,3)],3,5) = some false := by
  apply covered_branch (by decide +kernel)
  constructor
  · intro impossible
    cases impossible
  · rintro ⟨b,model,lo,hi⟩
    have u : b 3 = b 2 ∨ b 3 = b 5 := model (3,2,5) (by decide)
    have v : b 5 = b 2 ∨ b 5 = b 3 := model (5,2,3) (by decide)
    have eq := u.elim (fun h => v.elim (fun g => h.trans g.symm) Eq.symm) id
    exact Bool.noConfusion (lo.symm.trans (eq.trans hi))

private theorem large_order_result : Branch.solve (orderDemo.1,4,5) = some true := by
  apply covered_branch (by decide +kernel)
  refine ⟨fun _ => ?_, fun _ => rfl⟩
  refine ⟨fun x => x == 4,?_,rfl,rfl⟩
  intro r listed
  simp only [orderDemo,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl | rfl
  · exact .inr rfl
  · exact .inl rfl
  · exact .inl rfl

set_option maxRecDepth 8192 in
theorem left_path : Relation.ReflTransGen Move orderDemo leftFixed := by
  have input : Ports.body orderDemo.1 smallRegion.2 = [(3,2,5),(5,2,3)] := by decide +kernel
  have known : Branch.solve (Ports.body orderDemo.1 smallRegion.2,smallRegion.1) = some false := by
    rw [input]
    exact small_order_result
  have phase := known_proposal (q := orderDemo) (r := smallRegion) (by decide +kernel) (by decide +kernel) known
  have output : summarized orderDemo smallRegion.1 smallRegion.2 false = afterSmall := by decide +kernel
  have one : Move orderDemo afterSmall := .region order_demo_clean admissible_small (output ▸ phase)
  have two : Move afterSmall leftFixed := .clean (by decide +kernel)
  exact (Relation.ReflTransGen.single one).tail two

set_option maxRecDepth 8192 in
theorem right_path : Relation.ReflTransGen Move orderDemo rightFixed := by
  have input : Ports.body orderDemo.1 largeRegion.2 = orderDemo.1 := by decide +kernel
  have known : Branch.solve (Ports.body orderDemo.1 largeRegion.2,largeRegion.1) = some true := by
    rw [input]
    exact large_order_result
  have phase := known_proposal (q := orderDemo) (r := largeRegion) (by decide +kernel) (by decide +kernel) known
  have output : summarized orderDemo largeRegion.1 largeRegion.2 true = rightFixed := by decide +kernel
  exact .single (.region order_demo_clean admissible_large (output ▸ phase))

theorem different_fixed_queries : Stable leftFixed ∧ Stable rightFixed ∧ leftFixed ≠ rightFixed := by
  exact ⟨(select_none _).mp (by decide +kernel),(select_none _).mp (by decide +kernel),by decide⟩

theorem both_orders_accept : Ports.solve leftFixed = some true ∧ Ports.solve rightFixed = some true := by
  decide +kernel

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports.Closure
