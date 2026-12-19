import ResidualFanoOverlapPhaseCofactorSaturationNative

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Phase.Feedback.Cofactor.Saturation.Controls

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope
open Projection (packet)

set_option maxHeartbeats 1900000
set_option maxRecDepth 8000

def sites : List Site :=
  [((2,3,4),5,0,10,11),((0,3,6),7,1,12,13),((0,1,4),6,2,14,15)]

def outside : CNF Nat :=
  [[(3,false),(7,true)],[(5,true),(6,true)],[(4,false),(5,false)],
    [(1,false),(3,false)],[(5,true),(7,true)]]

private def input : Base := (outside,locate sites)
private def p : Plan := plan (frame input,input.2)
private def work := setup p
private def roundOne : State := tick work []
private def roundTwo : State := tick work roundOne
private def nextPlan : Plan := extend (p,roundOne)
private def worlds (ones : List Nat) (v : Nat) : Bool := ones.contains v

private theorem eval_row {f : CNF Nat} {r : Clause Nat} {a : Nat → Bool}
    (row : r ∈ f) (model : f.eval a = true) : r.eval a = true :=
  (CNF.eval_eq_true_iff ..).mp model r row

private theorem eval_unit {f : CNF Nat} {l : Literal Nat} {a : Nat → Bool}
    (row : [l] ∈ f) (model : f.eval a = true) : a l.1 = l.2 := by
  have h := eval_row row model
  simp only [Clause.eval_cons,Clause.eval_nil,Bool.or_false] at h
  exact (Literal.eval_eq_true_iff ..).mp h

private theorem eval_pair {f : CNF Nat} {l m : Literal Nat} {a : Nat → Bool}
    (row : [l,m] ∈ f) (model : f.eval a = true) : a l.1 = l.2 ∨ a m.1 = m.2 := by
  simpa [Clause.eval_cons,Clause.eval_nil] using eval_row row model

private theorem test_core {plan : Plan} {l : Literal Nat} {r : Clause Nat} (known : r ∈ plan.1.1) :
    r ∈ tested (plan,l) :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ known))

private theorem test_seed (plan : Plan) (l : Literal Nat) : [l] ∈ tested (plan,l) :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))

private theorem test_gate {plan : Plan} {l m : Literal Nat} {r : Clause Nat}
    (active : m ∈ close (plant (plan,l))) (gate : (m,r) ∈ plan.2) : r ∈ tested (plan,l) :=
  List.mem_append_right _ (active_mem.mpr ⟨m,active,gate⟩)

private theorem seeded_mark {plan : Plan} (binary : Binary plan) {l : Literal Nat} (key : l ∈ plan.1.2) :
    l ∈ close (plant (plan,l)) :=
  (explored_forced (l := l) binary key).mpr (fun _ model => eval_unit (test_seed plan l) model)

private theorem extend_empty (plan : Plan) : extend (plan,[]) = plan := by
  simp [extend]

attribute [local irreducible] close TwoSAT.solve discover tick saturate

private theorem closure_of_postfixed {plan : Plan} (binary : Binary plan)
    {s : Clause Nat} (post : step plan s ⊆ s) : close plan ⊆ s := by
  have sub (n : Nat) : (step plan)^[n] [] ⊆ s := by
    induction n with
    | zero => exact List.nil_subset _
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact fun _ found => post (step_mono binary ih found)
  unfold close
  exact sub _

private theorem tested_model {plan : Plan} {l : Literal Nat} {s : Clause Nat} {a : Nat → Bool}
    (known : close (plant (plan,l)) ⊆ s) (model : (basis (plant (plan,l)) s).eval a = true) :
    (tested (plan,l)).eval a = true :=
  model_of_subset (basis_cross (p := plant (plan,l)) (q := plant (plan,l)) (fun _ h => h) rfl known) model

private def low := worlds [1,5,12,13]
private def high := worlds [0,1,2,5,10,11,12,13,14,15]

theorem first_trial_feasible : (explore (p,(1,true))).2 = true := by
  let seed : Literal Nat := (1,true)
  let trialPlan := plant (p,seed)
  let marks : Clause Nat := [seed]
  have binary : Binary p := plan_binary _
  have seeded : Binary trialPlan := plant_binary binary seed
  have aLo : (basis trialPlan marks).eval low = true := by decide +kernel
  have aHi : (basis trialPlan marks).eval high = true := by decide +kernel
  have cover : ∀ l ∈ trialPlan.1.2,l ∈ marks ∨ low l.1 ≠ l.2 ∨ high l.1 ≠ l.2 := by decide +kernel
  have post : step trialPlan marks ⊆ marks := by
    intro l found
    have onDeck : l ∈ trialPlan.1.2 := (step_bounded trialPlan marks).subset found
    rcases cover l onDeck with kept | lowFails | highFails
    · exact kept
    · have flag := (List.mem_filter.mp found).2
      change (marks.contains l || unitForced (GuardImplicationTable.build (basis trialPlan marks),l)) = true at flag
      have no : l ∉ marks := by intro same; obtain rfl := List.mem_singleton.mp same; exact lowFails rfl
      have yes : unitForced (GuardImplicationTable.build (basis trialPlan marks),l) = true := by
        simpa [no] using flag
      exact False.elim (lowFails ((unitForced_exact (basis_binary seeded marks) l).mp yes low aLo))
    · have flag := (List.mem_filter.mp found).2
      change (marks.contains l || unitForced (GuardImplicationTable.build (basis trialPlan marks),l)) = true at flag
      have no : l ∉ marks := by intro same; obtain rfl := List.mem_singleton.mp same; exact highFails rfl
      have yes : unitForced (GuardImplicationTable.build (basis trialPlan marks),l) = true := by
        simpa [no] using flag
      exact False.elim (highFails ((unitForced_exact (basis_binary seeded marks) l).mp yes high aHi))
  exact (explore_feasible binary seed).mpr ⟨low,tested_model (closure_of_postfixed seeded post) aLo⟩

private theorem discover_link {plan : Plan} {l m : Literal Nat}
    (key : l ∈ plan.1.2) (seen : m ∈ close (plant (plan,l))) :
    [l.negate,m] ∈ discover plan := by
  unfold discover
  exact List.mem_flatMap.mpr ⟨l,key,emission_mem.mpr (Or.inr ⟨m,seen,rfl⟩)⟩

private theorem discover_unit {plan : Plan} {l : Literal Nat}
    (key : l ∈ plan.1.2) (rejects : (explore (plan,l)).2 = false) :
    [l.negate] ∈ discover plan := by
  unfold discover
  exact List.mem_flatMap.mpr ⟨l,key,emission_mem.mpr (Or.inl ⟨rejects,rfl⟩)⟩

private theorem publish {s : State} {r : Clause Nat} (row : r ∈ discover (extend (p,s))) :
    r ∈ tick work s :=
  (tick_mem (w := work) (s := s)).mpr
    ⟨emitted_in_inventory (p := extend (p,s)) row,Or.inr row⟩

theorem first_link : [(0,true),(1,false)] ∈ roundOne := by
  let l : Literal Nat := (0,false)
  let f := tested (p,l)
  have binary : Binary p := plan_binary _
  have key : l ∈ p.1.2 := by decide +kernel
  have active := seeded_mark binary key
  have left : [(3,true),(4,true)] ∈ f := test_gate (plan := p) (l := l) active (by decide +kernel)
  have right : [(3,true),(5,true)] ∈ f := test_gate (plan := p) (l := l) active (by decide +kernel)
  have conflict : [(4,false),(5,false)] ∈ f := test_core (plan := p) (l := l) (by decide +kernel)
  have external : [(1,false),(3,false)] ∈ f := test_core (plan := p) (l := l) (by decide +kernel)
  have implied (a : Nat → Bool) (model : f.eval a = true) : a 1 = false := by
    have z := eval_pair external model
    rcases z with yes | threeFalse
    · exact yes
    have fourTrue : a 4 = true := (eval_pair left model).resolve_left (by simp [threeFalse])
    have fiveTrue : a 5 = true := (eval_pair right model).resolve_left (by simp [threeFalse])
    have impossible := eval_pair conflict model
    simp [fourTrue,fiveTrue] at impossible
  have inferred : (1,false) ∈ close (plant (p,l)) :=
    (explored_forced (l := l) (m := (1,false)) binary (by decide +kernel)).mpr implied
  have row : [(0,true),(1,false)] ∈ discover p := discover_link (plan := p) key inferred
  exact publish (s := []) (by rwa [extend_empty])

theorem first_has_no_unit : [(1,false)] ∉ roundOne := by
  intro hit
  have found := ((tick_mem (w := work) (s := [])).mp hit).2.resolve_left List.not_mem_nil
  rw [extend_empty] at found
  unfold discover at found
  obtain ⟨l,_,evidence⟩ := List.mem_flatMap.mp found
  rcases emission_mem.mp evidence with ⟨reject,shape⟩ | ⟨_,_,bad⟩
  · have same : l = (1,true) := by
      obtain ⟨v,b⟩ := l
      cases b <;> simp_all [Std.Sat.Literal.negate]
    rw [same] at reject
    change (explore (p,(1,true))).2 = false at reject
    rw [first_trial_feasible] at reject
    contradiction
  · simp at bad

private theorem next_core {r : Clause Nat} (row : r ∈ p.1.1) : r ∈ nextPlan.1.1 :=
  List.mem_append_left _ row

theorem second_trial_refuted : (explore (nextPlan,(1,true))).2 = false := by
  let l : Literal Nat := (1,true)
  let f := tested (nextPlan,l)
  have binary : Binary nextPlan := extend_binary (plan_binary (frame input,input.2))
    (fun _ hr => candidate_width ((tick_bounded work []).subset hr))
  have pin : [(1,true)] ∈ f := test_seed nextPlan l
  have link : [(0,true),(1,false)] ∈ f :=
    test_core (plan := nextPlan) (l := l) (List.mem_append_right _ first_link)
  have bit1 (a : Nat → Bool) (model : f.eval a = true) : a 1 = true := eval_unit pin model
  have bit0 (a : Nat → Bool) (model : f.eval a = true) : a 0 = true :=
    (eval_pair link model).resolve_right (by simp [bit1 a model])
  have m1 : (1,true) ∈ close (plant (nextPlan,l)) :=
    (explored_forced (l := l) (m := (1,true)) binary (by decide +kernel)).mpr bit1
  have m0 : (0,true) ∈ close (plant (nextPlan,l)) :=
    (explored_forced (l := l) (m := (0,true)) binary (by decide +kernel)).mpr bit0
  have r06 : [(0,false),(6,false)] ∈ f := test_gate (plan := nextPlan) (l := l) m1 (by decide +kernel)
  have r56 : [(5,true),(6,true)] ∈ f :=
    test_core (plan := nextPlan) (l := l) (next_core (by decide +kernel))
  have r25 : [(2,false),(5,false)] ∈ f := test_gate (plan := nextPlan) (l := l) m0 (by decide +kernel)
  have r45 : [(4,false),(5,false)] ∈ f := test_gate (plan := nextPlan) (l := l) m0 (by decide +kernel)
  have bit6 (a : Nat → Bool) (model : f.eval a = true) : a 6 = false :=
    (eval_pair r06 model).resolve_left (by simp [bit0 a model])
  have bit5 (a : Nat → Bool) (model : f.eval a = true) : a 5 = true :=
    (eval_pair r56 model).resolve_right (by simp [bit6 a model])
  have bit2 (a : Nat → Bool) (model : f.eval a = true) : a 2 = false :=
    (eval_pair r25 model).resolve_right (by simp [bit5 a model])
  have m2 : (2,false) ∈ close (plant (nextPlan,l)) :=
    (explored_forced (l := l) (m := (2,false)) binary (by decide +kernel)).mpr bit2
  have r46 : [(4,true),(6,true)] ∈ f := test_gate (plan := nextPlan) (l := l) m2 (by decide +kernel)
  apply Bool.eq_false_iff.mpr
  intro feasible
  obtain ⟨a,model⟩ := (explore_feasible binary l).mp feasible
  have bit4 : a 4 = false := (eval_pair r45 model).resolve_right (by simp [bit5 a model])
  have dead := eval_pair r46 model
  simp [bit4,bit6 a model] at dead

theorem second_has_unit : [(1,false)] ∈ roundTwo :=
  publish (s := roundOne) (discover_unit (plan := nextPlan) (l := (1,true))
    (by decide +kernel) second_trial_refuted)

theorem strict_second_round : roundOne ≠ roundTwo :=
  fun same => first_has_no_unit (same.symm ▸ second_has_unit)

theorem saturated_has_unit : [(1,false)] ∈ saturate p := by
  unfold saturate
  have binary : Binary p := plan_binary _
  let final := run (setup p)
  have fixed : tick (setup p) final = final := run_fixed (setup p)
  have inside : final ⊆ inventory p.1.2 :=
    (iterate_bounded (setup p) (inventory p.1.2).length).subset
  have first : roundOne ⊆ final := by
    have sub := tick_mono binary inside (List.nil_subset final)
    rwa [fixed] at sub
  have second := tick_mono binary inside first
  rw [fixed] at second
  exact second second_has_unit

theorem fixture_satisfiable : (outside ++ Overlap.packetBank sites).Satisfiable :=
  ⟨worlds [0,4,6,7,10,11],by decide +kernel⟩

theorem fixture_opposite_models :
    ∃ a b : Nat → Bool,(outside ++ Overlap.packetBank sites).eval a = true ∧
      (outside ++ Overlap.packetBank sites).eval b = true ∧
      a 0 = true ∧ b 0 = false ∧ a 2 = false ∧ b 2 = true :=
  ⟨worlds [0,4,6,7,10,11],worlds [2,3,5,6,7,14,15],by decide +kernel⟩

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Phase.Feedback.Cofactor.Saturation.Controls
