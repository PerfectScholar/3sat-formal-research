import ResidualPhaseSubclauseNative
import ResidualPhaseBinarySubstitution

namespace CanonicalResidual.ProjectionWidth.ClauseCollapse

open Cslib.Logic.PL Turing.MultiTapeTM
open BoundedPivot (Input phase outsideRows)
open ContextualBinaryPivot (frame withFrame)

abbrev Plan := Bool × Clause Nat

def alphabet (p : Input) : Clause Nat :=
  ConsequenceClosure.signedNames (p.1.distinctVars.filter (· != p.2))

def plans (p : Input) : List Plan :=
  (ConsequenceClosure.shortWords (alphabet p) 2).flatMap fun r => [(false,r),(true,r)]

def collapse (p : Input) (s : Plan) : Bool :=
  JointPivot.implies (withFrame p s.1,[s.2]) && JointPivot.implies (frame p ++ [s.2],phase p s.1)

def Collapses (p : Input) (b : Bool) (r : Clause Nat) : Prop :=
  ∀ a : Nat → Bool, (frame p).eval a = true → ((phase p b).eval a = true ↔ r.eval a = true)

def generated (p : Input) (s : Plan) : CNF Nat :=
  WidthThreeProjection.clean ((phase p (!s.1)).map (s.2 ++ ·))

def output (p : Input) (s : Plan) : CNF Nat := outsideRows p ++ generated p s

def admissible (p : Input) (s : Plan) : Bool :=
  collapse p s && (output p s).all WidthThreeProjection.short &&
    decide ((output p s).length < p.1.length) &&
    decide ((BinarySubstitution.encCNF (output p s)).length ≤ (BinarySubstitution.encCNF p.1).length)

def pickPlan (p : Input) : Option Plan := (plans p).find? (admissible p)

def pick (f : CNF Nat) : Option Nat :=
  if f.all WidthThreeProjection.short then f.distinctVars.find? (fun v => (pickPlan (f,v)).isSome) else none

def applyPivot (p : Input) : CNF Nat := (pickPlan p).elim p.1 (output p)
def advance (f : CNF Nat) : CNF Nat := (pick f).elim f (fun v => applyPivot (f,v))
def sweep (f : CNF Nat) : CNF Nat := advance^[f.length] f

def refute (f : CNF Nat) : Option Bool :=
  match BinarySubstitution.refute f with
  | some b => some b
  | none => BinarySubstitution.refute (sweep f)

theorem alphabet_spec {p : Input} {l : Literal Nat} : l ∈ alphabet p ↔ l.1 ∈ p.1.vars ∧ l.1 ≠ p.2 := by
  obtain ⟨n,b⟩ := l
  simp [alphabet,ConsequenceClosure.signedNames_mem,CNF.mem_distinctVars,List.mem_filter,bne_iff_ne]

theorem plan_spec {p : Input} {s : Plan} : s ∈ plans p ↔ s.2.length ≤ 2 ∧ s.2 ⊆ alphabet p := by
  obtain ⟨b,r⟩ := s
  cases b <;> simp [plans,List.mem_flatMap,ConsequenceClosure.mem_shortWords]

theorem plans_count (p : Input) : (plans p).length = 2 * (1 + (alphabet p).length + (alphabet p).length^2) := by
  rw [plans,List.length_flatMap]
  change (((ConsequenceClosure.shortWords (alphabet p) 2).map fun _ => 2).sum) = _
  rw [List.map_const',List.sum_replicate,PhaseSubclause.table_tests,Nat.nsmul_eq_mul,Nat.mul_comm]

private theorem withFrame_binary {p : Input} (wide : ∀ r ∈ p.1, r.length ≤ 3) (b : Bool) :
    ∀ r ∈ withFrame p b, r.length ≤ 2 :=
  ContextualBinaryPivot.phases_binary wide _ (by cases b <;> simp [ContextualBinaryPivot.phases])

theorem collapse_iff {p : Input} (wide : ∀ r ∈ p.1, r.length ≤ 3) {s : Plan} (short : s.2.length ≤ 2) :
    collapse p s = true ↔ Collapses p s.1 s.2 := by
  have framed : ∀ r ∈ frame p ++ [s.2], r.length ≤ 2 := by
    intro r hr
    rcases List.mem_append.mp hr with old | single
    · exact of_decide_eq_true (List.mem_filter.mp old).2
    · simpa [List.mem_singleton.mp single] using short
  rw [collapse,Bool.and_eq_true,JointPivot.implies_spec _ _ (withFrame_binary wide s.1),
    JointPivot.implies_spec _ _ framed]
  simp only [withFrame,CNF.eval_append,CNF.eval_cons,CNF.eval_nil,Bool.and_true,Bool.and_eq_true]
  exact ⟨fun ⟨forward,backward⟩ a base =>
    ⟨fun inside => forward a ⟨base,inside⟩,fun row => backward a ⟨base,row⟩⟩,
    fun h => ⟨fun a ⟨base,inside⟩ => (h a base).mp inside,fun a ⟨base,row⟩ => (h a base).mpr row⟩⟩

theorem one_clause_witness {p : Input} (wide : ∀ r ∈ p.1, r.length ≤ 3) {b : Bool}
    {r : Clause Nat} (scope : r ⊆ alphabet p) (equiv : Collapses p b r) :
    ∃ q, (b,q) ∈ plans p ∧ q ⊆ r ∧ collapse p (b,q) = true := by
  have entails : BinarySubclause.Entails (withFrame p b) r := by
    intro a model
    rw [withFrame,CNF.eval_append,Bool.and_eq_true] at model
    exact (equiv a model.1).mp model.2
  obtain ⟨q,small,sub,forward⟩ :=
    (BinarySubclause.entailment_has_binary_subclause (withFrame_binary wide b) r).mp entails
  refine ⟨q,plan_spec.mpr ⟨small,fun _ h => scope (sub h)⟩,sub,(collapse_iff wide small).mpr ?_⟩
  intro a base
  constructor
  · intro model
    exact forward a (by simp [withFrame,CNF.eval_append,base,model])
  · intro model
    obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp model
    exact (equiv a base).mpr ((Clause.eval_eq_true_iff ..).mpr ⟨l,sub hl,yes⟩)

theorem plans_logically_complete {p : Input} (wide : ∀ r ∈ p.1, r.length ≤ 3) (b : Bool) :
    (∃ q, (b,q) ∈ plans p ∧ collapse p (b,q) = true) ↔
    ∃ r : Clause Nat, r ⊆ alphabet p ∧ Collapses p b r := by
  constructor
  · rintro ⟨q,listed,check⟩
    obtain ⟨small,scope⟩ := plan_spec.mp listed
    exact ⟨q,scope,(collapse_iff wide small).mp check⟩
  · rintro ⟨r,scope,works⟩
    obtain ⟨q,listed,_,check⟩ := one_clause_witness wide scope works
    exact ⟨q,listed,check⟩

private theorem generated_eval (p : Input) (s : Plan) (a : Nat → Bool) :
    (generated p s).eval a = true ↔ s.2.eval a = true ∨ (phase p (!s.1)).eval a = true := by
  have rowEval (r : Clause Nat) : (s.2 ++ r).eval a = (s.2.eval a || r.eval a) := by
    simp [Clause.eval,List.any_append]
  rw [generated,WidthThreeProjection.clean_eval,CNF.eval_map_eq_true_iff]
  by_cases holds : s.2.eval a = true
  · simp [rowEval,holds]
  · have no := Bool.eq_false_iff.mpr holds
    simp only [rowEval,no,Bool.false_or,Bool.false_eq_true,false_or,CNF.eval_eq_true_iff]

theorem generated_count (p : Input) (s : Plan) : (generated p s).length ≤ (phase p (!s.1)).length := by
  unfold generated WidthThreeProjection.clean GuardSupport.SourceProjection.tidy HornPair.clean
  exact (List.dedup_sublist _).length_le.trans (by
    exact List.length_map _ |>.le.trans (List.filter_sublist.length_le.trans (List.length_map _).le))

theorem output_exact {p : Input} {s : Plan} (equiv : Collapses p s.1 s.2) (a : Nat → Bool) :
    (output p s).eval a = true ↔ ∃ bit : Bool, p.1.eval (Function.update a p.2 bit) = true := by
  rw [← BoundedPivot.output_exact p a]
  simp only [output,BoundedPivot.output,CNF.eval_append,Bool.and_eq_true,generated_eval,BoundedPivot.summary_eval]
  apply and_congr_right
  intro exterior
  have base : (frame p).eval a = true := (CNF.eval_eq_true_iff ..).mpr fun r hr =>
    (CNF.eval_eq_true_iff ..).mp exterior r (List.mem_filter.mp hr).1
  rw [← equiv a base,Bool.exists_bool]
  obtain ⟨b,r⟩ := s
  cases b <;> simp [phase,CNF.eval_restrict,or_comm]

theorem output_sat {p : Input} {s : Plan} (equiv : Collapses p s.1 s.2) :
    (output p s).Satisfiable ↔ p.1.Satisfiable := by
  constructor
  · rintro ⟨a,good⟩
    obtain ⟨b,holds⟩ := (output_exact equiv a).mp good
    exact ⟨_,holds⟩
  · rintro ⟨a,good⟩
    exact ⟨a,(output_exact equiv a).mpr ⟨a p.2,by rwa [Function.update_eq_self]⟩⟩

theorem output_eliminates {p : Input} {s : Plan} (scope : s.2 ⊆ alphabet p) : p.2 ∉ (output p s).vars := by
  intro hit
  obtain ⟨r,hr,b,inside⟩ := CNF.mem_vars.mp hit
  rcases List.mem_append.mp hr with outside | gen
  · exact BoundedPivot.outside_notMem p (CNF.mem_vars.mpr ⟨r,outside,b,inside⟩)
  · have seen := WidthThreeProjection.clean_literals _ (List.mem_flatten.mpr ⟨r,gen,inside⟩)
    obtain ⟨row,hrow,lit⟩ := List.mem_flatten.mp seen
    obtain ⟨old,hold,rfl⟩ := List.mem_map.mp hrow
    rcases List.mem_append.mp lit with inClause | inPhase
    · exact (alphabet_spec.mp (scope inClause)).2 rfl
    · exact CNF.notMem_vars_restrict (BoundedPivot.localRows p) p.2 (!s.1)
        (CNF.mem_vars.mpr ⟨old,hold,b,inPhase⟩)

theorem admissible_spec {p : Input} {s : Plan} : admissible p s = true ↔
    ((collapse p s = true ∧ (∀ r ∈ output p s, r.length ≤ 3)) ∧ (output p s).length < p.1.length) ∧
      (BinarySubstitution.encCNF (output p s)).length ≤ (BinarySubstitution.encCNF p.1).length := by
  simp only [admissible,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,WidthThreeProjection.short]

theorem pickPlan_spec {p : Input} {s : Plan} (hit : pickPlan p = some s) :
    s ∈ plans p ∧ admissible p s = true :=
  ⟨List.mem_of_find?_eq_some hit,List.find?_some (p := admissible p) hit⟩

theorem pickPlan_none (p : Input) : pickPlan p = none ↔ ∀ s ∈ plans p, admissible p s = false := by
  rw [pickPlan,List.find?_eq_none]
  exact ⟨fun h s hs => Bool.eq_false_iff.mpr (h s hs),fun h s hs => Bool.eq_false_iff.mp (h s hs)⟩

private theorem pick_hit {f : CNF Nat} {v : Nat} (hit : pick f = some v) :
    (∀ r ∈ f, r.length ≤ 3) ∧ v ∈ f.distinctVars ∧ ∃ s, pickPlan (f,v) = some s := by
  unfold pick at hit
  split at hit
  · rename_i checked
    exact ⟨fun r hr => of_decide_eq_true (List.all_eq_true.mp checked r hr),List.mem_of_find?_eq_some hit,
      Option.isSome_iff_exists.mp (List.find?_some (p := fun v => (pickPlan (f,v)).isSome) hit)⟩
  · contradiction

theorem pick_none {f : CNF Nat} (wide : ∀ r ∈ f, r.length ≤ 3) : pick f = none ↔
    ∀ v ∈ f.distinctVars, ∀ s ∈ plans (f,v), admissible (f,v) s = false := by
  have check : f.all WidthThreeProjection.short = true := List.all_eq_true.mpr fun r hr => decide_eq_true (wide r hr)
  simp only [pick,check,ite_true,List.find?_eq_none,Option.isSome_iff_exists,not_exists]
  constructor
  · intro stop v hv
    exact (pickPlan_none _).mp (by cases h : pickPlan (f,v) with
      | none => rfl
      | some s => exact (stop v hv s h).elim)
  · intro stop v hv s hit
    obtain ⟨listed,yes⟩ := pickPlan_spec hit
    rw [stop v hv s listed] at yes
    contradiction

private theorem advance_cases (f : CNF Nat) : (pick f = none ∧ advance f = f) ∨
    ∃ v s, (∀ r ∈ f, r.length ≤ 3) ∧ s ∈ plans (f,v) ∧ admissible (f,v) s = true ∧ advance f = output (f,v) s := by
  cases h : pick f with
  | none => exact Or.inl ⟨rfl,by simp [advance,h]⟩
  | some v =>
    obtain ⟨wide,_,s,chosen⟩ := pick_hit h
    obtain ⟨listed,good⟩ := pickPlan_spec chosen
    exact Or.inr ⟨v,s,wide,listed,good,by simp [advance,h,applyPivot,chosen]⟩

theorem advance_sat (f : CNF Nat) : (advance f).Satisfiable ↔ f.Satisfiable := by
  rcases advance_cases f with ⟨_,rflEq⟩ | ⟨v,s,wide,listed,good,rflEq⟩
  · rw [rflEq]
  · rw [rflEq]
    exact output_sat ((collapse_iff wide (plan_spec.mp listed).1).mp (admissible_spec.mp good).1.1.1)

theorem advance_bits (f : CNF Nat) :
    (BinarySubstitution.encCNF (advance f)).length ≤ (BinarySubstitution.encCNF f).length := by
  rcases advance_cases f with ⟨_,same⟩ | ⟨v,s,_,_,good,same⟩
  · rw [same]
  · rw [same]
    exact (admissible_spec.mp good).2

theorem advance_decreases {f : CNF Nat} (working : pick f ≠ none) : (advance f).length < f.length := by
  rcases advance_cases f with ⟨none,_⟩ | ⟨v,s,_,_,good,same⟩
  · exact (working none).elim
  · rw [same]
    exact (admissible_spec.mp good).1.2

theorem sweep_sat (f : CNF Nat) : (sweep f).Satisfiable ↔ f.Satisfiable := by
  have loop (n : Nat) : (advance^[n] f).Satisfiable ↔ f.Satisfiable := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',advance_sat,ih]
  exact loop _

theorem sweep_terminal (f : CNF Nat) : pick (sweep f) = none := by
  have loop (n : Nat) (g : CNF Nat) (enough : g.length ≤ n) : pick (advance^[n] g) = none := by
    induction n generalizing g with
    | zero =>
      have empty : g = [] := List.length_eq_zero_iff.mp (by omega)
      subst g
      rfl
    | succ n ih =>
      cases h : pick g with
      | none =>
        have steady : advance g = g := by simp [advance,h]
        rwa [Function.iterate_fixed steady]
      | some v =>
        have less : (advance g).length < g.length := advance_decreases (by simp [h])
        rw [Function.iterate_succ_apply]
        exact ih (advance g) (by omega)
  exact loop _ _ le_rfl

theorem refute_includes {f : CNF Nat} {b : Bool} (yes : BinarySubstitution.refute f = some b) : refute f = some b := by
  simp [refute,yes]

theorem refute_exact {f : CNF Nat} {b : Bool} (yes : refute f = some b) : b = true ↔ ¬ f.Satisfiable := by
  cases h : BinarySubstitution.refute f with
  | none =>
    have next : BinarySubstitution.refute (sweep f) = some b := by simpa [refute,h] using yes
    exact (BinarySubstitution.refute_exact next).trans (not_congr (sweep_sat f))
  | some a =>
    have same : a = b := Option.some.inj (by simpa only [refute,h] using yes)
    subst a
    exact BinarySubstitution.refute_exact h

end CanonicalResidual.ProjectionWidth.ClauseCollapse

#print axioms CanonicalResidual.ProjectionWidth.ClauseCollapse.plans_logically_complete
#print axioms CanonicalResidual.ProjectionWidth.ClauseCollapse.output_exact
#print axioms CanonicalResidual.ProjectionWidth.ClauseCollapse.refute_exact
