import ResidualScopeGuardImplicationTable
import ResidualScopeGuardWitnessChains
import ResidualPairProjection

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Obligations

open Cslib.Logic.PL
open GuardImplicationTable (Rows Path vertices graph collect path path_exact)
open CanonicalResidual.PairProjection (disjoin disjoin_eval disjoin_length)

set_option maxHeartbeats 1200000

abbrev Input := CNF Nat × List Nat
abbrev Context := (List Nat × Rows) × Clause Nat

def frame (f : CNF Nat) : CNF Nat := f.filter fun r => decide (r.length ≤ 2)

def exterior (p : Input) : Clause Nat := (vertices p.1).filter fun l => !p.2.contains l.1

def context (p : Input) : Context := ((p.2,collect (graph (frame p.1))),exterior p)

def reach (c : Context) (v : Nat) (l : Literal Nat) : Bool := path c.1.2 (v,true) l

def blocked (c : Context) (v : Nat) : Bool := reach c v (v,false)

def exits (c : Context) (v : Nat) : Clause Nat := c.2.filter (reach c v)

def backward (c : Context) (l : Literal Nat) : Bool := c.1.1.contains l.1 && !l.2

def candidate (c : Context) (v : Nat) (l : Literal Nat) : Bool := !backward c l && reach c v l

def covered (c : Context) (r : Clause Nat) : Bool := r.any fun l =>
  backward c l && (blocked c l.1 || r.any (candidate c l.1))

def keep (c : Context) (r : Clause Nat) : Bool := !r.any (backward c)

def check (c : Context) (r : Clause Nat) : Bool := keep c r || covered c r

def ready (p : Input) : Bool := p.1.all (check (context p))

def value (c : Context) (a : Nat → Bool) (v : Nat) : Bool :=
  !blocked c v && (exits c v).all (Literal.eval a)

def lift (p : Input) (a : Nat → Bool) (v : Nat) : Bool :=
  if p.2.contains v then value (context p) a v else a v

def menu (c : Context) (l : Literal Nat) : CNF Nat :=
  if c.1.1.contains l.1 then
    if blocked c l.1 then [[]] else (exits c l.1).map (fun u => [u])
  else [[l]]

def expand (c : Context) (r : Clause Nat) : CNF Nat :=
  if r.length == 0 then [[]] else
    let one := menu c (r.getD 0 (0,false))
    if r.length == 1 then one else
      let two := menu c (r.getD 1 (0,false))
      if r.length == 2 then disjoin one two else
        disjoin one (disjoin two (menu c (r.getD 2 (0,false))))

def emit (q : Context × CNF Nat) : CNF Nat := (q.2.filter (keep q.1)).flatMap (expand q.1)

def widthOK (f : CNF Nat) : Bool := f.all fun r => decide (r.length ≤ 3)

def finish (q : Context × CNF Nat) : Option (CNF Nat) :=
  if widthOK q.2 && q.2.all (check q.1) then some (emit q) else none

def project (p : Input) : Option (CNF Nat) := finish (context p,p.1)

theorem reachable_iff (p : Input) (v : Nat) (l : Literal Nat) :
    reach (context p) v l = true ↔ Path (frame p.1) (v,true) l := path_exact _ _ _

theorem exterior_iff (p : Input) (l : Literal Nat) :
    l ∈ exterior p ↔ l.1 ∈ p.1.vars ∧ l.1 ∉ p.2 := by
  simp [exterior,GuardImplicationTable.vertices_mem]

theorem exits_iff (p : Input) (v : Nat) (l : Literal Nat) : l ∈ exits (context p) v ↔
    l.1 ∈ p.1.vars ∧ l.1 ∉ p.2 ∧ Path (frame p.1) (v,true) l := by
  rw [exits,List.mem_filter,show (context p).2 = exterior p from rfl,exterior_iff,reachable_iff]
  exact and_assoc

private theorem backward_iff (p : Input) (l : Literal Nat) : backward (context p) l = true ↔
    l.1 ∈ p.2 ∧ l.2 = false := by simp [backward,context,Bool.and_eq_true]

private theorem keep_iff {p : Input} {r : Clause Nat} : keep (context p) r = true ↔
    ∀ l ∈ r, l.1 ∈ p.2 → l.2 = true := by
  constructor
  · intro h l hl inside
    cases b : l.2
    · have yes := List.any_eq_true.mpr ⟨l,hl,(backward_iff p l).mpr ⟨inside,b⟩⟩
      simp [keep,yes] at h
    · rfl
  · intro h
    have hAny : r.any (backward (context p)) = false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      obtain ⟨l,hl,choice⟩ := List.any_eq_true.mp yes
      obtain ⟨inside,sign⟩ := (backward_iff p l).mp choice
      simp [h l hl inside] at sign
    simp [keep,hAny]

theorem lift_outside {p : Input} {v : Nat} (a : Nat → Bool) (off : v ∉ p.2) : lift p a v = a v := by
  simp [lift,off]

private theorem lift_true_iff {p : Input} {v : Nat} (a : Nat → Bool) (hv : v ∈ p.2) :
    lift p a v = true ↔ ¬ Path (frame p.1) (v,true) (v,false) ∧
      ∀ l ∈ exits (context p) v, l.eval a = true := by
  rw [lift,ite_eq_left (List.contains_iff_mem.mpr hv),value,Bool.and_eq_true,List.all_eq_true]
  suffices (!blocked (context p) v) = true ↔ ¬ Path (frame p.1) (v,true) (v,false) by rw [this]
  change (!reach (context p) v (v,false)) = true ↔ _
  rw [← reachable_iff p v (v,false)]
  cases reach (context p) v (v,false) <;> decide

private theorem frame_model {f : CNF Nat} {a : Nat → Bool} (h : f.eval a = true) : (frame f).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  exact (CNF.eval_eq_true_iff ..).mp h _ (List.mem_filter.mp hr).1

private theorem raises {p : Input} {a b : Nat → Bool}
    (agree : ∀ v, v ∉ p.2 → b v = a v) (model : p.1.eval b = true) {v : Nat}
    (hv : v ∈ p.2) (yes : b v = true) : lift p a v = true := by
  apply (lift_true_iff a hv).mpr
  have follows (l : Literal Nat) (route : Path (frame p.1) (v,true) l) : b l.1 = l.2 :=
    CNF.eval_of_reach (frame_model model) route yes
  refine ⟨fun fail => Bool.false_ne_true ((follows (v,false) fail).symm.trans yes),?_⟩
  intro l hl
  obtain ⟨_,outside,route⟩ := (exits_iff p v l).mp hl
  exact (Literal.eval_eq_true_iff ..).mpr ((agree l.1 outside).symm.trans (follows l route))

private theorem transfer {p : Input} {v : Nat} {l : Literal Nat} {a : Nat → Bool}
    (hv : v ∈ p.2) (trueAt : lift p a v = true) (live : l.1 ∈ p.1.vars)
    (usable : backward (context p) l = false) (route : Path (frame p.1) (v,true) l) :
    l.eval (lift p a) = true := by
  obtain ⟨possible,accepts⟩ := (lift_true_iff a hv).mp trueAt
  by_cases inside : l.1 ∈ p.2
  · have positive : l.2 = true := by
      cases bit : l.2
      · rw [(backward_iff p l).mpr ⟨inside,bit⟩] at usable
        contradiction
      · rfl
    obtain ⟨u,b⟩ := l
    change b = true at positive
    subst b
    apply (Literal.eval_eq_true_iff ..).mpr
    apply (lift_true_iff a inside).mpr
    refine ⟨fun bad => possible (route.trans (bad.trans (CNF.reach_negate route))),?_⟩
    intro t ht
    obtain ⟨occurs,outside,pathTo⟩ := (exits_iff p u t).mp ht
    exact accepts t ((exits_iff p v t).mpr ⟨occurs,outside,route.trans pathTo⟩)
  · have bit := accepts l ((exits_iff p v l).mpr ⟨live,inside,route⟩)
    simpa only [Literal.eval,lift_outside a inside] using bit

private theorem covered_true {p : Input} {r : Clause Nat} (hr : r ∈ p.1)
    (cover : covered (context p) r = true) (a : Nat → Bool) : r.eval (lift p a) = true := by
  obtain ⟨⟨v,b⟩,part,both⟩ := List.any_eq_true.mp cover
  obtain ⟨active,option⟩ := Bool.and_eq_true_iff.mp both
  obtain ⟨inside,sign⟩ := (backward_iff p (v,b)).mp active
  change b = false at sign
  subst b
  by_cases yes : lift p a v = true
  · have hb : blocked (context p) v = false := by
      have no := ((lift_true_iff a inside).mp yes).1
      by_contra clash
      apply no
      exact (reachable_iff p v (v,false)).mp (Bool.eq_true_of_not_eq_false clash)
    have available : r.any (candidate (context p) v) = true := by simpa [hb] using option
    obtain ⟨l,hl,test⟩ := List.any_eq_true.mp available
    obtain ⟨usable,route⟩ := Bool.and_eq_true_iff.mp test
    have live : l.1 ∈ p.1.vars := CNF.mem_vars.mpr ⟨r,hr,l.2,by cases l; exact hl⟩
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,(Literal.eval_eq_true_iff ..).mp
      (transfer inside yes live (by simpa using usable) ((reachable_iff p v l).mp route))⟩
  · exact (Clause.eval_eq_true_iff ..).mpr ⟨(v,false),part,Bool.eq_false_iff.mpr yes⟩

private theorem menu_eval {p : Input} {l : Literal Nat} {a : Nat → Bool}
    (usable : l.1 ∈ p.2 → l.2 = true) : (menu (context p) l).eval a = true ↔ l.eval (lift p a) = true := by
  by_cases inside : l.1 ∈ p.2
  · have bit := usable inside
    have branch : (context p).1.1.contains l.1 = true := List.contains_iff_mem.mpr inside
    rw [menu,ite_eq_left branch,Literal.eval_eq_true_iff,bit,lift,ite_eq_left (List.contains_iff_mem.mpr inside)]
    cases h : blocked (context p) l.1
    · simp only [h,Bool.false_eq_true,ite_false,value,Bool.not_false,Bool.true_and,
        CNF.eval_eq_true_iff,List.forall_mem_map,Clause.eval_cons,Clause.eval_nil,Bool.or_false,List.all_eq_true]
    · simp [h,value,CNF.eval_cons,CNF.eval_nil,Clause.eval_nil]
  · simp [menu,context,inside,lift,Literal.eval,CNF.eval_cons,Clause.eval_cons,CNF.eval_nil,Clause.eval_nil]

theorem expand_eval {p : Input} {r : Clause Nat} (width : r.length ≤ 3)
    (safe : keep (context p) r = true) (a : Nat → Bool) :
    (expand (context p) r).eval a = true ↔ r.eval (lift p a) = true := by
  have valid := keep_iff.mp safe
  rcases r with _ | ⟨l,_ | ⟨m,_ | ⟨n,_ | ⟨x,tail⟩⟩⟩⟩
  · rfl
  · have lGood := menu_eval (p := p) (a := a) (valid l List.mem_cons_self)
    simpa [expand,Clause.eval_cons,Clause.eval_nil] using lGood
  · have lGood := menu_eval (p := p) (a := a) (valid l (by simp))
    have mGood := menu_eval (p := p) (a := a) (valid m (by simp))
    simp [expand,disjoin_eval,Clause.eval_cons,Clause.eval_nil,lGood,mGood]
  · have lGood := menu_eval (p := p) (a := a) (valid l (by simp))
    have mGood := menu_eval (p := p) (a := a) (valid m (by simp))
    have nGood := menu_eval (p := p) (a := a) (valid n (by simp))
    simp [expand,disjoin_eval,Clause.eval_cons,Clause.eval_nil,lGood,mGood,nGood]
  · simp only [List.length_cons] at width
    omega

theorem emit_exact {p : Input} (width : ∀ r ∈ p.1, r.length ≤ 3) (admitted : ready p = true)
    (a : Nat → Bool) : (emit (context p,p.1)).eval a = true ↔
      ∃ b : Nat → Bool, (∀ v, v ∉ p.2 → b v = a v) ∧ p.1.eval b = true := by
  have factored : (emit (context p,p.1)).eval a = true ↔
      ∀ r ∈ p.1, keep (context p) r = true → r.eval (lift p a) = true := by
    simp only [emit,CNF.eval_eq_true_iff,List.mem_flatMap,List.mem_filter]
    constructor
    · intro h r used safe
      exact (expand_eval (width r used) safe _).mp ((CNF.eval_eq_true_iff ..).mpr
        (fun d hd => h d ⟨r,⟨used,safe⟩,hd⟩))
    · intro h d hd
      obtain ⟨r,⟨used,safe⟩,hit⟩ := hd
      exact (CNF.eval_eq_true_iff ..).mp ((expand_eval (width r used) safe _).mpr (h r used safe)) d hit
  rw [factored]
  constructor
  · intro good
    refine ⟨lift p a,fun _ off => lift_outside a off,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    have yes : check (context p) r = true := List.all_eq_true.mp admitted _ hr
    rcases Bool.or_eq_true_iff.mp yes with safe | cover
    · exact good r hr safe
    · exact covered_true hr cover a
  · rintro ⟨b,same,model⟩ r hr safe
    obtain ⟨l,used,holds⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model r hr)
    apply (Clause.eval_eq_true_iff ..).mpr
    refine ⟨l,used,?_⟩
    by_cases inside : l.1 ∈ p.2
    · have positive := keep_iff.mp safe l used inside
      rw [positive]
      exact raises same model inside (holds.trans positive)
    · exact (lift_outside a inside).trans ((same _ inside).symm.trans holds)

theorem project_exact {p : Input} {g : CNF Nat} (answer : project p = some g) (a : Nat → Bool) :
    g.eval a = true ↔ ∃ b : Nat → Bool, (∀ v, v ∉ p.2 → b v = a v) ∧ p.1.eval b = true := by
  unfold project finish at answer
  split at answer
  · rename_i yes
    cases answer
    have narrow : widthOK p.1 = true := (Bool.and_eq_true_iff.mp yes).1
    exact emit_exact (fun r hr => of_decide_eq_true (List.all_eq_true.mp narrow _ hr))
      (Bool.and_eq_true_iff.mp yes).2 a
  · simp at answer

theorem project_sat {p : Input} {g : CNF Nat} (answer : project p = some g) :
    g.Satisfiable ↔ p.1.Satisfiable := by
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨b,_,ok⟩ := (project_exact answer a).mp h
    exact ⟨b,ok⟩
  · rintro ⟨b,h⟩
    exact ⟨b,(project_exact answer b).mpr ⟨b,fun _ _ => rfl,h⟩⟩

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Obligations
