import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierProjection
import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionCoverSolver

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier

open Merge (Edges Walk connected connected_exact)

set_option maxHeartbeats 1000000

def endpoints (e : Link) : List Nat := [e.1,e.2]

def clauseNames (c : Clause) : List Nat := endpoints c.1 ++ endpoints c.2

def names (cs : Clauses) : List Nat := cs.flatMap clauseNames

def graphNames (g : Edges) : List Nat := g.flatMap endpoints

theorem graphNames_within (g : Edges) : Within (graphNames g) g := by
  intro e used
  constructor <;> exact List.mem_flatMap.mpr ⟨e,used,by simp [endpoints]⟩

inductive Selects : Clauses → Edges → Prop
  | done : Selects [] []
  | push {c : Clause} {rest : Clauses} {e : Link} {es : Edges} :
      (e = c.1 ∨ e = c.2) → Selects rest es → Selects (c::rest) (e::es)

theorem selects_within {cs : Clauses} {es : Edges} (marks : Selects cs es) : Within (names cs) es := by
  induction marks with
  | done => intro e eIn; exact (List.not_mem_nil eIn).elim
  | @push c cs e es choice tail ih =>
    intro f used
    rcases List.mem_cons.mp used with rfl | later
    · rcases choice with rfl | rfl <;> simp [names,clauseNames,endpoints]
    · exact (ih f later).imp (List.mem_append_right _) (List.mem_append_right _)

theorem selects_exact (a : Nat → Bool) (cs : Clauses) :
    (∃ chosen, Selects cs chosen ∧ Anchors.Respect chosen a) ↔ Holds a cs := by
  induction cs with
  | nil => exact ⟨fun _ c h => (List.not_mem_nil h).elim,fun _ => ⟨[],.done,fun e h => (List.not_mem_nil h).elim⟩⟩
  | cons c cs ih =>
    constructor
    · rintro ⟨chosen,selects,respects⟩
      cases selects with
      | @push _ _ e es choice tail =>
        have head := respects e List.mem_cons_self
        have prior := ih.mp ⟨es,tail,fun f h => respects f (List.mem_cons_of_mem _ h)⟩
        intro r used
        rcases List.mem_cons.mp used with rfl | used
        · exact choice.elim (fun eq => .inl (eq ▸ head)) (fun eq => .inr (eq ▸ head))
        · exact prior r used
    · intro holds
      obtain ⟨es,tail,respects⟩ := ih.mpr (fun r h => holds r (List.mem_cons_of_mem _ h))
      obtain ⟨e,which,agree⟩ : ∃ e, (e = c.1 ∨ e = c.2) ∧ Agree a e :=
        (holds c List.mem_cons_self).elim (fun h => ⟨c.1,.inl rfl,h⟩) (fun h => ⟨c.2,.inr rfl,h⟩)
      exact ⟨e::es,.push which tail,fun f h =>
        (List.mem_cons.mp h).elim (fun eq => eq.symm ▸ agree) (respects f)⟩

def Extends (pins : Ports.Ends) (cs : Clauses) (g : Edges) : Prop :=
  ∃ es, Selects cs es ∧ ¬ Walk (g++es) pins.1 pins.2

theorem extends_exact (q : Query) : Extends q.2 (prepare q).2 (prepare q).1 ↔ Pinned q := by
  constructor
  · rintro ⟨es,chosen,apart⟩
    let graph := (prepare q).1 ++ es
    let a := connected graph q.2.1
    have hi : a q.2.1 = true := (connected_exact ..).mpr .refl
    have lo : a q.2.2 = false := Bool.eq_false_iff.mpr (fun on => apart ((connected_exact ..).mp on))
    have respect := Ports.Wide.component_assignment graph q.2.1
    have mandatory : Anchors.Respect (prepare q).1 a := fun e used => respect e (List.mem_append_left es used)
    have residual : Holds a (prepare q).2 := (selects_exact a (prepare q).2).mp
      ⟨es,chosen,fun e used => respect e (List.mem_append_right (prepare q).1 used)⟩
    exact ⟨a,(preparation_exact hi lo).mpr ⟨mandatory,residual⟩,hi,lo⟩
  · rintro ⟨a,model,hi,lo⟩
    obtain ⟨mandatory,residual⟩ := (preparation_exact hi lo).mp model
    obtain ⟨es,chosen,respect⟩ := (selects_exact a (prepare q).2).mpr residual
    have all : Anchors.Respect ((prepare q).1 ++ es) a :=
      fun e used => (List.mem_append.mp used).elim (mandatory e) (respect e)
    exact ⟨es,chosen,fun hit => Bool.noConfusion (hi.symm.trans ((Anchors.path_equal all hit).trans lo))⟩

theorem boundary_connectivity {pins : Ports.Ends} {past future : List Nat} {g es : Edges}
    (before : Within past g) (extra : Within future es) :
    Walk (project (boundary pins past future) g ++ es) pins.1 pins.2 ↔ Walk (g++es) pins.1 pins.2 := by
  let retained := withPins pins []
  have within : retained ⊆ withPins pins future := by
    intro x hx
    simp only [retained,withPins,List.mem_cons,List.not_mem_nil,or_false] at hx
    simp only [withPins,List.mem_cons]
    exact hx.imp id Or.inl
  have equality := boundary_update (next := retained) before extra within
  have left := project_exact retained (project (boundary pins past future) g ++ es)
    pins.1 (by simp [retained,withPins]) pins.2 (by simp [retained,withPins])
  rw [equality] at left
  exact left.symm.trans (project_exact retained (g++es)
    pins.1 (by simp [retained,withPins]) pins.2 (by simp [retained,withPins]))

theorem extends_project (pins : Ports.Ends) (past : List Nat) (cs : Clauses) (g : Edges)
    (scope : Within past g) :
    Extends pins cs (project (boundary pins past (names cs)) g) ↔ Extends pins cs g := by
  constructor
  · rintro ⟨es,chosen,separate⟩
    exact ⟨es,chosen,fun on => separate ((boundary_connectivity scope (selects_within chosen)).mpr on)⟩
  · rintro ⟨es,chosen,separate⟩
    exact ⟨es,chosen,fun on => separate ((boundary_connectivity scope (selects_within chosen)).mp on)⟩

theorem extends_avoids_pins {pins : Ports.Ends} {cs : Clauses} {g : Edges}
    (possible : Extends pins cs g) : ¬ Walk g pins.1 pins.2 := by
  obtain ⟨es,_,apart⟩ := possible
  exact fun path => apart (walk_mono (fun _ used => List.mem_append_left es used) path)

theorem extends_step {pins : Ports.Ends} {g : Edges} {c : Clause} {cs : Clauses} :
    Extends pins (c::cs) g ↔
      ∃ e, (e = c.1 ∨ e = c.2) ∧ Extends pins cs (g++[e]) := by
  constructor
  · rintro ⟨es,selects,apart⟩
    cases selects with
    | @push _ _ e es which rest =>
      exact ⟨e,which,es,rest,by simpa [List.append_assoc] using apart⟩
  · rintro ⟨e,which,es,rest,apart⟩
    exact ⟨e::es,.push which rest,by simpa [List.append_assoc] using apart⟩

def separated (pins : Ports.Ends) (g : Edges) : Bool :=
  !connected g pins.1 pins.2

theorem separated_exact {pins : Ports.Ends} {g : Edges} :
    separated pins g = true ↔ ¬ Walk g pins.1 pins.2 := by
  simpa only [separated,Bool.not_eq_true',Bool.eq_false_iff] using not_congr (connected_exact g pins.1 pins.2)

def seenNext (past : List Nat) (c : Clause) : List Nat := (clauseNames c ++ past).dedup

def layer (pins : Ports.Ends) (live : List Nat) (c : Clause) (states : List Edges) : List Edges :=
  ((states.flatMap fun g => [project live (g++[c.1]),project live (g++[c.2])]).filter (separated pins)).dedup

def Starts (pins : Ports.Ends) (past : List Nat) (states : List Edges) : Prop :=
  (∀ g ∈ states, Within past g ∧ separated pins g = true) ∧ pins.1 ∈ past ∧ pins.2 ∈ past

/-- Exact membership after the layer's pruning and deduplication. -/
theorem mem_layer {pins : Ports.Ends} {live : List Nat} {c : Clause} {states : List Edges} {g : Edges} :
    g ∈ layer pins live c states ↔
      separated pins g = true ∧ ∃ h ∈ states, ∃ e, (e = c.1 ∨ e = c.2) ∧ g = project live (h++[e]) := by
  simp only [layer,List.mem_dedup,List.mem_filter,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨⟨h,used,first | second⟩,apart⟩
    · exact ⟨apart,h,used,c.1,.inl rfl,first⟩
    · exact ⟨apart,h,used,c.2,.inr rfl,second⟩
  · rintro ⟨apart,h,used,e,which,eq⟩
    rcases which with rfl | rfl
    · exact ⟨⟨h,used,.inl eq⟩,apart⟩
    · exact ⟨⟨h,used,.inr eq⟩,apart⟩

theorem step_scope {pres : List Nat} {g : Edges} {c : Clause} {e : Link}
    (old : Within pres g) (which : e = c.1 ∨ e = c.2) : Within (seenNext pres c) (g++[e]) := by
  intro f used
  rcases List.mem_append.mp used with earlier | new
  · obtain ⟨a,b⟩ := old f earlier
    simp [seenNext,a,b]
  · have eq : f = e := by simpa using new
    subst f
    rcases which with rfl | rfl <;> simp [seenNext,clauseNames,endpoints]

theorem boundary_in_past {pins : Ports.Ends} {past future : List Nat}
    (hi : pins.1 ∈ past) (lo : pins.2 ∈ past) : boundary pins past future ⊆ past := by
  intro n seen
  rcases mem_boundary.mp seen with rfl | rfl | ⟨already,_⟩
  · exact hi
  · exact lo
  · exact already

theorem exists_layer_exact {pins : Ports.Ends} {past : List Nat} {c : Clause} {cs : Clauses} {states : List Edges}
    (scope : Starts pins past states) :
    (∃ g ∈ layer pins (boundary pins (seenNext past c) (names cs)) c states, Extends pins cs g) ↔
      ∃ g ∈ states, Extends pins (c::cs) g := by
  constructor
  · rintro ⟨_,used,possible⟩
    obtain ⟨_,h,hIn,e,which,rfl⟩ := mem_layer.mp used
    have expanded := (extends_project pins (seenNext past c) cs (h++[e])
      (step_scope (scope.1 h hIn).1 which)).mp possible
    exact ⟨h,hIn,extends_step.mpr ⟨e,which,expanded⟩⟩
  · rintro ⟨h,hIn,possible⟩
    obtain ⟨e,which,extended⟩ := extends_step.mp possible
    have projected := (extends_project pins (seenNext past c) cs (h++[e])
      (step_scope (scope.1 h hIn).1 which)).mpr extended
    exact ⟨_,mem_layer.mpr ⟨separated_exact.mpr (extends_avoids_pins projected),h,hIn,e,which,rfl⟩,projected⟩

abbrev State := (List Nat × Clauses) × Option (List Edges)

def limit (cap : Nat) (gs : List Edges) : Option (List Edges) :=
  if gs.length ≤ cap then some gs else none

def initial (cap : Nat) (d : Data) : State :=
  let past := (withPins d.1 (graphNames d.2.1)).dedup
  let g := project (boundary d.1 past (names d.2.2)) d.2.1
  ((past,d.2.2),limit cap ([g].filter (separated d.1)))

def tick (cap : Nat) (pins : Ports.Ends) (state : State) : State :=
  match state.1.2 with
  | [] => state
  | c :: cs =>
    let next := seenNext state.1.1 c
    let live := boundary pins next (names cs)
    ((next,cs),state.2.bind fun gs => limit cap (layer pins live c gs))

def run (cap : Nat) (d : Data) : State :=
  (tick cap d.1)^[d.2.2.length] (initial cap d)

def solve (cap : Nat) (q : Query) : Option Bool :=
  (run cap (snapshot q)).2.map fun states => !states.isEmpty

attribute [local irreducible] separated project names graphNames boundary layer

theorem limit_some {cap : Nat} {xs ys : List Edges} (ok : limit cap xs = some ys) :
    xs = ys ∧ xs.length ≤ cap := by
  by_cases room : xs.length ≤ cap
  · exact ⟨by simpa [limit,room] using ok,room⟩
  · simp [limit,room] at ok

theorem tick_some {cap : Nat} {pins : Ports.Ends} {state : State} {gs : List Edges}
    (ok : (tick cap pins state).2 = some gs) : ∃ prev, state.2 = some prev := by
  rcases state with ⟨⟨past,cs⟩,states⟩
  cases cs with
  | nil => exact ⟨gs,ok⟩
  | cons c cs =>
    cases states with
    | none => simp [tick] at ok
    | some prev => exact ⟨prev,rfl⟩

theorem initial_starts {cap : Nat} {d : Data} {gs : List Edges} (ok : (initial cap d).2 = some gs) :
    Starts d.1 (initial cap d).1.1 gs := by
  let past := (withPins d.1 (graphNames d.2.1)).dedup
  let g := project (boundary d.1 past (names d.2.2)) d.2.1
  change limit cap ([g].filter (separated d.1)) = some gs at ok
  have eq := (limit_some ok).1
  have hi : d.1.1 ∈ past := by simp [past,withPins]
  have lo : d.1.2 ∈ past := by simp [past,withPins]
  refine ⟨?_,hi,lo⟩
  intro h used
  rw [← eq] at used
  have same : h = g := by simpa using (List.mem_filter.mp used).1
  refine ⟨?_,(List.mem_filter.mp used).2⟩
  subst h
  exact fun e seen => (project_within _ _ e seen).imp
    (fun a => boundary_in_past hi lo a) (fun b => boundary_in_past hi lo b)

theorem initial_exact {cap : Nat} {d : Data} {gs : List Edges} (ok : (initial cap d).2 = some gs) :
    (∃ g ∈ gs, Extends d.1 d.2.2 g) ↔ Extends d.1 d.2.2 d.2.1 := by
  let past := (withPins d.1 (graphNames d.2.1)).dedup
  let g := project (boundary d.1 past (names d.2.2)) d.2.1
  change limit cap ([g].filter (separated d.1)) = some gs at ok
  have eq := (limit_some ok).1
  have visible : Within past d.2.1 := by
    intro e used
    obtain ⟨h₁,h₂⟩ := graphNames_within d.2.1 e used
    simp [past,withPins,h₁,h₂]
  have projection := extends_project d.1 past d.2.2 d.2.1 visible
  rw [← eq]
  constructor
  · rintro ⟨h,used,possible⟩
    have same : h = g := by simpa using (List.mem_filter.mp used).1
    subst h
    exact projection.mp possible
  · intro possible
    have projected := projection.mpr possible
    exact ⟨g,List.mem_filter.mpr ⟨by simp,separated_exact.mpr (extends_avoids_pins projected)⟩,projected⟩

theorem tick_exact {cap : Nat} {pins : Ports.Ends} {s : State} {old gs : List Edges}
    (prior : s.2 = some old) (scope : Starts pins s.1.1 old) (ok : (tick cap pins s).2 = some gs) :
    Starts pins (tick cap pins s).1.1 gs ∧
      ((∃ g ∈ gs, Extends pins (tick cap pins s).1.2 g) ↔ ∃ g ∈ old, Extends pins s.1.2 g) := by
  rcases s with ⟨⟨past,cs⟩,store⟩
  change store = some old at prior
  subst store
  cases cs with
  | nil =>
    change some old = some gs at ok
    have same := Option.some.inj ok
    subst gs
    exact ⟨scope,Iff.rfl⟩
  | cons c cs =>
    let next := seenNext past c
    let live := boundary pins next (names cs)
    change limit cap (layer pins live c old) = some gs at ok
    have eq := (limit_some ok).1
    have hi : pins.1 ∈ next := by simp [next,seenNext,scope.2.1]
    have lo : pins.2 ∈ next := by simp [next,seenNext,scope.2.2]
    change Starts pins next gs ∧ ((∃ g ∈ gs, Extends pins cs g) ↔ ∃ g ∈ old, Extends pins (c::cs) g)
    rw [← eq]
    refine ⟨⟨?_,hi,lo⟩,exists_layer_exact scope⟩
    intro g used
    obtain ⟨apart,h,_,e,_,rfl⟩ := mem_layer.mp used
    refine ⟨?_,apart⟩
    exact fun f hit => (project_within live (h++[e]) f hit).imp
      (fun a => boundary_in_past hi lo a) (fun b => boundary_in_past hi lo b)

theorem tick_length (cap : Nat) (pins : Ports.Ends) (s : State) :
    (tick cap pins s).1.2.length = s.1.2.length - 1 := by
  rcases s with ⟨⟨past,cs⟩,store⟩
  cases cs <;> simp [tick]

theorem run_empty (cap : Nat) (d : Data) : (run cap d).1.2 = [] := by
  have sizes (i : Nat) :
      (((tick cap d.1)^[i]) (initial cap d)).1.2.length = d.2.2.length - i := by
    induction i with
    | zero => simp [initial]
    | succ i ih =>
      rw [Function.iterate_succ_apply',tick_length,ih]
      omega
  exact List.length_eq_zero_iff.mp (by simpa [run] using sizes d.2.2.length)

private theorem iterates_invariant {cap : Nat} {d : Data} (i : Nat) (gs : List Edges)
    (h : (((tick cap d.1)^[i]) (initial cap d)).2 = some gs) :
    let s := ((tick cap d.1)^[i]) (initial cap d)
    Starts d.1 s.1.1 gs ∧
      ((∃ g ∈ gs, Extends d.1 s.1.2 g) ↔ Extends d.1 d.2.2 d.2.1) := by
  induction i generalizing gs with
  | zero => exact ⟨initial_starts h,initial_exact h⟩
  | succ i ih =>
    simp only [Function.iterate_succ_apply'] at h ⊢
    obtain ⟨old,before⟩ := tick_some h
    obtain ⟨scope,preservation⟩ := ih old before
    obtain ⟨next,eq⟩ := tick_exact before scope h
    exact ⟨next,eq.trans preservation⟩

theorem run_exact {cap : Nat} {d : Data} {gs : List Edges} (ok : (run cap d).2 = some gs) :
    (∃ g ∈ gs, ¬ Walk g d.1.1 d.1.2) ↔ Extends d.1 d.2.2 d.2.1 := by
  have result := (iterates_invariant d.2.2.length gs ok).2
  change (∃ g ∈ gs, Extends d.1 (run cap d).1.2 g) ↔ Extends d.1 d.2.2 d.2.1 at result
  rw [run_empty] at result
  refine Iff.trans ?_ result
  constructor
  · rintro ⟨g,used,apart⟩
    exact ⟨g,used,[],.done,by simpa using apart⟩
  · rintro ⟨g,used,es,selects,apart⟩
    cases selects
    exact ⟨g,used,by simpa using apart⟩

theorem final_separated {cap : Nat} {d : Data} {gs : List Edges}
    (ok : (run cap d).2 = some gs) : ∀ g ∈ gs, separated d.1 g = true :=
  fun g used => ((iterates_invariant d.2.2.length gs ok).1.1 g used).2

theorem solve_sound {cap : Nat} {q : Query} {answer : Bool} (ok : solve cap q = some answer) :
    answer = true ↔ Pinned q := by
  cases state : (run cap (snapshot q)).2 with
  | none => simp [solve,state] at ok
  | some gs =>
    have value : (!gs.isEmpty) = answer := Option.some.inj (by simpa only [solve,state,Option.map_some] using ok)
    rw [← value,← extends_exact]
    refine Iff.trans ?_ (run_exact state)
    constructor
    · intro nonempty
      cases gs with
      | nil => simp at nonempty
      | cons g rest => exact ⟨g,List.mem_cons_self,separated_exact.mp (final_separated state g List.mem_cons_self)⟩
    · rintro ⟨g,used,_⟩
      cases gs with
      | nil => exact (List.not_mem_nil used).elim
      | cons g rest => rfl

theorem layer_generated_count (live : List Nat) (c : Clause) (gs : List Edges) :
    (gs.flatMap fun g => [project live (g++[c.1]),project live (g++[c.2])]).length = 2 * gs.length := by
  simp [List.length_flatMap,Nat.mul_comm]

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier
