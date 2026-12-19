import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierDominanceCheckpoint

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Dominance

open Merge (Edges Walk)

set_option maxHeartbeats 1400000

theorem selects_snoc {done : Clauses} {c : Clause} {es : Edges} :
    Selects (done++[c]) es ↔
      ∃ prior e, Selects done prior ∧ (e = c.1 ∨ e = c.2) ∧ es = prior++[e] := by
  induction done generalizing es with
  | nil =>
    constructor
    · intro selected
      cases selected with
      | @push _ _ e rest which tail =>
        cases tail
        exact ⟨[],e,.done,which,rfl⟩
    · rintro ⟨prior,e,old,which,rfl⟩
      cases old
      exact .push which .done
  | cons d ds ih =>
    constructor
    · intro selected
      cases selected with
      | @push _ _ head rest which tail =>
        obtain ⟨prior,e,ok,side,rfl⟩ := ih.mp tail
        exact ⟨head::prior,e,.push which ok,side,rfl⟩
    · rintro ⟨prior,e,old,which,rfl⟩
      cases old with
      | @push _ _ first tail side old =>
        exact .push side (ih.mpr ⟨tail,e,old,which,rfl⟩)

def frontier (pins : Ports.Ends) (s : State) : List Nat := boundary pins s.1.1 (names s.1.2)

def prefixes (pins : Ports.Ends) (fixed : Edges) (done : Clauses) (g : Edges) : Prop :=
  (∃ es, Selects done es ∧ g = fixed ++ es) ∧ ¬ Walk g pins.1 pins.2

def Represents (pins : Ports.Ends) (fixed : Edges) (done : Clauses) (s : State) (gs : List Edges) : Prop :=
  (graphNames fixed ++ names done ⊆ s.1.1) ∧
    (∀ g ∈ gs, ∃ full, prefixes pins fixed done full ∧ g = project (frontier pins s) full) ∧
    ∀ full, prefixes pins fixed done full → ∃ g ∈ gs, g ⊆ project (frontier pins s) full

private theorem both_pins (pins : Ports.Ends) (past future : List Nat) :
    pins.1 ∈ boundary pins past future ∧ pins.2 ∈ boundary pins past future :=
  ⟨mem_boundary.mpr (.inl rfl),mem_boundary.mpr (.inr (.inl rfl))⟩

private theorem projected_pins {pins : Ports.Ends} {past future : List Nat} {g : Edges} :
    Walk (project (boundary pins past future) g) pins.1 pins.2 ↔ Walk g pins.1 pins.2 :=
  project_exact _ g _ (both_pins ..).1 _ (both_pins ..).2

private theorem complete_graph_scope {pins : Ports.Ends} {fixed : Edges} {done : Clauses}
    {s : State} {gs : List Edges} (repr : Represents pins fixed done s gs)
    {g : Edges} (one : ∃ es, Selects done es ∧ g = fixed++es) : Within s.1.1 g := by
  obtain ⟨es,chosen,rfl⟩ := one
  intro e used
  rcases List.mem_append.mp used with old | newest
  · exact (graphNames_within fixed e old).imp
      (fun x => repr.1 (List.mem_append_left _ x)) (fun y => repr.1 (List.mem_append_left _ y))
  · exact (selects_within chosen e newest).imp
      (fun x => repr.1 (List.mem_append_right _ x)) (fun y => repr.1 (List.mem_append_right _ y))

private theorem selected_suffix {c : Clause} {cs : Clauses} {e : Link} (which : e = c.1 ∨ e = c.2) :
    Within (names (c::cs)) [e] := by
  have one : Within (names [c]) [e] := selects_within (.push which .done)
  intro f used
  have emb {x : Nat} (before : x ∈ names [c]) : x ∈ names (c::cs) :=
    List.mem_append_left (names cs) (by simpa [names] using before)
  exact (one f used).imp emb emb

private theorem boundary_next_in {pins : Ports.Ends} {past : List Nat} {c : Clause} {cs : Clauses} :
    boundary pins (seenNext past c) (names cs) ⊆ withPins pins (names (c::cs)) := by
  intro x hx
  rcases mem_boundary.mp hx with a | b | ⟨_,later⟩
  · simp [withPins,a]
  · simp [withPins,b]
  · simp [withPins,names,List.mem_append_right (clauseNames c) (show x ∈ cs.flatMap clauseNames from later)]

private theorem append_included {a b : Edges} (sub : a ⊆ b) (es : Edges) : a++es ⊆ b++es :=
  fun _ used => (List.mem_append.mp used).elim (fun old => List.mem_append_left es (sub old)) (List.mem_append_right b)

private theorem project_mono (live : List Nat) {a b : Edges} (sub : a ⊆ b) :
    project live a ⊆ project live b :=
  project_included_iff.mpr (fun _ _ _ _ path => walk_mono sub path)

private theorem all_seen_next {fixed : Edges} {done : Clauses} {past : List Nat} {c : Clause}
    (seen : graphNames fixed ++ names done ⊆ past) :
    graphNames fixed ++ names (done++[c]) ⊆ seenNext past c := by
  intro x used
  have oldShape : names (done++[c]) = names done ++ clauseNames c := by simp [names]
  rw [oldShape,← List.append_assoc] at used
  apply List.mem_dedup.mpr
  exact (List.mem_append.mp used).elim (fun inOld => List.mem_append_right _ (seen inOld)) (List.mem_append_left _)

private theorem extends_with_last {pins : Ports.Ends} {fixed : Edges} {done : Clauses} {c : Clause} {full : Edges}
    (made : prefixes pins fixed (done++[c]) full) :
    ∃ prior e, prefixes pins fixed done prior ∧ (e = c.1 ∨ e = c.2) ∧ full = prior++[e] := by
  obtain ⟨⟨picked,selected,rfl⟩,apart⟩ := made
  obtain ⟨old,e,selectedOld,which,rfl⟩ := selects_snoc.mp selected
  refine ⟨fixed++old,e,⟨⟨old,selectedOld,rfl⟩,?_⟩,which,by simp [List.append_assoc]⟩
  intro joins
  apply apart
  rw [← List.append_assoc]
  exact walk_mono (fun _ h => List.mem_append_left [e] h) joins

private theorem makes_last {pins : Ports.Ends} {fixed : Edges} {done : Clauses} {c : Clause} {full : Edges} {e : Link}
    (old : prefixes pins fixed done full) (which : e = c.1 ∨ e = c.2)
    (apart : ¬ Walk (full++[e]) pins.1 pins.2) : prefixes pins fixed (done++[c]) (full++[e]) := by
  obtain ⟨⟨picked,selected,rfl⟩,_⟩ := old
  exact ⟨⟨picked++[e],selects_snoc.mpr ⟨picked,e,selected,which,rfl⟩,by simp [List.append_assoc]⟩,apart⟩

attribute [local irreducible] layer project graphNames names boundary separated minimal

theorem initial_represents {cap : Nat} {d : Data} {gs : List Edges} (ready : (initial cap d).2 = some gs) :
    Represents d.1 d.2.1 [] (initial cap d) gs := by
  let past := (withPins d.1 (graphNames d.2.1)).dedup
  let g := project (boundary d.1 past (names d.2.2)) d.2.1
  change limit cap ([g].filter (separated d.1)) = some gs at ready
  have eq := (limit_some ready).1
  have sep : ∀ h ∈ gs, separated d.1 h = true := by
    rw [← eq]
    exact fun _ used => (List.mem_filter.mp used).2
  refine ⟨?_,?_,?_⟩
  · intro x used
    have empty : names [] = [] := by simp [names]
    rw [empty,List.append_nil] at used
    exact List.mem_dedup.mpr (by simp [withPins,used])
  · intro h used
    have hit := sep h used
    rw [← eq] at used
    have same : h = g := by simpa using (List.mem_filter.mp used).1
    subst h
    exact ⟨d.2.1,⟨⟨[],.done,by simp⟩,fun joined =>
      (separated_exact.mp hit) (projected_pins.mpr joined)⟩,rfl⟩
  · rintro f ⟨⟨es,selected,rfl⟩,apart⟩
    cases selected
    have kept : separated d.1 g = true :=
      separated_exact.mpr (fun joined => apart (by simpa only [List.append_nil] using projected_pins.mp joined))
    refine ⟨g,?_ ,?_⟩
    · rw [← eq]
      exact List.mem_filter.mpr ⟨List.mem_cons_self,kept⟩
    · simp only [List.append_nil]
      exact List.Subset.refl _

theorem reduced_tick_represents {cap : Nat} {pins : Ports.Ends} {fixed : Edges} {done : Clauses}
    {past : List Nat} {c : Clause} {cs : Clauses} {before after : List Edges}
    (repr : Represents pins fixed done ((past,c::cs),some before) before)
    (ready : (reducedTick minimal cap pins ((past,c::cs),some before)).2 = some after) :
    Represents pins fixed (done++[c]) (reducedTick minimal cap pins ((past,c::cs),some before)) after := by
  let next := seenNext past c
  let live := boundary pins next (names cs)
  let pool := layer pins live c before
  obtain ⟨raw,mid,out⟩ := reduceStore_some ready
  change limit (2*cap) pool = some raw at mid
  have stage := (limit_some mid).1
  rw [← stage] at out
  have update {g : Edges} {e : Link} (old : prefixes pins fixed done g) (side : e = c.1 ∨ e = c.2) :
      project live (project (boundary pins past (names (c::cs))) g ++ [e]) = project live (g++[e]) :=
    boundary_update (complete_graph_scope repr old.1) (selected_suffix side) boundary_next_in
  change (graphNames fixed ++ names (done++[c]) ⊆ next) ∧
    (∀ g ∈ after, ∃ full, prefixes pins fixed (done++[c]) full ∧ g = project live full) ∧
    ∀ full, prefixes pins fixed (done++[c]) full → ∃ g ∈ after, g ⊆ project live full
  rw [← out]
  refine ⟨all_seen_next repr.1,?_,?_⟩
  · intro g used
    obtain ⟨good,h,hIn,e,side,eq⟩ := mem_layer.mp ((minimal_sublist pool).subset used)
    obtain ⟨prior,beforeOk,priorEq⟩ := repr.2.1 h hIn
    have projection : g = project live (prior++[e]) := eq.trans (priorEq ▸ update beforeOk side)
    have pinsApart : ¬ Walk (prior++[e]) pins.1 pins.2 :=
      fun hit => separated_exact.mp good (projection.symm ▸ projected_pins.mpr hit)
    exact ⟨prior++[e],makes_last beforeOk side pinsApart,projection⟩
  · intro full made
    obtain ⟨prior,e,old,side,rfl⟩ := extends_with_last made
    obtain ⟨h,hIn,sub⟩ := repr.2.2 prior old
    let candidate := project live (h++[e])
    have weaker : candidate ⊆ project live (prior++[e]) := by
      rw [← update old side]
      exact project_mono live (append_included sub [e])
    have sep : separated pins candidate = true :=
      separated_exact.mpr (fun hit => made.2 (projected_pins.mp (walk_mono weaker hit)))
    have used : candidate ∈ pool := mem_layer.mpr ⟨sep,h,hIn,e,side,rfl⟩
    obtain ⟨kept,keptIn,incl⟩ := minimal_reaches used
    exact ⟨kept,keptIn,fun _ seen => weaker (incl seen)⟩

def prefixRun (cap : Nat) (pins : Ports.Ends) (fixed : Edges) (done rest : Clauses) : State :=
  (reducedTick minimal cap pins)^[done.length] (initial cap (pins,fixed,done++rest))

theorem prefixRun_snoc (cap : Nat) (pins : Ports.Ends) (fixed : Edges) (done : Clauses) (c : Clause) (cs : Clauses) :
    prefixRun cap pins fixed (done++[c]) cs = reducedTick minimal cap pins (prefixRun cap pins fixed done (c::cs)) := by
  simp [prefixRun,List.append_assoc,Function.iterate_succ_apply']

theorem prefixRun_waiting (cap : Nat) (pins : Ports.Ends) (fixed : Edges) (done cs : Clauses) :
    (prefixRun cap pins fixed done cs).1.2 = cs := by
  induction done using List.reverseRecOn generalizing cs with
  | nil => rfl
  | append_singleton init c ih =>
    rw [prefixRun_snoc,reducedTick_frame]
    let s := prefixRun cap pins fixed init (c::cs)
    have equation : s.1.2 = c::cs := ih (c::cs)
    have form : s = ((s.1.1,c::cs),s.2) := Prod.ext (Prod.ext rfl equation) rfl
    change (tick cap pins s).1.2 = cs
    rw [form]
    rfl

theorem prefixRun_represents {cap : Nat} {pins : Ports.Ends} {fixed : Edges} {done cs : Clauses}
    {gs : List Edges} (ready : (prefixRun cap pins fixed done cs).2 = some gs) :
    Represents pins fixed done (prefixRun cap pins fixed done cs) gs := by
  induction done using List.reverseRecOn generalizing cs gs with
  | nil => exact initial_represents ready
  | append_singleton init c ih =>
    rw [prefixRun_snoc] at ready ⊢
    let s := prefixRun cap pins fixed init (c::cs)
    have hit : (reducedTick minimal cap pins s).2 = some gs := ready
    obtain ⟨_,mid,_⟩ := reduceStore_some hit
    obtain ⟨before,prev⟩ := tick_some mid
    have someForm : s = ((s.1.1,c::cs),some before) :=
      Prod.ext (Prod.ext rfl (prefixRun_waiting ..)) prev
    have known : Represents pins fixed init s before := ih prev
    rw [someForm] at hit known
    change Represents pins fixed (init++[c]) (reducedTick minimal cap pins s) gs
    rw [someForm]
    exact reduced_tick_represents known hit

theorem reduceStore_count {shrink : List Edges → List Edges} {cap : Nat} {s : State} {gs : List Edges}
    (ready : (reduceStore shrink cap s).2 = some gs) : gs.length ≤ cap := by
  cases hit : s.2 with
  | none => simp [reduceStore,hit] at ready
  | some raw =>
    have ok : limit cap (shrink raw) = some gs := by simpa [reduceStore,hit] using ready
    obtain ⟨same,small⟩ := limit_some ok
    exact same ▸ small

theorem prefixRun_count {cap : Nat} {pins : Ports.Ends} {fixed : Edges} {done cs : Clauses}
    {gs : List Edges} (ready : (prefixRun cap pins fixed done cs).2 = some gs) :
    gs.length ≤ cap := by
  cases done using List.reverseRecOn with
  | nil =>
    change (initial cap (pins,fixed,cs)).2 = some gs at ready
    unfold initial at ready
    obtain ⟨same,small⟩ := limit_some ready
    exact same ▸ small
  | append_singleton init c =>
    rw [prefixRun_snoc] at ready
    exact reduceStore_count ready

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Dominance
