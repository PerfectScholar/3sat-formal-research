import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierSearchNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Dominance

open Merge (Edges Walk)
open SignedSharing (encForm)
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1200000

def included (a b : Edges) : Bool := a.all b.contains

theorem included_exact {a b : Edges} : included a b = true ↔ a ⊆ b := by
  simp only [included,List.all_eq_true,List.contains_eq_mem,decide_eq_true_eq]
  rfl

def strictlyBelow (a b : Edges) : Bool := included a b && !included b a

theorem strictlyBelow_exact {a b : Edges} : strictlyBelow a b = true ↔ a ⊆ b ∧ ¬ b ⊆ a := by
  simp only [strictlyBelow,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff]
  exact and_congr included_exact (not_congr included_exact)

def minimal (states : List Edges) : List Edges :=
  states.filter fun b => !(states.any fun a => strictlyBelow a b)

theorem mem_minimal {states : List Edges} {g : Edges} :
    g ∈ minimal states ↔ g ∈ states ∧ ∀ a ∈ states, strictlyBelow a g ≠ true := by
  simp only [minimal,List.mem_filter,Bool.not_eq_true',Bool.eq_false_iff]
  exact and_congr_right (fun _ => (not_congr List.any_eq_true).trans (by simp only [not_exists,not_and]))

theorem minimal_sublist (states : List Edges) : (minimal states).Sublist states := List.filter_sublist

theorem minimal_nodup {states : List Edges} (nd : states.Nodup) : (minimal states).Nodup :=
  (minimal_sublist states).nodup nd

private theorem edge_count_strict {a b : Edges} (less : strictlyBelow a b = true) :
    a.dedup.length < b.dedup.length := by
  classical
  obtain ⟨sub,notBack⟩ := strictlyBelow_exact.mp less
  have miss : ∃ e ∈ b, e ∉ a := by
    by_contra no
    apply notBack
    intro e used
    by_contra lost
    exact no ⟨e,used,lost⟩
  obtain ⟨e,present,absent⟩ := miss
  have nd : (e::a.dedup).Nodup :=
    List.nodup_cons.mpr ⟨fun h => absent (List.mem_dedup.mp h),List.nodup_dedup _⟩
  have includedIn : e::a.dedup ⊆ b.dedup := by
    intro f hf
    apply List.mem_dedup.mpr
    rcases List.mem_cons.mp hf with rfl | before
    · exact present
    · exact sub (List.mem_dedup.mp before)
  exact lt_of_lt_of_le (Nat.lt_succ_self _) (nd.length_le_of_subset includedIn)

theorem minimal_reaches {states : List Edges} {g : Edges} (used : g ∈ states) :
    ∃ weaker ∈ minimal states, weaker ⊆ g := by
  induction measure : g.dedup.length using Nat.strong_induction_on generalizing g with
  | ind n ih =>
    by_cases survives : g ∈ minimal states
    · exact ⟨g,survives,List.Subset.refl _⟩
    · have found : ∃ h ∈ states, strictlyBelow h g = true := by
        classical
        by_contra absent
        apply survives
        exact mem_minimal.mpr ⟨used,fun h hh sub => absent ⟨h,hh,sub⟩⟩
      obtain ⟨near,nearIn,strict⟩ := found
      have shorter : near.dedup.length < n := measure ▸ edge_count_strict strict
      obtain ⟨chosen,kept,sub⟩ := ih _ shorter nearIn rfl
      exact ⟨chosen,kept,fun _ hit => (strictlyBelow_exact.mp strict).1 (sub hit)⟩

theorem minimal_antichain {states : List Edges} {a b : Edges}
    (ha : a ∈ minimal states) (hb : b ∈ minimal states) (sub : a ⊆ b) : b ⊆ a := by
  classical
  by_contra no
  exact (mem_minimal.mp hb).2 a ((minimal_sublist states).subset ha)
    (strictlyBelow_exact.mpr ⟨sub,no⟩)

theorem project_included_iff {live : List Nat} {a b : Edges} :
    project live a ⊆ project live b ↔ ∀ x ∈ live, ∀ y ∈ live, Walk a x y → Walk b x y := by
  constructor
  · intro sub x hx y hy path
    exact (project_exact live b x hx y hy).mp
      (walk_mono sub ((project_exact live a x hx y hy).mpr path))
  · intro sub e used
    obtain ⟨within,sorted,walk⟩ := project_edge.mp used
    exact project_edge.mpr ⟨within,sorted,sub _ within.1 _ within.2 walk⟩

theorem extends_of_included {pins : Ports.Ends} {cs : Clauses} {a b : Edges}
    (weak : a ⊆ b) (yes : Extends pins cs b) : Extends pins cs a := by
  obtain ⟨es,selects,apart⟩ := yes
  have sub : a++es ⊆ b++es := by
    intro e he
    exact (List.mem_append.mp he).elim (fun h => List.mem_append_left es (weak h)) (List.mem_append_right b)
  exact ⟨es,selects,fun path => apart (walk_mono sub path)⟩

theorem minimal_exact (pins : Ports.Ends) (cs : Clauses) (states : List Edges) :
    (∃ g ∈ minimal states, Extends pins cs g) ↔ ∃ g ∈ states, Extends pins cs g := by
  constructor
  · rintro ⟨g,h,possible⟩
    exact ⟨g,(minimal_sublist states).subset h,possible⟩
  · rintro ⟨g,h,possible⟩
    obtain ⟨weaker,kept,sub⟩ := minimal_reaches h
    exact ⟨weaker,kept,extends_of_included sub possible⟩

theorem layer_length_le (pins : Ports.Ends) (live : List Nat) (c : Clause) (gs : List Edges) :
    (layer pins live c gs).length ≤ 2*gs.length := by
  rw [← layer_generated_count live c gs]
  exact (List.dedup_sublist _).length_le.trans (List.length_filter_le ..)

theorem layer_subset {pins : Ports.Ends} {live : List Nat} {c : Clause} {as bs : List Edges}
    (sub : as ⊆ bs) : layer pins live c as ⊆ layer pins live c bs := by
  intro g used
  obtain ⟨ok,h,old,e,which,same⟩ := mem_layer.mp used
  exact mem_layer.mpr ⟨ok,h,sub old,e,which,same⟩

private theorem layer_nodup (pins : Ports.Ends) (live : List Nat) (c : Clause) (gs : List Edges) :
    (layer pins live c gs).Nodup := List.nodup_dedup _

theorem next_full_layer {cap : Nat} {pins : Ports.Ends} {past : List Nat} {c : Clause}
    {cs : Clauses} {gs : List Edges} (small : gs.length ≤ cap) :
    (tick (2*cap) pins ((past,c::cs),some gs)).2 =
      some (layer pins (boundary pins (seenNext past c) (names cs)) c gs) := by
  have room := (layer_length_le pins (boundary pins (seenNext past c) (names cs)) c gs).trans
    (Nat.mul_le_mul_left 2 small)
  simp [tick,limit,room]

theorem reduced_tick_refines {cap : Nat} {pins : Ports.Ends} {frame : List Nat × Clauses}
    {as bs gs : List Edges} (enough : as.length ≤ cap) (sub : as ⊆ bs)
    (old : (tick cap pins (frame,some bs)).2 = some gs) :
    ∃ ys, (reducedTick minimal cap pins (frame,some as)).2 = some ys ∧ ys ⊆ gs ∧ ys.length ≤ cap := by
  rcases frame with ⟨past,cs⟩
  cases cs with
  | nil =>
    change some bs = some gs at old
    have eq := Option.some.inj old
    subst gs
    have room := (minimal_sublist as).length_le.trans enough
    exact ⟨minimal as,by simp [reducedTick,reduceStore,tick,limit,room],
      fun _ used => sub ((minimal_sublist as).subset used),room⟩
  | cons c cs =>
    let live := boundary pins (seenNext past c) (names cs)
    let source := layer pins live c bs
    let upto := layer pins live c as
    change limit cap source = some gs at old
    obtain ⟨same,room⟩ := limit_some old
    have contained : upto ⊆ source := layer_subset sub
    have fits := (minimal_sublist upto).length_le.trans
      (((layer_nodup pins live c as).length_le_of_subset contained).trans room)
    refine ⟨minimal upto,?_,fun _ used => same ▸ contained ((minimal_sublist upto).subset used),fits⟩
    change ((tick (2*cap) pins ((past,c::cs),some as)).2.bind
      (fun xs => limit cap (minimal xs))) = some (minimal upto)
    rw [next_full_layer enough]
    change limit cap (minimal upto) = some (minimal upto)
    simp [limit,fits]

private theorem tick_same_frame (cap : Nat) (pins : Ports.Ends) {s t : State}
    (agree : s.1 = t.1) : (tick cap pins s).1 = (tick cap pins t).1 := by
  rcases s with ⟨frame,ss⟩
  rcases t with ⟨other,tt⟩
  change frame = other at agree
  subst other
  rcases frame with ⟨past,cs⟩
  cases cs <;> rfl

section
attribute [local irreducible] separated project names graphNames boundary layer tick reducedTick

theorem run_refines {cap : Nat} {d : Data} {gs : List Edges} (old : (Frontier.run cap d).2 = some gs) :
    ∃ ys, (reducedRun minimal cap d).2 = some ys ∧ ys ⊆ gs := by
  let ordinary (i : Nat) := ((tick cap d.1)^[i]) (initial cap d)
  let smaller (i : Nat) := ((reducedTick minimal cap d.1)^[i]) (initial cap d)
  have sameFrame (i : Nat) : (smaller i).1 = (ordinary i).1 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      simp only [ordinary,smaller,Function.iterate_succ_apply',reducedTick_frame]
      exact tick_same_frame cap d.1 ih
  have relates (i : Nat) (xs : List Edges) (hit : (ordinary i).2 = some xs) :
      ∃ ys, (smaller i).2 = some ys ∧ ys ⊆ xs ∧ ys.length ≤ cap := by
    induction i generalizing xs with
    | zero =>
      have came : (initial cap d).2 = some xs := hit
      unfold initial at came
      obtain ⟨same,small⟩ := limit_some came
      exact ⟨xs,hit,List.Subset.refl _,same ▸ small⟩
    | succ i ih =>
      have atTick : (tick cap d.1 (ordinary i)).2 = some xs := by
        simpa only [ordinary,Function.iterate_succ_apply'] using hit
      obtain ⟨before,prev⟩ := tick_some atTick
      obtain ⟨kept,seen,sub,small⟩ := ih before prev
      have oldState : ordinary i = ((ordinary i).1,some before) := Prod.ext rfl prev
      have newState : smaller i = ((ordinary i).1,some kept) := Prod.ext (sameFrame i) seen
      rw [oldState] at atTick
      obtain ⟨ys,fresh,inside,limited⟩ := reduced_tick_refines small sub atTick
      refine ⟨ys,?_,inside,limited⟩
      have next : (reducedTick minimal cap d.1 (smaller i)).2 = some ys := by rwa [newState]
      simpa only [smaller,Function.iterate_succ_apply'] using next
  obtain ⟨ys,hit,sub,_⟩ := relates d.2.2.length gs old
  exact ⟨ys,hit,sub⟩

end

theorem reduceStore_some {shrink : List Edges → List Edges} {cap : Nat} {s : State} {gs : List Edges}
    (hit : (reduceStore shrink cap s).2 = some gs) :
    ∃ raw, s.2 = some raw ∧ shrink raw = gs := by
  cases old : s.2 with
  | none => simp [reduceStore,old] at hit
  | some raw =>
    have capped : limit cap (shrink raw) = some gs := by simpa [reduceStore,old] using hit
    exact ⟨raw,rfl,(limit_some capped).1⟩

theorem reduced_tick_exact {cap : Nat} {pins : Ports.Ends} {s : State} {old gs : List Edges}
    (prior : s.2 = some old) (scope : Starts pins s.1.1 old)
    (result : (reducedTick minimal cap pins s).2 = some gs) :
    Starts pins (reducedTick minimal cap pins s).1.1 gs ∧
      ((∃ g ∈ gs, Extends pins (reducedTick minimal cap pins s).1.2 g) ↔
        ∃ g ∈ old, Extends pins s.1.2 g) := by
  obtain ⟨raw,mid,eq⟩ := reduceStore_some result
  obtain ⟨stage,valid⟩ := tick_exact prior scope mid
  change Starts pins (tick (2*cap) pins s).1.1 gs ∧
    ((∃ g ∈ gs, Extends pins (tick (2*cap) pins s).1.2 g) ↔ ∃ g ∈ old, Extends pins s.1.2 g)
  rw [← eq]
  exact ⟨⟨fun g used => stage.1 g ((minimal_sublist raw).subset used),stage.2⟩,
    (minimal_exact ..).trans valid⟩

private theorem reduced_remaining (cap : Nat) (d : Data) : (reducedRun minimal cap d).1.2 = [] := by
  have count (i : Nat) :
      (((reducedTick minimal cap d.1)^[i]) (initial cap d)).1.2.length = d.2.2.length - i := by
    induction i with
    | zero => simp [initial]
    | succ i ih =>
      rw [Function.iterate_succ_apply',reducedTick_frame,tick_length,ih]
      omega
  exact List.length_eq_zero_iff.mp (by simpa [reducedRun] using count d.2.2.length)

private theorem reduced_invariant {cap : Nat} {d : Data} (i : Nat) (gs : List Edges)
    (h : (((reducedTick minimal cap d.1)^[i]) (initial cap d)).2 = some gs) :
    let s := ((reducedTick minimal cap d.1)^[i]) (initial cap d)
    Starts d.1 s.1.1 gs ∧
      ((∃ g ∈ gs, Extends d.1 s.1.2 g) ↔ Extends d.1 d.2.2 d.2.1) := by
  induction i generalizing gs with
  | zero => exact ⟨initial_starts h,initial_exact h⟩
  | succ i ih =>
    simp only [Function.iterate_succ_apply'] at h ⊢
    obtain ⟨raw,mid,_⟩ := reduceStore_some h
    obtain ⟨previous,prior⟩ := tick_some mid
    obtain ⟨scope,preserved⟩ := ih _ prior
    obtain ⟨next,eq⟩ := reduced_tick_exact prior scope h
    exact ⟨next,eq.trans preserved⟩

def solve (cap : Nat) (q : Query) : Option Bool := reducedSolve minimal cap q

theorem solve_sound {cap : Nat} {q : Query} {answer : Bool} (hit : solve cap q = some answer) :
    answer = true ↔ Pinned q := by
  let input := snapshot q
  cases step : (reducedRun minimal cap input).2 with
  | none => simp [solve,reducedSolve,← show input = snapshot q from rfl,step] at hit
  | some gs =>
    have out : (!gs.isEmpty) = answer := by
      change ((reducedRun minimal cap input).2.map fun s => !s.isEmpty) = some answer at hit
      rw [step] at hit
      exact Option.some.inj hit
    obtain ⟨scope,eq⟩ := reduced_invariant input.2.2.length gs step
    change (∃ g ∈ gs, Extends input.1 (reducedRun minimal cap input).1.2 g) ↔
      Extends input.1 input.2.2 input.2.1 at eq
    rw [reduced_remaining] at eq
    rw [← out,← extends_exact]
    refine Iff.trans ?_ eq
    constructor
    · intro nonempty
      cases gs with
      | nil => simp at nonempty
      | cons g more =>
        have yes := separated_exact.mp (scope.1 g List.mem_cons_self).2
        exact ⟨g,List.mem_cons_self,[],.done,by simpa using yes⟩
    · rintro ⟨g,used,_⟩
      cases gs with
      | nil => exact (List.not_mem_nil used).elim
      | cons g more => rfl

theorem solve_extends {cap : Nat} {q : Query} {answer : Bool} (prior : Frontier.solve cap q = some answer) :
    solve cap q = some answer := by
  cases previous : (Frontier.run cap (snapshot q)).2 with
  | none => simp [Frontier.solve,previous] at prior
  | some gs =>
    obtain ⟨ys,hit,_⟩ := run_refines previous
    let value := !ys.isEmpty
    have outcome : solve cap q = some value := by simp [solve,reducedSolve,hit,value]
    have equivalent := (solve_sound outcome).trans (Frontier.solve_sound prior).symm
    exact (Bool.eq_iff_iff.mpr equivalent) ▸ outcome

private abbrev U := encUnary
private abbrev N := encNat
private abbrev E := encPair N N
private abbrev G := encList E
private abbrev F := encList G
private abbrev B := encBool

theorem included_poly :
    ComputableInPolyTime (fun p : Edges × Edges => included p.1 p.2) (encPair G G) B :=
  allWithInput (fst G G) (contains (fst (encPair G G) E).snd' (snd (encPair G G) E))

theorem minimal_poly : ComputableInPolyTime minimal F F := by
  let ctx := encPair F G
  let p := fst ctx G
  let a := snd ctx G
  let b := p.snd'
  have lt := bool_and' (included_poly.comp (a.prod b)) (bool_not.comp (included_poly.comp (b.prod a)))
  have smaller := anyWithInput (test := fun (p : List Edges × Edges) a => strictlyBelow a p.2) (fst F G) lt
  exact filterWithInput (test := fun (states : List Edges) b => !(states.any fun a => strictlyBelow a b))
    id' (bool_not.comp smaller)

theorem solve_poly :
    ComputableInPolyTime (fun p : Nat × Query => solve p.1 p.2) (encPair U (encPair encForm E)) (encOption B) :=
  reducedSolve_poly minimal minimal_poly (fun gs => (minimal_sublist gs).subset)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Dominance
