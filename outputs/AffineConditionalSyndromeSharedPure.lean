import AffineConditionalSyndromeSharedTernary
import CslibFrontier.Computability.Complexity.Problems.TwoSAT.PolyTime

/-! Fixing just the denied names turns pure left sides into a binary safety check. -/
namespace BooleanWitnessAlgebra.Conditional.Syndrome.SharedPure

open Cslib.Logic.PL Cslib.Complexity SharedChoice

def heads (gs : Groups) : Clause Nat := (panel gs false).flatten

def literals (gs : Groups) : Clause Nat := (independent gs).flatten

def PureHeads (gs : Groups) : Prop :=
  ∀ h ∈ heads gs, ∀ l ∈ literals gs, h.1 = l.1 → h.2 = l.2

def pureTest (gs : Groups) : Bool :=
  (heads gs).all fun h => (literals gs).all fun l => (h.1 != l.1) || (h.2 == l.2)

theorem pureTest_exact (gs : Groups) : pureTest gs = true ↔ PureHeads gs := by
  simp only [pureTest,PureHeads,List.all_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq]
  constructor
  · intro h l hl k hk same
    exact (h l hl k hk).resolve_left (by simp [same])
  · intro h l hl k hk
    by_cases same : l.1 = k.1
    · exact Or.inr (h l hl k hk same)
    · exact Or.inl same

def pinned (pins : Clause Nat) (v : Nat) : Bool := pins.any fun l => l.1 == v

def capture (pins : Clause Nat) (left : Clause Nat) : Bool :=
  left.all fun l => pinned pins l.1

def kept (gs : Groups) (pins : Clause Nat) : CNF Nat :=
  (gs.filter fun g => capture pins g.1).map Prod.snd

def query (gs : Groups) (l r : Clause Nat) : CNF Nat :=
  kept gs (l++r) ++ deny l ++ deny r

def queries (gs : Groups) : List (CNF Nat) :=
  (panel gs false).flatMap fun l => (panel gs true).map (query gs l)

private theorem head_mem {gs : Groups} {g : Group} (hg : g ∈ gs) {l : Literal Nat} (hl : l ∈ g.1) :
    l ∈ heads gs :=
  List.mem_flatten.mpr ⟨g.1,List.mem_map.mpr ⟨g,hg,rfl⟩,hl⟩

private theorem left_mem {gs : Groups} {g : Group} (hg : g ∈ gs) {l : Literal Nat} (hl : l ∈ g.1) :
    l ∈ literals gs :=
  List.mem_flatten.mpr ⟨g.1++g.2,List.mem_map.mpr ⟨g,hg,rfl⟩,List.mem_append_left _ hl⟩

private theorem right_mem {gs : Groups} {g : Group} (hg : g ∈ gs) {l : Literal Nat} (hl : l ∈ g.2) :
    l ∈ literals gs :=
  List.mem_flatten.mpr ⟨g.1++g.2,List.mem_map.mpr ⟨g,hg,rfl⟩,List.mem_append_right _ hl⟩

private theorem pins_mem {gs : Groups} {l r : Clause Nat}
    (hl : l ∈ panel gs false) (hr : r ∈ panel gs true) {k : Literal Nat} (hk : k ∈ l++r) :
    k ∈ literals gs := by
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hl
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
  rcases List.mem_append.mp hk with left | right
  · exact left_mem hg left
  · exact right_mem hq right

private theorem pinned_exact (pins : Clause Nat) (v : Nat) :
    pinned pins v = true ↔ ∃ l ∈ pins, l.1 = v := by
  simp [pinned,List.any_eq_true]

private def normalized (gs : Groups) (pins : Clause Nat) (a : Nat → Bool) (v : Nat) : Bool :=
  if pinned pins v then a v else ((heads gs).find? fun h => h.1 == v).elim (a v) Prod.snd

private theorem normalized_head {gs : Groups} {pins : Clause Nat} {a : Nat → Bool}
    (pure : PureHeads gs) {g : Group} (hg : g ∈ gs) {l : Literal Nat} (hl : l ∈ g.1)
    (unfixed : pinned pins l.1 = false) : Literal.eval (normalized gs pins a) l = true := by
  have inLeft := head_mem hg hl
  cases found : (heads gs).find? (fun h => h.1 == l.1) with
  | none =>
    have missing := List.find?_eq_none.mp found l inLeft
    simp at missing
  | some h =>
    have name : h.1 = l.1 := beq_iff_eq.mp (List.find?_some (p := fun q : Literal Nat => q.1 == l.1) found)
    have sign := pure h (List.mem_of_find?_eq_some found) l (left_mem hg hl) name
    simp [Literal.eval,normalized,unfixed,found,sign]

private theorem normalized_right {gs : Groups} {pins : Clause Nat} {a : Nat → Bool}
    (pure : PureHeads gs) {l : Literal Nat} (lit : l ∈ literals gs) (on : Literal.eval a l = true) :
    Literal.eval (normalized gs pins a) l = true := by
  cases fixed : pinned pins l.1
  · cases found : (heads gs).find? (fun h => h.1 == l.1) with
    | none => simpa [Literal.eval,normalized,fixed,found] using on
    | some h =>
      have name : h.1 = l.1 := beq_iff_eq.mp (List.find?_some (p := fun q : Literal Nat => q.1 == l.1) found)
      have sign := pure h (List.mem_of_find?_eq_some found) l lit name
      simp [Literal.eval,normalized,fixed,found,sign]
  · simpa [Literal.eval,normalized,fixed] using on

private theorem denial_iff (r : Clause Nat) (a : Nat → Bool) :
    (deny r).eval a = true ↔ ∀ l ∈ r, Literal.eval a l = false := by
  simp only [deny,CNF.eval_eq_true_iff,List.forall_mem_map,Clause.eval_cons,Clause.eval_nil,
    Bool.or_false,Literal.eval]
  refine forall_congr' (fun l => imp_congr_right (fun _ => ?_))
  cases a l.1 <;> cases l.2 <;> decide

private theorem retained_iff (gs : Groups) (pins : Clause Nat) (a : Nat → Bool) :
    (kept gs pins).eval a = true ↔
      ∀ g ∈ gs, capture pins g.1 = true → g.2.eval a = true := by
  simp only [kept,CNF.eval_eq_true_iff,List.forall_mem_map,List.mem_filter,and_imp]

theorem query_exact {gs : Groups} (pure : PureHeads gs) {l r : Clause Nat}
    (hl : l ∈ panel gs false) (hr : r ∈ panel gs true) :
    (query gs l r).Satisfiable ↔ (countercheck (independent gs) l r).Satisfiable := by
  let pins := l++r
  constructor
  · rintro ⟨a,check⟩
    simp only [query,CNF.eval_append,Bool.and_eq_true] at check
    let b := normalized gs pins a
    have keepPins (k : Literal Nat) (hk : k ∈ pins) : b k.1 = a k.1 := by
      have fixed := (pinned_exact pins k.1).mpr ⟨k,hk,rfl⟩
      simp [b,normalized,fixed]
    have all (g : Group) (hg : g ∈ gs) : ∃ mode, (row g mode).eval b = true := by
      cases held : capture pins g.1 with
      | false =>
        have absent : ∃ k ∈ g.1, pinned pins k.1 = false := by
          by_contra no
          have holds : capture pins g.1 = true := List.all_eq_true.mpr (fun k hk => by
            cases v : pinned pins k.1
            · exact (no ⟨k,hk,v⟩).elim
            · rfl)
          exact Bool.false_ne_true (held.symm.trans holds)
        obtain ⟨k,hk,free⟩ := absent
        exact ⟨false,(Clause.eval_eq_true_iff ..).mpr ⟨k,hk,by
          simpa only [Literal.eval,beq_iff_eq] using normalized_head (a := a) pure hg hk free⟩⟩
      | true =>
        have right := (retained_iff gs pins a).mp check.1.1 g hg held
        obtain ⟨k,hk,on⟩ := (Clause.eval_eq_true_iff ..).mp right
        have literalOn : Literal.eval a k = true := by simpa only [Literal.eval,beq_iff_eq] using on
        exact ⟨true,(Clause.eval_eq_true_iff ..).mpr ⟨k,hk,by
          simpa only [Literal.eval,beq_iff_eq] using normalized_right pure (right_mem hg hk) literalOn⟩⟩
    refine ⟨b,?_⟩
    simp only [countercheck,CNF.eval_append,Bool.and_eq_true]
    refine ⟨⟨(independent_exact ..).mpr all,(denial_iff ..).mpr (fun k hk => ?_)⟩,
      (denial_iff ..).mpr (fun k hk => ?_)⟩
    · simpa only [Literal.eval,keepPins k (List.mem_append_left _ hk)] using
        (denial_iff ..).mp check.1.2 k hk
    · simpa only [Literal.eval,keepPins k (List.mem_append_right _ hk)] using
        (denial_iff ..).mp check.2 k hk
  · rintro ⟨a,check⟩
    simp only [countercheck,CNF.eval_append,Bool.and_eq_true] at check
    refine ⟨a,?_⟩
    simp only [query,CNF.eval_append,Bool.and_eq_true]
    refine ⟨⟨(retained_iff gs pins a).mpr (fun g hg held => ?_),check.1.2⟩,check.2⟩
    have leftOff : ∀ k ∈ g.1, Literal.eval a k = false := by
      intro k hk
      obtain ⟨p,hp,name⟩ := (pinned_exact pins k.1).mp (List.all_eq_true.mp held k hk)
      have sign := pure k (head_mem hg hk) p (pins_mem hl hr hp) name.symm
      have off : Literal.eval a p = false := (List.mem_append.mp hp).elim
        ((denial_iff ..).mp check.1.2 p) ((denial_iff ..).mp check.2 p)
      simpa only [Literal.eval,name,sign] using off
    obtain ⟨mode,on⟩ := (independent_exact ..).mp check.1.1 g hg
    cases mode
    · obtain ⟨k,hk,hit⟩ := (Clause.eval_eq_true_iff ..).mp on
      have literalOn : Literal.eval a k = true := by simpa only [Literal.eval,beq_iff_eq] using hit
      exact (Bool.false_ne_true ((leftOff k hk).symm.trans literalOn)).elim
    · exact on

theorem queries_exact {gs : Groups} (pure : PureHeads gs) :
    ¬ Safe gs ↔ ∃ f ∈ queries gs, f.Satisfiable := by
  rw [counterchecks_exact]
  constructor
  · rintro ⟨f,hf,sat⟩
    obtain ⟨l,hl,use⟩ := List.mem_flatMap.mp hf
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp use
    exact ⟨query gs l r,List.mem_flatMap.mpr ⟨l,hl,List.mem_map_of_mem hr⟩,
      (query_exact pure hl hr).mpr sat⟩
  · rintro ⟨f,hf,sat⟩
    obtain ⟨l,hl,use⟩ := List.mem_flatMap.mp hf
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp use
    exact ⟨countercheck (independent gs) l r,List.mem_flatMap.mpr ⟨l,hl,List.mem_map_of_mem hr⟩,
      (query_exact pure hl hr).mp sat⟩

theorem queries_length (gs : Groups) : (queries gs).length = gs.length^2 := by
  simp [queries,panel,List.length_flatMap,Function.comp_def,List.map_const',List.sum_replicate,pow_two]

theorem query_length (gs : Groups) (l r : Clause Nat) :
    (query gs l r).length = ((gs.filter fun g => capture (l++r) g.1).length+l.length)+r.length := by
  simp only [query,kept,deny,List.length_append,List.length_map]

theorem query_width {gs : Groups} (thin : ∀ g ∈ gs, g.2.length ≤ 2) (l r : Clause Nat) :
    ∀ c ∈ query gs l r, c.length ≤ 2 := by
  intro c hc
  simp only [query,List.mem_append] at hc
  rcases hc with (body | dl) | dr
  · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp body
    exact thin g (List.mem_filter.mp hg).1
  · obtain ⟨k,_,rfl⟩ := List.mem_map.mp dl
    simp
  · obtain ⟨k,_,rfl⟩ := List.mem_map.mp dr
    simp

def thinTest (gs : Groups) : Bool := gs.all fun g => decide (g.2.length ≤ 2)

theorem thinTest_exact (gs : Groups) : thinTest gs = true ↔ ∀ g ∈ gs, g.2.length ≤ 2 := by
  simp [thinTest,List.all_eq_true]

def decideSafety (gs : Groups) : Option Bool :=
  if pureTest gs && thinTest gs then some (!(queries gs).any TwoSAT.solve) else none

theorem decideSafety_exact {gs : Groups} {b : Bool} (out : decideSafety gs = some b) :
    b = true ↔ Safe gs := by
  cases ok : pureTest gs && thinTest gs
  · simp [decideSafety,ok] at out
  · have tests := Bool.and_eq_true_iff.mp ok
    have pure := (pureTest_exact gs).mp tests.1
    have thin := (thinTest_exact gs).mp tests.2
    have ans : (!(queries gs).any TwoSAT.solve) = b := by simpa [decideSafety,ok] using out
    have sat : (queries gs).any TwoSAT.solve = true ↔ ¬ Safe gs := by
      rw [queries_exact pure,List.any_eq_true]
      refine exists_congr (fun f => and_congr_right (fun mem => ?_))
      obtain ⟨l,_,use⟩ := List.mem_flatMap.mp mem
      obtain ⟨r,_,rfl⟩ := List.mem_map.mp use
      rw [TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT]
      exact and_iff_right (query_width thin l r)
    rw [← ans,Bool.not_eq_true',← Bool.not_eq_true,sat]
    exact not_not

theorem decideSafety_domain (gs : Groups) :
    (∃ b, decideSafety gs = some b) ↔ PureHeads gs ∧ ∀ g ∈ gs, g.2.length ≤ 2 := by
  rw [← pureTest_exact,← thinTest_exact,← Bool.and_eq_true_iff]
  cases h : pureTest gs && thinTest gs
  · constructor
    · rintro ⟨b,answer⟩
      simp [decideSafety,h] at answer
    · intro impossible
      exact (Bool.false_ne_true impossible).elim
  · exact ⟨fun _ => rfl,fun _ => ⟨!(queries gs).any TwoSAT.solve,by simp only [decideSafety,h,ite_true]⟩⟩

theorem ternaryFamily_declined (f : CNF Nat) : decideSafety (SharedTernary.challenge f) = none := by
  let base := SharedTernary.initial f
  let g : Group := ([(SharedTernary.on base,true)],[(base,true)])
  let k : Group := ([(SharedTernary.alt base,false)],[(SharedTernary.on base,false)])
  have inLeft : g ∈ SharedTernary.challenge f :=
    List.mem_append_left _ (by simp [g,base,SharedTernary.anchors])
  have inRight : k ∈ SharedTernary.challenge f :=
    List.mem_append_left _ (by simp [k,base,SharedTernary.anchors])
  have fails : pureTest (SharedTernary.challenge f) = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    have pure := (pureTest_exact _).mp yes
    have sign : true = false := pure (SharedTernary.on base,true) (head_mem inLeft (by simp [g]))
      (SharedTernary.on base,false) (right_mem inRight (by simp [k])) rfl
    cases sign
  simp [decideSafety,fails]

end BooleanWitnessAlgebra.Conditional.Syndrome.SharedPure
