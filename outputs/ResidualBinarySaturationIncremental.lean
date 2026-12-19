import ResidualBinarySaturationIncrementalQuery

/-! Keep the exact implication table beside the binary prefix of the
shortening sweep. A successful shortening adds just two arcs. -/
namespace CanonicalResidual.LocalBinary.Incremental

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Rows Oracle vertices conflict)

set_option maxHeartbeats 1050000

abbrev Cached := LocalBinary.State × Oracle

def Scoped (dom : Clause Nat) (f : CNF Nat) : Prop :=
  ∀ r ∈ f, ∀ l ∈ r, l ∈ dom ∧ l.negate ∈ dom

theorem Scoped.subset {dom : Clause Nat} {f g : CNF Nat} (scope : Scoped dom g) (inc : f ⊆ g) :
    Scoped dom f := fun r hr => scope r (inc hr)

theorem Scoped.var {dom : Clause Nat} {f : CNF Nat} (scope : Scoped dom f) (l : Lit)
    (used : l.1 ∈ f.vars) : l ∈ dom := by
  obtain ⟨r,hr,b,h⟩ := CNF.mem_vars.mp used
  obtain ⟨direct,opposite⟩ := scope r hr (l.1,b) h
  obtain ⟨v,c⟩ := l
  cases b <;> cases c <;> first | exact direct | exact opposite

def Good (dom : Clause Nat) (s : Cached) : Prop :=
  Binary s.1.1 ∧ Scoped dom s.1.1 ∧ Scoped dom s.1.2 ∧ Valid s.2 s.1.1

def startCached (dom : Clause Nat) (s : LocalBinary.State) : Cached :=
  let rows := seed dom s.1
  (s,(conflict s.1 rows,rows))

theorem startCached_good {dom : Clause Nat} {s : LocalBinary.State}
    (width : Binary s.1) (base : Scoped dom s.1) (tail : Scoped dom s.2) : Good dom (startCached dom s) := by
  have known := seed_exact base.var
  exact ⟨width,base,tail,known,conflict_from_records width known⟩

def insertCached (dom : Clause Nat) (s : Cached) (r : Clause Nat) : Cached :=
  match tryCached s.2 r with
  | none => ((s.1.1,r::s.1.2),s.2)
  | some short =>
    let base := short :: s.1.1
    let rows := extend dom s.2.2 (links short)
    ((base,s.1.2),(conflict base rows,rows))

private theorem cached_short_result {o : Oracle} {r short : Clause Nat} (yes : tryCached o r = some short) :
    short.Sublist r ∧ short.length = 2 := by
  rcases r with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,tail⟩⟩⟩⟩ <;> try contradiction
  cases first : compatible o [a.negate,b.negate,c] <;>
    cases second : compatible o [a.negate,c.negate,b] <;>
    cases third : compatible o [b.negate,c.negate,a] <;>
    simp [tryCached,first,second,third] at yes <;> subst short <;>
    first
    | exact ⟨List.sublist_append_left [a,b] [c],rfl⟩
    | exact ⟨((List.Sublist.refl [c]).cons b).cons_cons a,rfl⟩
    | exact ⟨(List.Sublist.refl _).cons a,rfl⟩

theorem cached_short_sublist {o : Oracle} {r short : Clause Nat} (yes : tryCached o r = some short) :
    short.Sublist r := (cached_short_result yes).1

theorem cached_short_length {o : Oracle} {r short : Clause Nat} (yes : tryCached o r = some short) :
    short.length = 2 := (cached_short_result yes).2

theorem insertCached_val {dom : Clause Nat} {s : Cached} (good : Good dom s) (r : Clause Nat) :
    (insertCached dom s r).1 = insertRow s.1 r := by
  unfold insertCached insertRow
  rw [tryCached_exact good.1 good.2.2.2]
  cases tryRow s.1.1 r <;> simp

theorem insertCached_shape {dom : Clause Nat} {s : Cached} (shape : Shape dom s.2.2) (r : Clause Nat) :
    Shape dom (insertCached dom s r).2.2 := by
  unfold insertCached
  split
  · exact shape
  · exact extend_shape dom _ _ shape

theorem insertCached_good {dom : Clause Nat} {s : Cached} (good : Good dom s) {r : Clause Nat}
    (scope : ∀ l ∈ r,l ∈ dom ∧ l.negate ∈ dom) : Good dom (insertCached dom s r) := by
  obtain ⟨width,base,tail,known⟩ := good
  cases found : tryCached s.2 r with
  | none =>
    unfold insertCached
    rw [found]
    exact ⟨width,base,
      fun q hq => (List.mem_cons.mp hq).elim (fun eq => eq.symm ▸ scope) (tail q),known⟩
  | some short =>
    have span := cached_short_sublist found
    have oldFound : tryRow s.1.1 r = some short := (tryCached_exact width known r).symm.trans found
    have wide : Binary (short :: s.1.1) := by
      intro q h
      rcases List.mem_cons.mp h with rfl | old
      · exact (tryRow_spec width oldFound).1.le
      · exact width q old
    have space : Scoped dom (short :: s.1.1) := by
      intro c hc l hl
      rcases List.mem_cons.mp hc with rfl | old
      · exact scope l (span.subset hl)
      · exact base c old l hl
    have cache := extend_clause_exact space.var (tryRow_spec width oldFound).1.le known.1
    unfold insertCached
    rw [found]
    exact ⟨wide,space,tail,cache,conflict_from_records wide cache⟩

def sweepCached (dom : Clause Nat) (s : Cached) : Cached :=
  let next := s.1.2.foldl (insertCached dom) ((s.1.1,[]),s.2)
  ((next.1.1,next.1.2.reverse),next.2)

theorem foldCached_good_val {dom : Clause Nat} {s : Cached} (good : Good dom s) {rs : CNF Nat}
    (scope : Scoped dom rs) :
    Good dom (rs.foldl (insertCached dom) s) ∧ (rs.foldl (insertCached dom) s).1 = rs.foldl insertRow s.1 := by
  induction rs generalizing s with
  | nil => exact ⟨good,rfl⟩
  | cons r rs ih =>
    have rest : Scoped dom rs := scope.subset (fun _ => List.mem_cons_of_mem _)
    have track := ih (insertCached_good good (scope r List.mem_cons_self)) rest
    exact ⟨track.1,by simp only [List.foldl_cons,track.2,insertCached_val good r]⟩

theorem sweepCached_good_val {dom : Clause Nat} {s : Cached} (good : Good dom s) :
    Good dom (sweepCached dom s) ∧ (sweepCached dom s).1 = LocalBinary.sweep s.1 := by
  have bare : Good dom ((s.1.1,([] : CNF Nat)),s.2) :=
    ⟨good.1,good.2.1,by simp [Scoped],good.2.2.2⟩
  have step := foldCached_good_val bare good.2.2.1
  obtain ⟨width,base,tail,cache⟩ := step.1
  exact ⟨⟨width,base,fun r hr => tail r (List.mem_reverse.mp hr),cache⟩,
    congrArg (fun st : LocalBinary.State => (st.1,st.2.reverse)) step.2⟩

theorem foldCached_shape {dom : Clause Nat} {s : Cached} (shape : Shape dom s.2.2) (rs : CNF Nat) :
    Shape dom (rs.foldl (insertCached dom) s).2.2 := by
  induction rs generalizing s with
  | nil => exact shape
  | cons r rs ih => exact ih (insertCached_shape shape r)

theorem sweepCached_shape {dom : Clause Nat} {s : Cached} (shape : Shape dom s.2.2) :
    Shape dom (sweepCached dom s).2.2 :=
  foldCached_shape (s := ((s.1.1,[]),s.2)) shape s.1.2

def initial (f : CNF Nat) : Cached := startCached (vertices f) (LocalBinary.start f)

def cache (f : CNF Nat) : Cached :=
  ((sweepCached (vertices f))^[f.length+1]) (initial f)

def saturateCached (f : CNF Nat) : LocalBinary.State := (cache f).1

theorem vertices_scope (f : CNF Nat) : Scoped (vertices f) f := by
  intro r hr l hl
  refine ⟨?_,?_⟩
  · exact (CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable.vertices_mem f l).mpr
      (CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩)
  · exact (CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable.vertices_mem f l.negate).mpr
      (CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩)

theorem initial_good (f : CNF Nat) : Good (vertices f) (initial f) :=
  startCached_good (LocalBinary.start_binary f)
    ((vertices_scope f).subset (fun _ hr => (List.mem_filter.mp hr).1))
    ((vertices_scope f).subset (fun _ hr => (List.mem_filter.mp hr).1))

theorem cache_exact (f : CNF Nat) :
    Good (vertices f) (cache f) ∧ saturateCached f = LocalBinary.saturate f := by
  have step (n : Nat) : let s := (sweepCached (vertices f))^[n] (initial f)
      Good (vertices f) s ∧ s.1 = (LocalBinary.sweep^[n]) (LocalBinary.start f) := by
    induction n with
    | zero => exact ⟨initial_good f,rfl⟩
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      exact ⟨(sweepCached_good_val ih.1).1,(sweepCached_good_val ih.1).2.trans (congrArg LocalBinary.sweep ih.2)⟩
  exact step (f.length+1)

def rejects (f : CNF Nat) : Bool := (cache f).2.1

theorem rejects_eq (f : CNF Nat) : rejects f = !(TwoSAT.solve (LocalBinary.saturate f).1) := by
  have good := (cache_exact f).1
  have cached : rejects f = true ↔ ¬ (LocalBinary.saturate f).1.Satisfiable := by
    rw [← (cache_exact f).2]
    exact good.2.2.2.2
  have width := (LocalBinary.saturate_preserves f (fun _ => false)).1
  have exact := (TwoSAT.solve_eq_true_iff _).trans (and_iff_right width)
  apply Bool.eq_iff_iff.mpr
  simpa [Bool.not_eq_true',Bool.eq_false_iff,exact] using cached

#print axioms cache_exact
#print axioms rejects_eq

end CanonicalResidual.LocalBinary.Incremental
