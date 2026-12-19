import ResidualAffineDenialOrbitPairProjection

/-! Feed certified two-bit denials back into later conditional queries.
Remaining jobs are a sublist of one fixed catalogue. Each productive pass
removes jobs and never asks the same successful query again. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairClosure.Projection.FeedbackLoop

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open PeriodQuotient (Good)

set_option maxHeartbeats 5200000
set_option maxRecDepth 24000

abbrev Job := Scope × (Bool × Bool)
abbrev Program := Feedback.Input × List Job
abbrev LoopState := Bool × List Job

def catalogue (p : Feedback.Input) : List Job :=
  (scopes p).flatMap fun s => choices.map (Prod.mk s)

def row (j : Job) : Clause Nat := clause j.1 j.2

def table (j : Job) : Table :=
  ([⟨[j.1.1],false⟩,⟨[j.1.2],false⟩],[[j.2.1,j.2.2]])

theorem table_good (j : Job) : Good (table j) := by
  simp [Good,table]

theorem table_matches (j : Job) (a : Assignment) :
    signature (table j).1 a ∉ (table j).2 ↔ (row j).eval a = true := by
  have denied : signature (table j).1 a ∈ (table j).2 ↔ (row j).eval a = false := by
    rw [row,clause_false]
    simp [table,signature,reading]
  cases h : (row j).eval a <;> simp_all

def known (program : Program) (todo : List Job) : List Job :=
  program.2.filter fun j => !todo.contains j

theorem mem_known {program : Program} {todo : List Job} {j : Job} :
    j ∈ known program todo ↔ j ∈ program.2 ∧ j ∉ todo := by
  simp [known]

def binary (program : Program) (todo : List Job) : CNF Nat :=
  (known program todo).map row

def enriched (program : Program) (todo : List Job) : Feedback.Input :=
  (program.1.1,program.1.2 ++ (known program todo).map table)

def Certified (program : Program) (todo : List Job) : Prop :=
  ∀ a, Feedback.Models (Feedback.origin program.1) a → (binary program todo).eval a = true

theorem enriched_good {program : Program} (good : ∀ t ∈ program.1.2, Good t) (todo : List Job) :
    ∀ t ∈ (enriched program todo).2, Good t := by
  intro t used
  rcases List.mem_append.mp used with orig | added
  · exact good t orig
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp added
    exact table_good j

theorem enriched_exact {program : Program} {todo : List Job} (cert : Certified program todo) (a : Assignment) :
    Feedback.Models (Feedback.origin (enriched program todo)) a ↔ Feedback.Models (Feedback.origin program.1) a := by
  constructor
  · intro model
    exact ⟨model.1,fun t ht => model.2 t (List.mem_append_left _ ht)⟩
  · intro model
    refine ⟨model.1,?_⟩
    intro t ht
    rcases List.mem_append.mp ht with old | new
    · exact model.2 _ old
    · obtain ⟨j,used,rfl⟩ := List.mem_map.mp new
      exact (table_matches j a).mpr
        ((CNF.eval_eq_true_iff ..).mp (cert a model) _ (List.mem_map_of_mem used))

theorem binary_width (program : Program) (todo : List Job) : ∀ c ∈ binary program todo, c.length ≤ 2 := by
  intro c used
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp used
  exact le_rfl

theorem dead_sound {program : Program} {todo : List Job} (cert : Certified program todo)
    (hit : dead (binary program todo) = true) : ¬ Survives program.1 := by
  rintro ⟨a,fit,clear⟩
  exact (dead_exact (binary_width program todo)).mp hit ⟨a,cert a ⟨fit,clear⟩⟩

def tested (program : Program) (todo : List Job) : List Job :=
  let p := enriched program todo
  todo.filter fun j => !probe p j.1 j.2

theorem tested_sublist (program : Program) (todo : List Job) : (tested program todo).Sublist todo :=
  List.filter_sublist

theorem tested_certified {program : Program} (good : ∀ t ∈ program.1.2, Good t)
    {todo : List Job} (cert : Certified program todo) : Certified program (tested program todo) := by
  intro a model
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c used
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp used
  obtain ⟨seen,removed⟩ := mem_known.mp hj
  by_cases old : j ∈ todo
  · have test : probe (enriched program todo) j.1 j.2 = true := by
      by_contra unproved
      have no := Bool.eq_false_iff.mpr unproved
      exact removed (List.mem_filter.mpr ⟨old,by simp [no]⟩)
    have on := (enriched_exact cert a).mpr model
    exact (CNF.eval_eq_true_iff ..).mp
      (batch_sound (enriched_good good todo) j.1 on) _ (emitted test)
  · exact (CNF.eval_eq_true_iff ..).mp (cert a model) _ (List.mem_map_of_mem (mem_known.mpr ⟨seen,old⟩))

def blocks (program : Program) (todo : List Job) : Bool :=
  if dead (binary program todo) then true else PairClosure.refutes (enriched program todo)

private theorem blocks_sound {program : Program} {todo : List Job}
    (good : ∀ t ∈ program.1.2, Good t) (cert : Certified program todo) (hit : blocks program todo = true) :
    ¬ Survives program.1 := by
  unfold blocks at hit
  split at hit
  · rename_i dead
    exact dead_sound cert dead
  · rintro ⟨a,fit,clear⟩
    have on := (enriched_exact cert a).mpr ⟨fit,clear⟩
    obtain ⟨t,ht,bad⟩ := refutes_sound (p := enriched program todo) (enriched_good good todo) hit on.1
    exact on.2 t ht bad

def tick (program : Program) (s : LoopState) : LoopState :=
  if s.1 then s else
    if blocks program s.2 then (true,s.2) else
      let next := tested program s.2
      if next.length < s.2.length then (false,next) else (true,s.2)

theorem tick_sublist (program : Program) (s : LoopState) : (tick program s).2.Sublist s.2 := by
  unfold tick
  split
  · exact List.Sublist.refl _
  · split
    · exact List.Sublist.refl _
    · dsimp only []
      split
      · exact tested_sublist ..
      · exact List.Sublist.refl _

theorem tick_certified {program : Program} (good : ∀ t ∈ program.1.2, Good t)
    {s : LoopState} (cert : Certified program s.2) : Certified program (tick program s).2 := by
  unfold tick
  split
  · exact cert
  · split
    · exact cert
    · dsimp only []
      split
      · exact tested_certified good cert
      · exact cert

def close (program : Program) (todo : List Job) : LoopState :=
  (tick program)^[todo.length+1] (false,todo)

theorem close_certified {program : Program} {todo : List Job}
    (good : ∀ t ∈ program.1.2, Good t) (cert : Certified program todo) :
    Certified program (close program todo).2 := by
  have loop (n : Nat) : Certified program (((tick program)^[n] (false,todo)).2) := by
    induction n with
    | zero => exact cert
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact tick_certified good ih
  exact loop _

def Stable (program : Program) (s : LoopState) : Prop :=
  s.1 = true ∧ (blocks program s.2 = true ∨
    ∀ j ∈ s.2, probe (enriched program s.2) j.1 j.2 = false)

private theorem stable_after (program : Program) (fuel : Nat) {todo : List Job} (enough : todo.length < fuel) :
    Stable program ((tick program)^[fuel] (false,todo)) := by
  induction fuel generalizing todo with
  | zero => omega
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    let stop : LoopState := (true,todo)
    have fixed : tick program stop = stop := by rfl
    by_cases closed : blocks program todo = true
    · have eq : tick program (false,todo) = stop := by simp [tick,closed,stop]
      rw [eq,Function.iterate_fixed fixed]
      exact ⟨rfl,Or.inl closed⟩
    · by_cases smaller : (tested program todo).length < todo.length
      · have eq : tick program (false,todo) = (false,tested program todo) := by simp [tick,closed,smaller]
        rw [eq]
        exact ih (by omega)
      · have eq : tick program (false,todo) = stop := by simp [tick,closed,smaller,stop]
        rw [eq,Function.iterate_fixed fixed]
        refine ⟨rfl,Or.inr fun j hj => ?_⟩
        apply Bool.eq_false_iff.mpr
        intro hit
        change probe (enriched program todo) j.1 j.2 = true at hit
        exact smaller (List.length_filter_lt_length_iff_exists.mpr ⟨j,hj,by simp [hit]⟩)

theorem close_stable (program : Program) (todo : List Job) : Stable program (close program todo) :=
  stable_after program _ (Nat.lt_succ_self _)

def program (p : Feedback.Input) : Program := (p,catalogue p)

def initial (code : Program) (rows : CNF Nat) : List Job :=
  code.2.filter fun j => !(rows.contains (row j))

theorem initial_certified {p : Feedback.Input} {rows : CNF Nat}
    (fits : ∀ a, Feedback.Models (Feedback.origin p) a → rows.eval a = true) :
    Certified (program p) (initial (program p) rows) := by
  intro a model
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c hc
  obtain ⟨j,used,rfl⟩ := List.mem_map.mp hc
  obtain ⟨seen,absent⟩ := mem_known.mp used
  have mem : row j ∈ rows := by
    by_contra missing
    exact absent (List.mem_filter.mpr ⟨seen,by simp [missing]⟩)
  exact (CNF.eval_eq_true_iff ..).mp (fits a model) _ mem

def refineWith (code : Program) (rows : CNF Nat) : Bool :=
  let todo := (close code (initial code rows)).2
  blocks code todo

def finish (p : Feedback.Input) (s : Projection.State) : Bool :=
  if s.1 then true else if s.2.isEmpty then false else refineWith (program p) s.2

def rejects (p : Feedback.Input) : Bool := finish p (scan p)

theorem refineWith_sound {p : Feedback.Input} (good : ∀ t ∈ p.2, Good t) {rows : CNF Nat}
    (fits : ∀ a, Feedback.Models (Feedback.origin p) a → rows.eval a = true)
    (hit : refineWith (program p) rows = true) : ¬ Survives p := by
  let code := program p
  let todo := (close code (initial code rows)).2
  have cert : Certified code todo := close_certified good (initial_certified fits)
  exact blocks_sound good cert hit

theorem retains_projection {p : Feedback.Input} (prior : Projection.rejects p = true) : rejects p = true := by
  change (scan p).1 = true at prior
  simp [rejects,finish,prior]

theorem rejects_sound {p : Feedback.Input} (good : ∀ t ∈ p.2, Good t) (hit : rejects p = true) :
    ¬ Survives p := by
  by_cases stop : (scan p).1 = true
  · exact Projection.rejects_sound good stop
  · have rows : (scan p).2 = learned p := scan_open_rows (Bool.eq_false_iff.mpr stop)
    have next : refineWith (program p) (learned p) = true := by
      unfold rejects finish at hit
      rw [ite_eq_right stop,rows] at hit
      split at hit
      · cases hit
      · exact hit
    exact refineWith_sound good (fun _ a => learned_sound good a) next

#print axioms table_matches
#print axioms tested_certified
#print axioms close_certified
#print axioms close_stable
#print axioms retains_projection
#print axioms rejects_sound

end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairClosure.Projection.FeedbackLoop
