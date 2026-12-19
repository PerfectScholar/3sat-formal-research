import ResidualCNFParityEliminationConditionalHullNative

/-! Feed a denied pair of edge values back as a binary clause. -/
namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.ConditionalHull.Pair

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.AffineAbsorption (State)
open CanonicalResidual.AffineFrameConsequences (hull hull_holds)
open CanonicalResidual.AffineRelativeBasis (holds_append)
open CanonicalResidual.PhaseJoin.AffineClauseVolume (Satisfiable)

set_option maxHeartbeats 2700000
set_option maxRecDepth 9300

abbrev Query := Literal Nat × Literal Nat

def withPair (f : CNF Nat) (q : Query) : CNF Nat := withUnit (withUnit f q.2) q.1

def slice (s : State) (q : Query) : XORSAT.System := s.1 ++ hull (withPair s.2 q)

def rejects (s : State) (q : Query) : Bool := !XORSAT.solve (slice s q)

def ordered (ps : List (Literal Nat)) : List Query :=
  ps.flatMap fun u => (ps.filter fun v => decide (u.1 < v.1)).map (u, ·)

def queries (s : State) : List Query := ordered (phases s)

def deny (q : Query) : Clause Nat := [(q.1.1,!q.1.2),(q.2.1,!q.2.2)]

def emit (s : State) (q : Query) : CNF Nat := if rejects s q then [deny q] else []

def learn (s : State) : CNF Nat := (queries s).flatMap (emit s)

def enrich (s : State) : State := (s.1,learn s ++ s.2)

theorem withPair_exact (f : CNF Nat) (q : Query) (a : Nat → Bool) :
    (withPair f q).eval a = true ↔ a q.1.1 = q.1.2 ∧ a q.2.1 = q.2.2 ∧ f.eval a = true := by
  simp only [withPair,withUnit_exact]

theorem withPair_width {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 2) (q : Query) :
    ∀ r ∈ withPair f q, r.length ≤ 2 :=
  withUnit_width (withUnit_width width q.2) q.1

theorem rejects_exact (s : State) (q : Query) :
    rejects s q = true ↔ ¬ XORSAT.Satisfiable (slice s q) := by
  rw [← XORSAT.solve_eq_true_iff]
  cases checked : XORSAT.solve (slice s q) <;> simp [rejects,checked]

theorem queries_mem {s : State} {u v : Literal Nat} :
    (u,v) ∈ queries s ↔ u.1 ∈ s.2.vars ∧ v.1 ∈ s.2.vars ∧ u.1 < v.1 := by
  simp [queries,ordered,List.mem_flatMap,List.mem_filter,phases_mem]

theorem learn_mem {s : State} {r : Clause Nat} :
    r ∈ learn s ↔ ∃ u v : Literal Nat, (u,v) ∈ queries s ∧ rejects s (u,v) = true ∧ r = deny (u,v) := by
  rw [learn,List.mem_flatMap]
  constructor
  · rintro ⟨⟨u,v⟩,used,emitted⟩
    cases said : rejects s (u,v)
    · simp [emit,said] at emitted
    · exact ⟨u,v,used,said,by simpa [emit,said] using emitted⟩
  · rintro ⟨u,v,used,said,rfl⟩
    exact ⟨(u,v),used,by simp [emit,said]⟩

theorem deny_exact (q : Query) (a : Nat → Bool) :
    (deny q).eval a = true ↔ ¬ (a q.1.1 = q.1.2 ∧ a q.2.1 = q.2.2) := by
  cases p : q.1.2 <;> cases r : q.2.2 <;>
    cases x : a q.1.1 <;> cases y : a q.2.1 <;> simp [deny,Clause.eval_cons,Literal.eval,p,r,x,y]

theorem slice_model {s : State} (width : ∀ r ∈ s.2,r.length ≤ 2) {a : Nat → Bool}
    (fx : s.1.Holds a) (fb : s.2.eval a = true)
    {q : Query} (fit : a q.1.1 = q.1.2 ∧ a q.2.1 = q.2.2) : (slice s q).Holds a :=
  (holds_append _ _ _).mpr ⟨fx,hull_holds (withPair_width width q)
    ((withPair_exact _ _ _).mpr ⟨fit.1,fit.2,fb⟩)⟩

theorem learn_holds {s : State} (width : ∀ r ∈ s.2,r.length ≤ 2) {a : Nat → Bool}
    (fx : s.1.Holds a) (fb : s.2.eval a = true) : (learn s).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  obtain ⟨u,v,_,dead,rfl⟩ := learn_mem.mp used
  exact (deny_exact _ _).mpr (fun fit => (rejects_exact _ _).mp dead ⟨a,slice_model width fx fb fit⟩)

theorem enrich_width {s : State} (width : ∀ r ∈ s.2,r.length ≤ 2) :
    ∀ r ∈ (enrich s).2,r.length ≤ 2 := by
  intro r used
  rcases List.mem_append.mp used with new | old
  · obtain ⟨_,_,_,_,rfl⟩ := learn_mem.mp new
    simp [deny]
  · exact width r old

theorem enrich_exact {s : State} (width : ∀ r ∈ s.2,r.length ≤ 2) (a : Nat → Bool) :
    ((enrich s).1.Holds a ∧ (enrich s).2.eval a = true) ↔ (s.1.Holds a ∧ s.2.eval a = true) := by
  simp only [enrich,CNF.eval_append,Bool.and_eq_true]
  exact ⟨fun ⟨fx,_,fb⟩ => ⟨fx,fb⟩,fun ⟨fx,fb⟩ => ⟨fx,learn_holds width fx fb,fb⟩⟩

theorem enrich_sat {s : State} (width : ∀ r ∈ s.2,r.length ≤ 2) :
    Satisfiable (enrich s) ↔ Satisfiable s :=
  exists_congr (enrich_exact width)

theorem learned_two_denials_force {s : State} {a : Nat → Bool} (fb : (enrich s).2.eval a = true)
    {u : Literal Nat} {v : Nat} (seenU : u.1 ∈ s.2.vars) (seenV : v ∈ s.2.vars)
    (order : u.1 < v) (low : rejects s (u,(v,false)) = true) (high : rejects s (u,(v,true)) = true) :
    a u.1 = !u.2 := by
  have shown (b : Bool) (dead : rejects s (u,(v,b)) = true) :
      (deny (u,(v,b))).eval a = true :=
    (CNF.eval_eq_true_iff ..).mp fb _ (List.mem_append_left _
      (learn_mem.mpr ⟨u,(v,b),queries_mem.mpr ⟨seenU,seenV,order⟩,dead,rfl⟩))
  have bad (agrees : a u.1 = u.2) : False := by
    cases read : a v
    · exact (deny_exact _ _).mp (shown false low) ⟨agrees,read⟩
    · exact (deny_exact _ _).mp (shown true high) ⟨agrees,read⟩
  cases expected : u.2 <;> cases actual : a u.1 <;> simp_all

def settle (k : Nat) (s : State) : Option Bool :=
  let improved := enrich s
  AffineRelativeBasis.solveGiven k improved (hull improved.2)

theorem settle_exact {s : State} (width : ∀ r ∈ s.2,r.length ≤ 2) {k : Nat} {b : Bool}
    (hit : settle k s = some b) : b = true ↔ Satisfiable s :=
  (AffineRelativeBasis.solveGiven_exact (fun _ => hull_holds (enrich_width width)) hit).trans (enrich_sat width)

theorem settle_false_of_conflict {s : State} (k : Nat)
    (bad : ¬ XORSAT.Satisfiable (s.1 ++ hull (enrich s).2)) : settle k s = some false := by
  unfold settle AffineRelativeBasis.solveGiven
  have rejected : XORSAT.solve (s.1 ++ hull (enrich s).2) ≠ true :=
    fun yes => bad ((XORSAT.solve_eq_true_iff _).mp yes)
  exact ite_eq_right rejected

def specialize (k : Nat) (f : ParityCNF) : Option Bool :=
  if shapeCheck f then settle k (Fundamental.prepare f) else none

theorem specialize_exact {f : ParityCNF} {k : Nat} {b : Bool} (hit : specialize k f = some b) :
    b = true ↔ ∃ a, parityEval f a = true := by
  unfold specialize at hit
  split at hit
  · rename_i check
    have shape := (shapeCheck_exact _).mp check
    exact (settle_exact (frame_width shape) hit).trans ((Fundamental.prepare_equiv f).trans (prepare_sat shape))
  · cases hit

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.ConditionalHull.Pair
