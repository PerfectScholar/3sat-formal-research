import ResidualCNFParityEliminationIncidentContractionNative

/-! Learn a unit when the cycle board contradicts the binary hull of its opposite slice. -/
namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.ConditionalHull

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.AffineAbsorption (State)
open CanonicalResidual.AffineFrameConsequences (hull hull_holds)
open CanonicalResidual.AffineRelativeBasis (holds_append)
open CanonicalResidual.PhaseJoin.AffineClauseVolume (Satisfiable)

set_option maxHeartbeats 2250000
set_option maxRecDepth 9000

def withUnit (f : CNF Nat) (u : Literal Nat) : CNF Nat := [u] :: f

def slice (s : State) (u : Literal Nat) : XORSAT.System := s.1 ++ hull (withUnit s.2 u)

def rejects (s : State) (u : Literal Nat) : Bool := !XORSAT.solve (slice s u)

def phases (s : State) : List (Literal Nat) := s.2.distinctVars.flatMap fun v => [(v,false),(v,true)]

def emit (s : State) (u : Literal Nat) : CNF Nat :=
  if rejects s u then [[(u.1,!u.2)]] else []

def learn (s : State) : CNF Nat := (phases s).flatMap (emit s)

def enrich (s : State) : State := (s.1,learn s ++ s.2)

theorem withUnit_exact (f : CNF Nat) (u : Literal Nat) (a : Nat → Bool) :
    (withUnit f u).eval a = true ↔ a u.1 = u.2 ∧ f.eval a = true := by
  simp [withUnit,CNF.eval_cons,Clause.eval_cons,Literal.eval]

theorem withUnit_width {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 2) (u : Literal Nat) :
    ∀ r ∈ withUnit f u, r.length ≤ 2 := by
  intro r used
  rcases List.mem_cons.mp used with rfl | original
  · simp
  · exact width r original

theorem rejects_exact (s : State) (u : Literal Nat) :
    rejects s u = true ↔ ¬ XORSAT.Satisfiable (slice s u) := by
  rw [← XORSAT.solve_eq_true_iff]
  cases checked : XORSAT.solve (slice s u) <;> simp [rejects,checked]

theorem slice_model {s : State} (width : ∀ r ∈ s.2, r.length ≤ 2) {a : Nat → Bool}
    (fx : s.1.Holds a) (fb : s.2.eval a = true) {u : Literal Nat} (fit : a u.1 = u.2) :
    (slice s u).Holds a :=
  (holds_append _ _ _).mpr ⟨fx,hull_holds (withUnit_width width u) ((withUnit_exact s.2 u a).mpr ⟨fit,fb⟩)⟩

theorem rejected_value {s : State} (width : ∀ r ∈ s.2, r.length ≤ 2)
    {a : Nat → Bool} (fx : s.1.Holds a) (fb : s.2.eval a = true)
    {u : Literal Nat} (dead : rejects s u = true) : a u.1 = !u.2 := by
  have forbidden (fit : a u.1 = u.2) : False :=
    (rejects_exact s u).mp dead ⟨a,slice_model width fx fb fit⟩
  cases bit : u.2 <;> cases value : a u.1 <;> simp_all

theorem phases_mem {s : State} {u : Literal Nat} : u ∈ phases s ↔ u.1 ∈ s.2.vars := by
  obtain ⟨v,b⟩ := u
  cases b <;> simp [phases,List.mem_flatMap,CNF.mem_distinctVars,eq_comm]

theorem learn_mem {s : State} {r : Clause Nat} :
    r ∈ learn s ↔ ∃ u : Literal Nat, u.1 ∈ s.2.vars ∧ rejects s u = true ∧ r = [(u.1,!u.2)] := by
  rw [learn,List.mem_flatMap]
  constructor
  · rintro ⟨u,used,emitted⟩
    cases dead : rejects s u
    · simp [emit,dead] at emitted
    · exact ⟨u,phases_mem.mp used,dead,by simpa [emit,dead] using emitted⟩
  · rintro ⟨u,used,dead,rfl⟩
    exact ⟨u,phases_mem.mpr used,by simp [emit,dead]⟩

theorem enrich_width {s : State} (width : ∀ r ∈ s.2, r.length ≤ 2) :
    ∀ r ∈ (enrich s).2, r.length ≤ 2 := by
  intro r used
  rcases List.mem_append.mp used with new | old
  · obtain ⟨_,_,_,rfl⟩ := learn_mem.mp new
    simp
  · exact width r old

theorem learn_holds {s : State} (width : ∀ r ∈ s.2, r.length ≤ 2) {a : Nat → Bool}
    (fx : s.1.Holds a) (fb : s.2.eval a = true) : (learn s).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  obtain ⟨u,_,dead,rfl⟩ := learn_mem.mp used
  simp [Clause.eval_cons,Literal.eval,rejected_value width fx fb dead]

theorem enrich_exact {s : State} (width : ∀ r ∈ s.2, r.length ≤ 2) (a : Nat → Bool) :
    ((enrich s).1.Holds a ∧ (enrich s).2.eval a = true) ↔
      (s.1.Holds a ∧ s.2.eval a = true) := by
  simp only [enrich,CNF.eval_append,Bool.and_eq_true]
  exact ⟨fun ⟨fx,_,fb⟩ => ⟨fx,fb⟩,fun ⟨fx,fb⟩ => ⟨fx,learn_holds width fx fb,fb⟩⟩

theorem enrich_sat {s : State} (width : ∀ r ∈ s.2, r.length ≤ 2) :
    Satisfiable (enrich s) ↔ Satisfiable s :=
  exists_congr (enrich_exact width)

theorem enrich_fixed_of_live {s : State}
    (live : ∀ u : Literal Nat, u.1 ∈ s.2.vars → XORSAT.Satisfiable (slice s u)) :
    enrich s = s := by
  have empty : learn s = [] := List.eq_nil_iff_forall_not_mem.mpr fun r used => by
    obtain ⟨u,seen,rejected,_⟩ := learn_mem.mp used
    exact (rejects_exact s u).mp rejected (live u seen)
  simp [enrich,empty]

def settle (k : Nat) (s : State) : Option Bool :=
  let improved := enrich s
  AffineRelativeBasis.solveGiven k improved (hull improved.2)

theorem settle_exact {s : State} (width : ∀ r ∈ s.2, r.length ≤ 2) {k : Nat} {b : Bool}
    (hit : settle k s = some b) : b = true ↔ Satisfiable s :=
  (AffineRelativeBasis.solveGiven_exact (fun _ => hull_holds (enrich_width width)) hit).trans (enrich_sat width)

def specialize (k : Nat) (f : ParityCNF) : Option Bool :=
  if shapeCheck f then settle k (Fundamental.prepare f) else none

theorem specialize_exact {f : ParityCNF} {k : Nat} {b : Bool} (hit : specialize k f = some b) :
    b = true ↔ ∃ a, parityEval f a = true := by
  unfold specialize at hit
  split at hit
  · rename_i check
    have shape := (shapeCheck_exact f).mp check
    exact (settle_exact (frame_width shape) hit).trans ((Fundamental.prepare_equiv f).trans (prepare_sat shape))
  · cases hit

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.ConditionalHull
