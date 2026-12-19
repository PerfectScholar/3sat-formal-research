import ResidualGuardedParityDelayedSyndromeLearning

/-! A unary assumption lets several locally inferred affine rows compose before discharge. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Conditional

open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineClauseLearning (pin)
open Cslib.Logic.PL Cslib.Complexity

def phases (G : Equations) (fs : Body) : Equations :=
  (XORSAT.labels (Learning.vocabulary G fs)).flatMap fun v => AffineWidthTwo.alternatives [v]

theorem pin_in_phases {G : Equations} {fs : Body} {v : Nat} (seen : v ∈ XORSAT.labels G) (b : Bool) :
    pin (v,b) ∈ phases G fs := by
  obtain ⟨r,hr,used⟩ := XORSAT.mem_labels.mp seen
  have present : v ∈ XORSAT.labels (Learning.vocabulary G fs) :=
    XORSAT.mem_labels.mpr ⟨r,List.mem_append_left _ hr,used⟩
  apply List.mem_flatMap.mpr
  exact ⟨v,present,by cases b <;> simp [pin,AffineWidthTwo.alternatives]⟩

theorem phase_unary {G : Equations} {fs : Body} {e : Eqn} (he : e ∈ phases G fs) :
    ∃ v b, e = pin (v,b) := by
  obtain ⟨v,_,h⟩ := List.mem_flatMap.mp he
  simp only [AffineWidthTwo.alternatives,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · exact ⟨v,false,rfl⟩
  · exact ⟨v,true,rfl⟩

def denies (k : Nat) (G : Equations) (fs : Body) (e : Eqn) : Bool :=
  !XORSAT.solve (Learning.guard k (e::G) fs)

theorem denies_exact (k : Nat) (G : Equations) (fs : Body) (e : Eqn) :
    denies k G fs e = true ↔ ¬ ∃ a, (Learning.guard k (e::G) fs).Holds a := by
  simp only [denies,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,XORSAT.solve_eq_true_iff,XORSAT.Satisfiable]

theorem discharge {k : Nat} {G : Equations} {fs : Body} {e : Eqn} {a : Assignment}
    (denied : denies k G fs e = true) (shared : G.Holds a) (body : Holds fs a) :
    (AffineWidthTwo.negate e).Holds a := by
  apply (AffineWidthTwo.negate_exact ..).mpr
  intro assumed
  have conditioned : AffineSystem.Holds (e::G) a := by
    simpa only [AffineSystem.Holds,List.forall_mem_cons] using And.intro assumed shared
  exact (denies_exact ..).mp denied ⟨a,((Learning.guard_exact k (e::G) fs a).mpr ⟨conditioned,body⟩).1⟩

def deductions (k : Nat) (G : Equations) (fs : Body) : Equations :=
  ((phases G fs).filter (denies k G fs)).map AffineWidthTwo.negate

def guard (k : Nat) (G : Equations) (fs : Body) : Equations := G ++ deductions k G fs

theorem guard_exact (k : Nat) (G : Equations) (fs : Body) (a : Assignment) :
    (guard k G fs).Holds a ∧ Holds fs a ↔ G.Holds a ∧ Holds fs a := by
  constructor
  · rintro ⟨shared,body⟩
    exact ⟨fun e he => shared e (List.mem_append_left _ he),body⟩
  · rintro ⟨shared,body⟩
    refine ⟨fun e he => ?_,body⟩
    rcases List.mem_append.mp he with old | new
    · exact shared e old
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp new
      exact discharge (List.mem_filter.mp hp).2 shared body

theorem denied_row {k : Nat} {G : Equations} {fs : Body} {e : Eqn}
    (listed : e ∈ phases G fs) (denied : denies k G fs e = true) :
    AffineWidthTwo.negate e ∈ guard k G fs :=
  List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨listed,denied⟩))

def probe (k : Nat) (G : Equations) (fs : Body) : Option Bool :=
  Target.probe (guard k G fs) fs

theorem probe_exact (k : Nat) (G : Equations) (fs : Body) {b : Bool}
    (found : probe k G fs = some b) : b = true ↔ ∃ a, G.Holds a ∧ Holds fs a :=
  (Target.probe_exact _ _ found).trans (exists_congr (guard_exact k G fs))

theorem probe_rejects (k : Nat) (G : Equations) (fs : Body)
    (no : ¬ ∃ a, (guard k G fs).Holds a) : probe k G fs = some false := by
  have dead : XORSAT.solve (Target.context (guard k G fs) fs) = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨a,model⟩ := (XORSAT.solve_eq_true_iff ..).mp yes
    exact no ⟨a,fun e he => model e (List.mem_append_left _ he)⟩
  simp only [probe,Target.probe,dead,Bool.not_false,Bool.true_or,ite_true]

theorem opposite_denials (k : Nat) (G : Equations) (fs : Body) (v : Nat)
    (seen : v ∈ XORSAT.labels G) (bad : ∀ b, denies k G fs (pin (v,b)) = true) :
    probe k G fs = some false := by
  apply probe_rejects
  rintro ⟨a,shared⟩
  have row := denied_row (pin_in_phases seen (a v)) (bad (a v))
  exact (AffineWidthTwo.negate_exact ..).mp (shared _ row) ((AffineClauseVolume.pin_holds ..).mpr rfl)

/-- If every bounded group adds no affine information under a guard, iteration adds none either. -/
theorem redundant_guard (k : Nat) (G : Equations) (fs : Body)
    (localRedundant : ∀ (cs : Body), cs.length = k → cs ⊆ fs → ∀ e : Eqn,
      (∀ a, G.Holds a → Holds cs a → e.Holds a) → ∀ a, G.Holds a → e.Holds a)
    (a : Assignment) : (Learning.guard k G fs).Holds a ↔ G.Holds a := by
  constructor
  · exact fun learned e he => learned e (List.mem_append_left _ he)
  · intro initial e he
    rcases List.mem_append.mp he with old | new
    · exact initial e old
    · have every (i : Nat) (x : Assignment) (hx : G.Holds x) :
          ((Learning.advance k G fs (Learning.pool G fs))^[i] []).Holds x := by
        induction i generalizing x with
        | zero => simp [AffineSystem.Holds]
        | succ i ih =>
          rw [Function.iterate_succ_apply']
          intro r hr
          rcases Bool.or_eq_true_iff.mp (List.mem_filter.mp hr).2 with known | learned
          · exact ih x hx r (List.contains_iff_mem.mp known)
          · obtain ⟨cs,len,sub,entails⟩ := (Learning.learns_exact ..).mp learned
            exact localRedundant cs len sub r (fun y hy cy => entails y (by
              simpa only [AffineSystem.Holds,List.forall_mem_append] using And.intro hy (ih y hy)) cy) x hx
      rw [Learning.close_eq_iterate] at new
      exact every _ a initial e new

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Conditional

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Conditional.guard_exact
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Conditional.redundant_guard
