import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityBatchGraph

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Batch

open Merge (Edges)
open Ports.Closure (cleanStep)

def renameQuery (q : Query) (xs : Edges) : Query :=
  (q.1.map (Pivot.rename (lookup xs)),lookup xs q.2.1,lookup xs q.2.2)

def together (q : Query) : Query := renameQuery q (aliases (learned q.1))

theorem together_reduces (q : Query) : Reduction q (together q) (representative (learned q.1)) := by
  refine ⟨⟨rfl,rfl⟩,fun x => representative_min _ (show Merge.Walk (learned q.1) x x from .refl),?_⟩
  intro target σ fixed witness x
  have same (u v : Nat) (h : (u,v) ∈ learned q.1) : σ u = σ v :=
    witness.fixed_absorbs fixed (learned_exact.mp h).2.2.2
  have path := representative_walk (learned q.1) x
  have atArc (u v : Nat) (arc : Merge.Arc (learned q.1) u v) : σ u = σ v :=
    arc.elim (same u v) (fun h => (same v u h).symm)
  exact (Merge.walk_eq σ atArc path).symm

theorem together_empty {q : Query} (noneLearned : learned q.1 = []) : together q = q := by
  have no : aliases (learned q.1) = [] := by rw [noneLearned]; rfl
  have same : (lookup [] : Nat → Nat) = id := rfl
  have rowNames : Pivot.rename id = id := by
    funext r
    obtain ⟨a,b,c⟩ := r
    rfl
  rw [together,no,renameQuery,same,rowNames,List.map_id]
  exact Prod.eta q

theorem together_has_cleanup {q : Query} (nonempty : learned q.1 ≠ []) : cleanStep (together q) ≠ none := by
  intro stale
  obtain ⟨⟨p,x⟩,used⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨_,target,apart,_⟩ := learned_exact.mp used
  let ρ := representative (learned q.1)
  have eq : ρ p = ρ x := (representative_exact ..).mpr (Relation.ReflTransGen.single (Or.inl used))
  obtain ⟨out,ready⟩ : ∃ out,cleanStep (together q) = some out :=
    cleanup_exists_of_rename apart eq (target_in_row target)
  rw [stale] at ready
  contradiction

def select (q : Query) : Option Query := cleanStep (together q)

theorem select_none (q : Query) : select q = none ↔ IncidentEquality.select q = none := by
  rw [IncidentEquality.select_none,← learned_none]
  constructor
  · intro stop
    have absent : learned q.1 = [] := by
      by_contra present
      exact together_has_cleanup present stop
    exact ⟨by simpa only [select,together_empty absent] using stop,absent⟩
  · rintro ⟨clean,absent⟩
    simpa only [select,together_empty absent] using clean

theorem select_shrinks {q out : Query} (result : select q = some out) : out.1.length < q.1.length := by
  have short := Ports.Closure.cleanStep_shrinks result
  simpa only [together,renameQuery,List.length_map] using short

theorem select_reduces {q out : Query} (result : select q = some out) : ∃ ρ,Reduction q out ρ := by
  obtain ⟨σ,pass⟩ := cleanStep_reduces result
  exact ⟨_,(together_reduces q).trans pass⟩

def step (q : Query) : Query := (select q).getD q

def core (q : Query) : Query := step^[q.1.length] q

theorem core_fixed (q : Query) : select (core q) = none := by
  have stopped (n : Nat) (q : Query) (budget : q.1.length ≤ n) : select (step^[n] q) = none := by
    induction n generalizing q with
    | zero =>
      change select q = none
      cases s : select q with
      | none => rfl
      | some out => have small := select_shrinks s; omega
    | succ n ih =>
      cases s : select q with
      | none =>
        have fix : step q = q := by simp [step,s]
        rwa [Function.iterate_fixed fix]
      | some out =>
        rw [Function.iterate_succ_apply]
        apply ih
        have small := select_shrinks s
        rw [step,s,Option.getD_some]
        omega
  exact stopped _ _ le_rfl

theorem step_reduces (q : Query) : ∃ ρ,Reduction q (step q) ρ := by
  cases h : select q with
  | none => exact ⟨id,by simpa [step,h] using Reduction.refl q⟩
  | some out => simpa only [step,h,Option.getD_some] using select_reduces h

theorem core_reduces (q : Query) : ∃ ρ,Reduction q (core q) ρ := by
  have every (n : Nat) : ∃ ρ,Reduction q (step^[n] q) ρ := by
    induction n with
    | zero => exact ⟨_,Reduction.refl q⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨ρ,h⟩ := ih
      obtain ⟨σ,g⟩ := step_reduces (step^[k] q)
      exact ⟨_,h.trans g⟩
  exact every _

theorem core_eq (q : Query) : core q = IncidentEquality.core q := by
  obtain ⟨_,batch⟩ := core_reduces q
  obtain ⟨_,single⟩ := IncidentEquality.core_reduces q
  exact (batch.normal_unique single ((select_none _).mp (core_fixed q)) (IncidentEquality.core_fixed q)).2

theorem core_pinned (q : Query) : Pinned (core q) ↔ Pinned q := by
  rw [core_eq,IncidentEquality.core_pinned]

def advance (s : Query × Bool) : Query × Bool :=
  if s.2 then s else
    match select s.1 with
    | none => (s.1,true)
    | some out => (out,false)

theorem advance_stopped (q : Query) : advance (q,true) = (q,true) := rfl

theorem advance_consistent (s : Query × Bool) (known : s.2 = true → select s.1 = none) :
    (advance s).1 = step s.1 ∧ ((advance s).2 = true → select (advance s).1 = none) := by
  obtain ⟨q,b⟩ := s
  cases b with
  | false => cases h : select q <;> simp [advance,step,h]
  | true => have h := known rfl; simp [advance,step,h]

def execute (q : Query) : Query := (advance^[q.1.length] (q,false)).1

theorem execute_eq (q : Query) : execute q = core q := by
  have every (n : Nat) :
      let s := advance^[n] (q,false)
      s.1 = step^[n] q ∧ (s.2 = true → select s.1 = none) := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      have next := advance_consistent (advance^[n] (q,false)) ih.2
      exact ⟨next.1.trans (congrArg step ih.1),next.2⟩
  exact (every q.1.length).1

def solve (q : Query) : Option Bool := (Wires.solve (execute q)).or (Wires.solve q)

theorem solve_eq (q : Query) : solve q = IncidentEquality.solve q := by
  simp [solve,IncidentEquality.solve,execute_eq,core_eq]

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Batch
