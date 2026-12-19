import ResidualSinglePairPivotNative
import ResidualAffineCoverTwoCutsIterationNative
import ResidualAffineClauseLearning

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineCoverLeaf (Query)
open AffineCoverTwoCuts (Answer)

set_option maxRecDepth 14500
set_option maxHeartbeats 1600000

def eligible (p : BoundedPivot.Input) : Bool :=
  SinglePairPivot.eligible p && (BoundedPivot.summary p).any (fun r => r.length == 4)

def pick (f : CNF Nat) : Option Nat := f.vars.find? fun v => eligible (f,v)

def reduce (f : CNF Nat) : CNF Nat := (pick f).elim f (fun v => BoundedPivot.output (f,v))

def prepare (f : CNF Nat) : CNF Nat := reduce^[f.length] f

def key (r : Clause Nat) : Nat := (r.headD (0,false)).1

def ordered (f : CNF Nat) : CNF Nat := f.insertionSort fun a b => key a ≤ key b

def deny (r : Clause Nat) : Equations := r.map fun l => AffineClauseLearning.pin (l.1,!l.2)

def compile (f : CNF Nat) : Query := ([],(ordered (prepare f)).map deny)

def runOneSweepCNF (f : CNF Nat) : Answer :=
  Learning.run (compile f)

def runCNF (f : CNF Nat) : Answer :=
  Iteration.run (compile f)

theorem eligible_small {p : BoundedPivot.Input} (h : eligible p = true) :
    SinglePairPivot.eligible p = true := (Bool.and_eq_true_iff.mp h).1

theorem summary_four {p : BoundedPivot.Input} (h : eligible p = true) :
    ∃ r : Clause Nat, BoundedPivot.summary p = [r] ∧ r.length = 4 := by
  have small := (SinglePairPivot.eligible_iff p).mp (eligible_small h)
  have bound : (BoundedPivot.summary p).length ≤ 1 := by
    rw [BoundedPivot.summary_length]
    exact (Nat.mul_le_mul (small false) (small true)).trans_eq (by decide)
  obtain ⟨r,found,wide⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp h).2
  have exactOne := List.length_eq_one_iff.mp (Nat.le_antisymm bound (List.length_pos_of_mem found))
  obtain ⟨s,same⟩ := exactOne
  rw [same] at found
  obtain rfl := List.mem_singleton.mp found
  exact ⟨_,same,beq_iff_eq.mp wide⟩

theorem picked {f : CNF Nat} {v : Nat} (found : pick f = some v) :
    eligible (f,v) = true ∧ v ∈ f.vars :=
  ⟨List.find?_some (p := fun w => eligible (f,w)) found,List.mem_of_find?_eq_some found⟩

theorem reduce_exact (f : CNF Nat) (a : Assignment) :
    (reduce f).eval a = true ↔ ∃ w : Assignment,
      (∀ v ∈ (reduce f).vars, w v = a v) ∧ f.eval w = true := by
  cases found : pick f with
  | none =>
    simp only [reduce,found,Option.elim_none]
    exact ⟨fun yes => ⟨a,fun _ _ => rfl,yes⟩,
      fun ⟨w,same,on⟩ => (CNF.eval_congr same).symm.trans on⟩
  | some v =>
    simp only [reduce,found,Option.elim_some]
    constructor
    · intro answer
      obtain ⟨b,on⟩ := (BoundedPivot.output_exact (f,v) a).mp answer
      refine ⟨Function.update a v b,?_ ,on⟩
      intro u seen
      have off : u ≠ v :=
        fun eq => SinglePairPivot.output_eliminates (f,v) (eligible_small (picked found).1) (eq ▸ seen)
      exact Function.update_of_ne off _ _
    · rintro ⟨w,same,on⟩
      have projected := (BoundedPivot.output_exact (f,v) w).mpr
        ⟨w v,by simpa only [Function.update_eq_self] using on⟩
      exact (CNF.eval_congr same).symm.trans projected

theorem reduce_vars_subset (f : CNF Nat) : (reduce f).vars ⊆ f.vars := by
  cases found : pick f with
  | none => simp [reduce,found]
  | some v =>
    intro w used
    change w ∈ (reduce f).vars at used
    rw [reduce,found,Option.elim_some] at used
    obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp used
    obtain ⟨s,hs,hl⟩ := List.mem_flatten.mp
      (BoundedPivot.output_literals (p := (f,v)) (List.mem_flatten.mpr ⟨r,hr,hb⟩))
    exact CNF.mem_vars.mpr ⟨s,hs,b,hl⟩

theorem prepare_exact (f : CNF Nat) (a : Assignment) :
    (prepare f).eval a = true ↔ ∃ w : Assignment,
      (∀ v ∈ (prepare f).vars, w v = a v) ∧ f.eval w = true := by
  unfold prepare
  generalize f.length = n
  induction n generalizing a with
  | zero =>
    exact ⟨fun yes => ⟨a,fun _ _ => rfl,yes⟩,fun ⟨_,same,yes⟩ => (CNF.eval_congr same).symm.trans yes⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    let g := reduce^[n] f
    constructor
    · intro yes
      obtain ⟨y,ya,hy⟩ := (reduce_exact g a).mp yes
      obtain ⟨w,wy,hw⟩ := (ih y).mp hy
      exact ⟨w,fun v hv => (wy v (reduce_vars_subset g hv)).trans (ya v hv),hw⟩
    · rintro ⟨w,same,yes⟩
      have after : g.eval w = true := (ih w).mpr ⟨w,fun _ _ => rfl,yes⟩
      exact (reduce_exact g a).mpr ⟨w,same,after⟩

theorem prepare_sat (f : CNF Nat) : (prepare f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,yes⟩
    obtain ⟨w,_,on⟩ := (prepare_exact f a).mp yes
    exact ⟨w,on⟩
  · rintro ⟨a,on⟩
    exact ⟨a,(prepare_exact f a).mpr ⟨a,fun _ _ => rfl,on⟩⟩

private theorem reduce_rows (f : CNF Nat) {r : Clause Nat} (seen : r ∈ reduce f) :
    r ∈ f ∨ r.length = 4 := by
  cases found : pick f with
  | none => exact Or.inl (by simpa [reduce,found] using seen)
  | some v =>
    change r ∈ reduce f at seen
    rw [reduce,found,Option.elim_some] at seen
    rcases List.mem_append.mp seen with old | added
    · exact Or.inl (List.mem_filter.mp old).1
    · obtain ⟨w,summary,cap⟩ := summary_four (picked found).1
      change r ∈ BoundedPivot.summary (f,v) at added
      rw [summary] at added
      obtain rfl := List.mem_singleton.mp added
      exact Or.inr cap

theorem prepare_rows (f : CNF Nat) {r : Clause Nat} (seen : r ∈ prepare f) :
    r ∈ f ∨ r.length = 4 := by
  unfold prepare at seen
  generalize f.length = n at seen
  induction n with
  | zero => exact Or.inl seen
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at seen
    exact (reduce_rows _ seen).elim ih Or.inr

theorem prepare_fixed (f : CNF Nat) : pick (prepare f) = none := by
  have terminates (n : Nat) (g : CNF Nat) (fuel : g.length ≤ n) : pick (reduce^[n] g) = none := by
    induction n generalizing g with
    | zero =>
      have empty : g = [] := List.length_eq_zero_iff.mp (by omega)
      subst g
      rfl
    | succ n ih =>
      cases found : pick g with
      | none =>
        have same : reduce g = g := by simp [reduce,found]
        exact (congrArg pick (Function.iterate_fixed same (n+1))).trans found
      | some v =>
        rw [Function.iterate_succ_apply]
        have ⟨ok,present⟩ := picked found
        have less : (reduce g).length < g.length := by
          simpa only [reduce,found,Option.elim_some] using
            (SinglePairPivot.output_decreases (g,v) (eligible_small ok) present)
        exact ih (reduce g) (by omega)
  exact terminates _ _ le_rfl

theorem ordered_eval (f : CNF Nat) (a : Assignment) : (ordered f).eval a = f.eval a := by
  have same : (ordered f).Perm f := List.perm_insertionSort ..
  apply Bool.eq_iff_iff.mpr
  simp only [CNF.eval_eq_true_iff,same.mem_iff]

theorem deny_exact (r : Clause Nat) (a : Assignment) :
    (deny r).Holds a ↔ r.eval a = false := by
  have invert (l : Literal Nat) : Literal.eval a (l.1,!l.2) = true ↔ Literal.eval a l = false := by
    obtain ⟨v,b⟩ := l
    cases b <;> cases h : a v <;> simp [Literal.eval,h]
  simp only [deny,AffineSystem.Holds,List.forall_mem_map,AffineClauseLearning.pin_exact,invert]
  constructor
  · intro every
    apply Bool.eq_false_of_not_eq_true
    intro yes
    obtain ⟨l,used,lit⟩ := (Clause.eval_eq_true_iff ..).mp yes
    have litTrue : Literal.eval a l = true := by simpa [Literal.eval] using lit
    exact (by decide : false ≠ true) ((every l used).symm.trans litTrue)
  · intro no l used
    apply Bool.eq_false_of_not_eq_true
    intro yes
    have hit := (Clause.eval_eq_true_iff ..).mpr ⟨l,used,by simpa [Literal.eval] using yes⟩
    exact (by decide : false ≠ true) (no.symm.trans hit)

theorem compile_exact (f : CNF Nat) (a : Assignment) :
    AffineCoverClosure.Holds (compile f) a ↔ (prepare f).eval a = true := by
  rw [← ordered_eval]
  constructor
  · intro model
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    apply Bool.eq_true_of_not_eq_false
    intro no
    exact model.2 (deny r) (List.mem_map_of_mem used) ((deny_exact r a).mpr no)
  · intro model
    refine ⟨fun _ used => (List.not_mem_nil used).elim,fun d used hit => ?_⟩
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
    exact (by decide : false ≠ true) (((deny_exact r a).mp hit).symm.trans ((CNF.eval_eq_true_iff ..).mp model r hr))

theorem compile_sat (f : CNF Nat) : AffineCoverLeaf.SAT (compile f) ↔ f.Satisfiable :=
  (exists_congr (compile_exact f)).trans (prepare_sat f)

theorem runOneSweepCNF_exact {f : CNF Nat} {bit : Bool} (hit : runOneSweepCNF f = some bit) :
    bit = true ↔ f.Satisfiable :=
  (Learning.run_correct _ _ hit).trans (compile_sat f)

theorem runCNF_exact {f : CNF Nat} {bit : Bool} (hit : runCNF f = some bit) :
    bit = true ↔ f.Satisfiable :=
  (Iteration.run_correct _ _ hit).trans (compile_sat f)

end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource

