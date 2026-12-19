import ResidualPhaseSparseResolutionNative

/-! Admit exact resolutions by their complete encoding cost, including shared-header credit. -/
namespace CanonicalResidual.PhaseJoin.Neighbourhood.Budget

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open Sparse (Query leftNames rightRows resolve resource)

def admissible (p : Query) : Bool := (!(rightRows p.1).vars.contains p.2) &&
  decide (resource (resolve p) ≤ resource p.1)

theorem admissible_iff {p : Query} : admissible p = true ↔
    RightFree p.1 p.2 ∧ resource (resolve p) ≤ resource p.1 := by
  simp only [admissible,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,
    List.contains_iff_mem,decide_eq_true_eq,Sparse.rightFree_iff]

theorem admits_sparse {p : Query} (ok : Sparse.admissible p = true) : admissible p = true :=
  admissible_iff.mpr ⟨(Sparse.admissible_iff.mp ok).1,Sparse.resolve_resource ok⟩

def pick (s : Split) : Option Nat := (leftNames s).find? fun v => admissible (s,v)

theorem pick_spec {s : Split} {v : Nat} (found : pick s = some v) :
    v ∈ leftNames s ∧ admissible (s,v) = true :=
  ⟨List.mem_of_find?_eq_some found,List.find?_some (p := fun u => admissible (s,u)) found⟩

theorem pick_none {s : Split} : pick s = none ↔ ∀ v ∈ leftNames s, admissible (s,v) = false := by
  simp [pick,List.find?_eq_none]

def reduce (s : Split) : Split := (pick s).elim s (fun v => resolve (s,v))

theorem reduce_resource (s : Split) : resource (reduce s) ≤ resource s := by
  cases found : pick s with
  | none => simp [reduce,found]
  | some v => simpa [reduce,found] using (admissible_iff.mp (pick_spec found).2).2

theorem reduce_scope (s : Split) : leftNames (reduce s) ⊆ leftNames s := by
  cases found : pick s with
  | none => simp [reduce,found]
  | some v => simpa [reduce,found] using Sparse.resolve_scope (s,v)

theorem reduce_decreases {s : Split} {v : Nat} (found : pick s = some v) :
    (leftNames (reduce s)).length < (leftNames s).length := by
  simpa [reduce,found] using Sparse.resolve_decreases (pick_spec found).1

private theorem iterate_none {s : Split} (none : pick s = .none) (n : Nat) : reduce^[n] s = s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih]; simp [reduce,none]

theorem iterate_fixed {s : Split} (n : Nat) (enough : (leftNames s).length ≤ n) :
    pick (reduce^[n] s) = none := by
  induction n generalizing s with
  | zero =>
    have empty : leftNames s = [] := List.length_eq_zero_iff.mp (by omega)
    simp [pick,empty]
  | succ n ih =>
    cases h : pick s with
    | none => rw [iterate_none h,h]
    | some v =>
      rw [Function.iterate_succ_apply]
      exact ih (by have less := reduce_decreases h; omega)

def trace : Nat → Split → List Nat
  | 0, _ => []
  | n+1, s => (pick s).elim [] (fun v => v :: trace n (resolve (s,v)))

theorem iterate_exact (n : Nat) (s : Split) (a : Nat → Bool) :
    eval (reduce^[n] s) a = true ↔ ((trace n s).foldl quantify (fun x => eval s x = true)) a := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    cases h : pick s with
    | none => simp [trace,h,iterate_none h]
    | some v =>
      have right := (admissible_iff.mp (pick_spec h).2).1
      have same : (fun x => eval (resolve (s,v)) x = true) = quantify (fun x => eval s x = true) v :=
        funext fun x => propext (Sparse.resolve_exact right x)
      rw [Function.iterate_succ_apply,show reduce s = resolve (s,v) by simp [reduce,h],
        ih,trace,h,Option.elim_some,List.foldl_cons,same]

theorem reduce_sat (s : Split) : (∃ a, eval (reduce s) a = true) ↔ ∃ a, eval s a = true := by
  cases h : pick s with
  | none => simp [reduce,h]
  | some v =>
    simp only [reduce,h,Option.elim_some]
    have right := (admissible_iff.mp (pick_spec h).2).1
    constructor
    · rintro ⟨a,model⟩
      obtain ⟨b,verified⟩ := (Sparse.resolve_exact right a).mp model
      exact ⟨_,verified⟩
    · rintro ⟨a,model⟩
      exact ⟨a,(Sparse.resolve_exact right a).mpr ⟨a v,by simpa only [Function.update_eq_self] using model⟩⟩

def saturate (s : Split) : Split := reduce^[(leftNames s).length] s

def prepare (s : Split) : Split := saturate (Sparse.prepare s)

theorem saturate_sat (s : Split) : (∃ a, eval (saturate s) a = true) ↔ ∃ a, eval s a = true := by
  have run (n : Nat) : (∃ a, eval (reduce^[n] s) a = true) ↔ ∃ a, eval s a = true := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',reduce_sat,ih]
  exact run _

theorem prepare_sat (s : Split) : (∃ a, eval (prepare s) a = true) ↔ ∃ a, eval s a = true :=
  (saturate_sat (Sparse.prepare s)).trans (Sparse.prepare_sat s)

theorem prepare_fixed (s : Split) : pick (prepare s) = none := iterate_fixed _ le_rfl

theorem sparse_none_of_none {s : Split} (blocked : pick s = none) : Sparse.pick s = none := by
  apply (Sparse.pick_none (s := s)).mpr
  intro v hv
  have exhausted : admissible (s,v) = false := (pick_none (s := s)).mp blocked v hv
  apply Bool.eq_false_iff.mpr
  intro eligible
  have impossible : true = false := (admits_sparse (p := (s,v)) eligible).symm.trans exhausted
  cases impossible

theorem prepare_sparse_fixed (s : Split) : Sparse.pick (prepare s) = none :=
  sparse_none_of_none (prepare_fixed s)

theorem prepare_eq_self_of_none {s : Split} (no : pick s = none) : prepare s = s := by
  have small := sparse_none_of_none no
  have idle (n : Nat) : Sparse.reduce^[n] s = s := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih]; simp [Sparse.reduce,small]
  rw [prepare,Sparse.prepare,idle,saturate,iterate_none no]

theorem iterate_scope (s : Split) (n : Nat) : leftNames (reduce^[n] s) ⊆ leftNames s := by
  induction n with
  | zero => exact fun _ h => h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact fun v h => ih (reduce_scope (reduce^[n] s) h)

theorem prepare_scope (s : Split) : leftNames (prepare s) ⊆ leftNames (Sparse.prepare s) :=
  iterate_scope _ _

theorem saturate_progress {s : Split} {v : Nat} (found : pick s = some v) :
    (leftNames (saturate s)).length < (leftNames s).length := by
  have nonzero := Nat.ne_of_gt (List.length_pos_of_mem (pick_spec found).1)
  obtain ⟨n,nb⟩ := Nat.exists_eq_succ_of_ne_zero nonzero
  rw [saturate,nb,Function.iterate_succ_apply,← nb]
  have sub := iterate_scope (reduce s) n
  have included : (leftNames (reduce^[n] (reduce s))).toFinset ⊆ (leftNames (reduce s)).toFinset :=
    fun _ h => List.mem_toFinset.mpr (sub (List.mem_toFinset.mp h))
  have count := Finset.card_le_card included
  have nd (t : Split) : (leftNames t).Nodup := CNF.nodup_distinctVars _
  rw [List.toFinset_card_of_nodup (nd _),List.toFinset_card_of_nodup (nd _)] at count
  exact count.trans_lt (reduce_decreases found)

theorem prepare_removes {s : Split} {v : Nat} (small : Sparse.SparseFor s v) :
    v ∉ leftNames (prepare s) := fun h => Sparse.prepare_removes small (prepare_scope s h)

theorem iterate_resource (s : Split) (n : Nat) : resource (reduce^[n] s) ≤ resource s := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact (reduce_resource _).trans ih

theorem prepare_resource (s : Split) : resource (prepare s) ≤ resource s :=
  (iterate_resource (Sparse.prepare s) _).trans (Sparse.iterate_resource s _)

theorem prepare_size (s : Split) :
    (encSplit (prepare s)).length ≤ (encSplit s).length + 8 * ((encSplit s).length * (encSplit s).length) :=
  (Nat.le_add_right ..).trans ((prepare_resource s).trans (Sparse.resource_bound s))

def ofCNF (f : CNF Nat) : Split := (([],[]),[([f],[[]])])

@[simp] theorem eval_ofCNF (f : CNF Nat) (a : Nat → Bool) : eval (ofCNF f) a = f.eval a := by
  simp [ofCNF,eval,evalGroup]

theorem resolve_ofCNF (f : CNF Nat) (v : Nat) :
    resolve (ofCNF f,v) = ofCNF (BoundedPivot.output (f,v)) := rfl

theorem resource_ofCNF (f : CNF Nat) : resource (ofCNF f) = 8 * (encCNF f).length + 12 := by
  have empty : (encCNF ([] : CNF Nat)).length = 0 := rfl
  simp only [resource,ofCNF,encSplit,encPairCNF,encGroups,encPhases,length_encPair,encList_cons,
    encList_nil,List.length_append,length_frame,List.length_nil,leftCount,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,List.length_cons,empty]
  omega

theorem admissible_ofCNF {f : CNF Nat} {v : Nat} : admissible (ofCNF f,v) = true ↔
    (encCNF (BoundedPivot.output (f,v))).length ≤ (encCNF f).length := by
  rw [admissible_iff,resolve_ofCNF,resource_ofCNF,resource_ofCNF]
  have free : RightFree (ofCNF f) v := by simp [RightFree,ofCNF,CNF.vars]
  simp only [free,true_and]
  omega

end CanonicalResidual.PhaseJoin.Neighbourhood.Budget

#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.Budget.iterate_exact
#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.Budget.prepare_sat
#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.Budget.prepare_removes
