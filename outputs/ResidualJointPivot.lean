import ResidualPairProjection

/-! Remove dominated phases before distributing their disjunction. -/
namespace CanonicalResidual.JointPivot

open Cslib.Logic.PL
open PairProjection (Input phase outsideRows localRows disjoin)

def dominates (weak strong : CNF Nat) : Bool :=
  decide (weak.length < strong.length) && weak.all strong.contains

def undominated (fs : List (CNF Nat)) : List (CNF Nat) :=
  fs.filter fun f => !(fs.any fun g => dominates g f)

def prune (fs : List (CNF Nat)) : List (CNF Nat) := undominated fs.dedup

theorem prune_subset (fs : List (CNF Nat)) : prune fs ⊆ fs :=
  fun _ h => List.mem_dedup.mp (List.mem_filter.mp h).1

theorem dominates_iff (weak strong : CNF Nat) :
    dominates weak strong = true ↔ weak.length < strong.length ∧ weak ⊆ strong := by
  simp [dominates,Bool.and_eq_true,List.all_eq_true]
  intro _
  exact ⟨fun h _ hr => h _ hr,fun h _ hr => h hr⟩

private theorem undominated_subset (fs : List (CNF Nat)) {f : CNF Nat} (hf : f ∈ fs) :
    ∃ g ∈ undominated fs, g ⊆ f := by
  generalize eq : f.length = n
  induction n using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    by_cases dominated : (fs.any fun g => dominates g f) = true
    · obtain ⟨g,hg,passes⟩ := List.any_eq_true.mp dominated
      obtain ⟨less,sub⟩ := (dominates_iff g f).mp passes
      obtain ⟨h,hh,inside⟩ := ih g.length (less.trans_eq eq) hg rfl
      exact ⟨h,hh,fun _ hr => sub (inside hr)⟩
    · exact ⟨f,List.mem_filter.mpr ⟨hf,by simp [dominated]⟩,fun _ hr => hr⟩

theorem prune_eval (fs : List (CNF Nat)) (a : Nat → Bool) :
    (∃ f ∈ prune fs, f.eval a = true) ↔ ∃ f ∈ fs, f.eval a = true := by
  constructor
  · rintro ⟨f,hf,yes⟩
    exact ⟨f,List.mem_dedup.mp (List.mem_filter.mp hf).1,yes⟩
  · rintro ⟨f,hf,yes⟩
    obtain ⟨g,hg,sub⟩ := undominated_subset fs.dedup (List.mem_dedup.mpr hf)
    exact ⟨g,hg,(CNF.eval_eq_true_iff ..).mpr fun r hr => (CNF.eval_eq_true_iff ..).mp yes r (sub hr)⟩

theorem prune_length (fs : List (CNF Nat)) : (prune fs).length ≤ fs.length :=
  (List.length_filter_le ..).trans (List.dedup_sublist fs).length_le

def pool (p : Input) : List (CNF Nat) :=
  [phase p false false, phase p false true, phase p true false, phase p true true]

def slot (fs : List (CNF Nat)) (i : Nat) : CNF Nat := fs.getD i [[]]

def emit (fs : List (CNF Nat)) : CNF Nat :=
  disjoin (disjoin (slot fs 0) (slot fs 1)) (disjoin (slot fs 2) (slot fs 3))

theorem emit_eval (fs : List (CNF Nat)) (size : fs.length ≤ 4) (a : Nat → Bool) :
    (emit fs).eval a = true ↔ ∃ f ∈ fs, f.eval a = true := by
  rcases fs with _ | ⟨f,_ | ⟨g,_ | ⟨h,_ | ⟨i,rest⟩⟩⟩⟩
  · simp [emit,slot,PairProjection.disjoin_eval,CNF.eval_cons,Clause.eval_nil]
  · simp [emit,slot,PairProjection.disjoin_eval,CNF.eval_cons,Clause.eval_nil]
  · simp [emit,slot,PairProjection.disjoin_eval,CNF.eval_cons,Clause.eval_nil]
  · simp [emit,slot,PairProjection.disjoin_eval,CNF.eval_cons,Clause.eval_nil]
    tauto
  · have gone : rest = [] := by
      apply List.length_eq_zero_iff.mp
      simp only [List.length_cons] at size
      omega
    subst rest
    simp [emit,slot,PairProjection.disjoin_eval]
    tauto

def summary (p : Input) : CNF Nat := (emit (prune (pool p))).map List.dedup

def output (p : Input) : CNF Nat := outsideRows p ++ summary p

def summaryCount (p : Input) : Nat :=
  let fs := prune (pool p)
  ((slot fs 0).length * (slot fs 1).length) * ((slot fs 2).length * (slot fs 3).length)

def eligible (p : Input) : Bool := decide (summaryCount p ≤ (localRows p).length)

theorem summary_count (p : Input) : (summary p).length = summaryCount p := by
  simp only [summary,summaryCount,emit,List.length_map,PairProjection.disjoin_length]

theorem emit_clean_eval (fs : List (CNF Nat)) (size : fs.length ≤ 4) (a : Nat → Bool) :
    CNF.eval a ((emit fs).map List.dedup) = true ↔ ∃ f ∈ fs, f.eval a = true := by
  have row (r : Clause Nat) : Clause.eval a r.dedup = true ↔ r.eval a = true := by
    rw [Clause.eval_eq_true_iff,Clause.eval_eq_true_iff]
    simp only [List.mem_dedup]
  have same : CNF.eval a ((emit fs).map List.dedup) = true ↔ (emit fs).eval a = true := by
    rw [CNF.eval_map_eq_true_iff,CNF.eval_eq_true_iff]
    simp only [row]
  exact same.trans (emit_eval fs size a)

theorem pool_eval (p : Input) (a : Nat → Bool) :
    (∃ f ∈ pool p, f.eval a = true) ↔ (PairProjection.localProjection p).eval a = true := by
  rw [PairProjection.localProjection_eval]
  constructor
  · rintro ⟨f,hf,yes⟩
    simp only [pool,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨false,false,yes⟩
    · exact ⟨false,true,yes⟩
    · exact ⟨true,false,yes⟩
    · exact ⟨true,true,yes⟩
  · rintro ⟨x,y,yes⟩
    refine ⟨phase p x y,?_,yes⟩
    cases x <;> cases y <;> simp [pool]

private theorem summary_eval (p : Input) (a : Nat → Bool) :
    (summary p).eval a = true ↔ (PairProjection.localProjection p).eval a = true :=
  (emit_clean_eval _ ((prune_length _).trans (by rfl)) a).trans ((prune_eval _ a).trans (pool_eval p a))

theorem output_exact (p : Input) (a : Nat → Bool) :
    (output p).eval a = true ↔ ∃ b : Nat → Bool,
      (∀ v, v ≠ p.2.1 → v ≠ p.2.2 → b v = a v) ∧ p.1.eval b = true := by
  rw [output,CNF.eval_append,Bool.and_eq_true,summary_eval,← Bool.and_eq_true,← CNF.eval_append]
  exact PairProjection.project_exact p a

theorem output_sat (p : Input) : (output p).Satisfiable ↔ p.1.Satisfiable := by
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨b,_,yes⟩ := (output_exact p a).mp h
    exact ⟨b,yes⟩
  · rintro ⟨a,h⟩
    exact ⟨a,(output_exact p a).mpr ⟨a,fun _ _ _ => rfl,h⟩⟩

theorem output_rows {p : Input} (h : eligible p = true) : (output p).length ≤ p.1.length := by
  have partition := (List.filter_append_perm (PairProjection.touches p.2) p.1).length_eq
  change (localRows p ++ outsideRows p).length = p.1.length at partition
  rw [List.length_append] at partition
  rw [output,List.length_append,summary_count]
  have small : summaryCount p ≤ (localRows p).length := of_decide_eq_true h
  omega

end CanonicalResidual.JointPivot

#print axioms CanonicalResidual.JointPivot.prune_eval
#print axioms CanonicalResidual.JointPivot.output_exact
#print axioms CanonicalResidual.JointPivot.output_rows
