import ResidualLinearAnchoredPairControls
import ResidualTrailRestriction

/-! A chain whose refutation requires all of its wide clauses in the fixed binary frame. -/
namespace CanonicalResidual.LinearTwoPinMinimum.AnchoredChain

open Cslib.Logic.PL Finset DistinctSupports
open TrailRestriction (restrict_append list_distribute)

set_option maxHeartbeats 850000

def name (i : Nat) : Nat := 5*i+3
def root (i : Nat) : Nat := 5*i+4

abbrev track := SevenBinary.Anchors.PairProbe.Controls.track

def cycle (x : Nat) : CNF Nat :=
  [[(2,false),(x,true),(x+1,true)],[(1,true),(x+1,false),(x+2,true)],
   [(0,true),(x+2,false),(x+3,true)],[(1,true),(x+3,false),(x,true)]]

def projected (n i : Nat) : Row :=
  if i = 0 then [(name 0,true)]
  else if i = n+1 then [(name n,false)]
  else [(name (i-1),false),(name i,true)]

def padding (n i : Nat) : Row :=
  if i = 0 then [(root 0,false),(root 1,false)]
  else if i = n+1 then [(root (n+2),false),(root (n+3),false)]
  else [(root (i+1),false)]

def payload (n i : Nat) : Row := projected n i ++ padding n i

def wide (n : Nat) : CNF Nat := (List.range (n+2)).map (payload n)
def binary (n : Nat) : CNF Nat := (List.range (n+4)).flatMap (fun i => track (root i))
def infra (n : Nat) : CNF Nat := (List.range (n+4)).flatMap (fun i => cycle (root i))
def anchor : Row := [(0,true),(1,true),(2,true)]
def input (n : Nat) : CNF Nat := [anchor] ++ infra n ++ wide n
def residual (n : Nat) : CNF Nat := binary n ++ wide n

abbrev pairPins := twoPins 0 1 false false
abbrev fullPins : Row := [(0,false),(1,false),(2,true)]

theorem wide_length (n : Nat) : (wide n).length = n+2 := by simp [wide]

theorem payload_length (n i : Nat) : (payload n i).length = 3 := by
  by_cases first : i = 0
  · simp [payload,projected,padding,first]
  · by_cases last : i = n+1 <;> simp [payload,projected,padding,first,last]

private theorem track_forces {x : Nat} {a : Nat → Bool} (model : (track x).eval a = true) :
    a x = true := by
  cases q0 : a x <;> cases q1 : a (x+1) <;> cases q2 : a (x+2) <;> cases q3 : a (x+3) <;>
    simp_all [SevenBinary.Anchors.PairProbe.Controls.track,CNF.eval_cons,Clause.eval_cons,Literal.eval]

theorem binary_forces {n j : Nat} {a : Nat → Bool} (bound : j < n+4) (model : (binary n).eval a = true) :
    a (root j) = true := by
  apply track_forces
  refine (CNF.eval_eq_true_iff ..).mpr fun r hr => (CNF.eval_eq_true_iff ..).mp model r ?_
  exact List.mem_flatMap.mpr ⟨j,List.mem_range.mpr bound,hr⟩

theorem payload_eval {n i : Nat} {a : Nat → Bool} (bound : i < n+2)
    (model : (binary n).eval a = true) : (payload n i).eval a = (projected n i).eval a := by
  have splitEval : (payload n i).eval a = ((projected n i).eval a || (padding n i).eval a) := by
    simp only [payload,Clause.eval,List.any_append]
  rw [splitEval]
  unfold padding
  split
  · simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,binary_forces (j := 0) (by omega) model,
      binary_forces (j := 1) (by omega) model]
  · split
    · simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,binary_forces (j := n+2) (by omega) model,
        binary_forces (j := n+3) (by omega) model]
    · simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,binary_forces (j := i+1) (by omega) model]

def cut (k v : Nat) : Bool := if v % 5 = 3 then decide (v / 5 < k) else true

theorem cut_name (k i : Nat) : cut k (name i) = decide (i < k) := by
  have modName : name i % 5 = 3 := by unfold name; omega
  have divName : name i / 5 = i := by unfold name; omega
  simp [cut,modName,divName]

theorem binary_cut (n k : Nat) : (binary n).eval (cut k) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨i,_,used⟩ := List.mem_flatMap.mp hr
  have value (j : Nat) (h : j ≤ 3) : cut k (root i+j) = true := by
    have off : (root i+j) % 5 ≠ 3 := by unfold root; omega
    simp [cut,off]
  have yes : (track (root i)).eval (cut k) = true := by
    have r0 : cut k (root i) = true := by simpa using value 0 (by decide)
    simp [SevenBinary.Anchors.PairProbe.Controls.track,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,
      Clause.eval_nil,Literal.eval,r0,value 1 (by decide),value 2 (by decide),value 3 (by decide)]
  exact (CNF.eval_eq_true_iff ..).mp yes r used

theorem cut_payload_exact {n i k : Nat} (hi : i < n+2) (hk : k < n+2) :
    (payload n i).eval (cut k) = true ↔ i ≠ k := by
  rw [payload_eval hi (binary_cut n k)]
  unfold projected
  split
  · rename_i eq
    subst i
    simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,cut_name]
    omega
  · rename_i nz
    split
    · rename_i eq
      subst i
      simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,cut_name]
      omega
    · simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,cut_name]
      omega

theorem wide_nodup (n : Nat) : (wide n).Nodup := by
  apply (List.nodup_range (n := n+2)).map_on
  intro i hi j hj equal
  have boundI := List.mem_range.mp hi
  have boundJ := List.mem_range.mp hj
  by_contra different
  have opens := (cut_payload_exact boundJ boundI).mpr (Ne.symm different)
  rw [← equal] at opens
  exact ((cut_payload_exact boundI boundI).mp opens) rfl

theorem cut_opens {n k : Nat} {s : CNF Nat} (subset : s ⊆ wide n) (hk : k < n+2)
    (off : payload n k ∉ s) :
    (binary n ++ s).Satisfiable := by
  refine ⟨cut k,?_⟩
  rw [CNF.eval_append,Bool.and_eq_true]
  exact ⟨binary_cut n k,(CNF.eval_eq_true_iff ..).mpr fun r hr => by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (subset hr)
    exact (cut_payload_exact (List.mem_range.mp hi) hk).mpr (fun eq => off (eq ▸ hr))⟩

theorem short_subsets_open {n : Nat} {s : CNF Nat} (subset : s ⊆ wide n) (few : s.length < n+2) :
    (binary n ++ s).Satisfiable := by
  have missing : ∃ k < n+2,payload n k ∉ s := by
    by_contra no
    push Not at no
    have all : wide n ⊆ s := fun _ hr => by
      obtain ⟨k,used,rfl⟩ := List.mem_map.mp hr
      exact no k (List.mem_range.mp used)
    have large := (wide_nodup n).length_le_of_subset all
    rw [wide_length] at large
    omega
  obtain ⟨k,hk,off⟩ := missing
  exact cut_opens subset hk off

theorem residual_unsat (n : Nat) : ¬ (residual n).Satisfiable := by
  rintro ⟨a,yes⟩
  unfold residual at yes
  rw [CNF.eval_append,Bool.and_eq_true] at yes
  obtain ⟨frame,wideYes⟩ := yes
  have pays (i : Nat) (hi : i < n+2) : (projected n i).eval a = true := by
    rw [← payload_eval hi frame]
    exact (CNF.eval_eq_true_iff ..).mp wideYes _ (List.mem_map_of_mem (List.mem_range.mpr hi))
  have through (j : Nat) (hj : j ≤ n) : a (name j) = true := by
    induction j with
    | zero => simpa [projected,Clause.eval_cons,Clause.eval_nil,Literal.eval] using pays 0 (by omega)
    | succ j ih =>
      have v := ih (by omega)
      have notLast : j ≠ n := by omega
      simpa [projected,Clause.eval_cons,Clause.eval_nil,Literal.eval,notLast,v,Nat.succ_eq_add_one] using
        pays (j+1) (by omega)
  have last := pays (n+1) (by omega)
  simp [projected,Clause.eval_cons,Clause.eval_nil,Literal.eval,through n (by omega)] at last

theorem selected_sat_iff_missing {n : Nat} {s : CNF Nat} (sub : s ⊆ wide n) :
    (binary n ++ s).Satisfiable ↔ ∃ k < n+2,payload n k ∉ s := by
  constructor
  · rintro ⟨a,model⟩
    by_contra all
    push Not at all
    apply residual_unsat n
    refine ⟨a,(CNF.eval_eq_true_iff ..).mpr fun r hr => (CNF.eval_eq_true_iff ..).mp model r ?_⟩
    rcases List.mem_append.mp hr with low | rest
    · exact List.mem_append_left _ low
    · obtain ⟨i,atI,rfl⟩ := List.mem_map.mp rest
      exact List.mem_append_right _ (all i (List.mem_range.mp atI))
  · rintro ⟨k,used,missing⟩
    exact cut_opens sub used missing

theorem least_wide_support (n : Nat) :
    IsLeast {k : Nat | ∃ s : CNF Nat,s ⊆ wide n ∧ s.length = k ∧ ¬ (binary n ++ s).Satisfiable} (n+2) := by
  refine ⟨⟨wide n,(fun _ h => h),wide_length n,residual_unsat n⟩,?_⟩
  rintro _ ⟨s,subset,rfl,impossible⟩
  exact Nat.le_of_not_gt fun short => impossible (short_subsets_open subset short)

end CanonicalResidual.LinearTwoPinMinimum.AnchoredChain
