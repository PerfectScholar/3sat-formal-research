import ResidualTernaryAffineHullFanoPrivate

/-! Precisely eleven Fano clauses are needed to force any new affine equation. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull.Saturation.FanoClauseBlocks

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.NAE (fano)

def omitted (todo : Form) : Form := fano.filter fun r => !(todo.contains r)

theorem omitted_mem {todo : Form} {r : Clause Nat} : r ∈ omitted todo ↔ r ∈ fano ∧ r ∉ todo := by
  simp [omitted]

private theorem fano_length : fano.length = 14 := by decide +kernel
private theorem fano_nodup : fano.Nodup := by decide +kernel

theorem omission_count (todo : Form) : 14 ≤ todo.length + (omitted todo).length := by
  let kept := fano.filter (fun r => todo.contains r)
  have size : kept.length ≤ todo.length := by
    apply ((List.filter_sublist (l := fano) (p := fun r => todo.contains r)).nodup fano_nodup).length_le_of_subset
    intro r hr
    exact List.contains_iff_mem.mp (List.mem_filter.mp hr).2
  have whole : fano.length = kept.length + (omitted todo).length := List.length_eq_length_filter_add _
  rw [fano_length] at whole
  omega

def incident (v : Nat) (b : Bool) : Form := fano.filter fun r => r.contains (v,!b)

theorem incident_mem {v : Nat} {b : Bool} {r : Clause Nat} :
    r ∈ incident v b ↔ r ∈ fano ∧ (v,!b) ∈ r := by simp [incident]

theorem incident_count : ∀ v ∈ activeNames, ∀ b : Bool, (incident v b).length = 3 := by decide +kernel

private def containingBoth (v w : Nat) : Form :=
  fano.filter fun r => (namesOf r).contains v && (namesOf r).contains w

private theorem containingBoth_count :
    ∀ v ∈ activeNames, ∀ w ∈ activeNames, v ≠ w → (containingBoth v w).length = 2 := by decide +kernel

private theorem omitted_nodup (todo : Form) : (omitted todo).Nodup :=
  (List.filter_sublist (l := fano) (p := fun r => !(todo.contains r))).nodup fano_nodup

def reducedEquation (e : Eqn) : Eqn := PhaseJoin.AffineRows.canonical (XORSAT.labels [e]) e

theorem reducedEquation_exact (e : Eqn) (a : Assignment) : (reducedEquation e).Holds a ↔ e.Holds a :=
  PhaseJoin.AffineRows.canonical_eval e (XORSAT.nodup_labels [e])
    (fun _ hv => XORSAT.mem_labels.mpr ⟨e,List.mem_cons_self,hv⟩) a

private theorem reducedEquation_nodup (e : Eqn) : (reducedEquation e).vars.Nodup :=
  (XORSAT.nodup_labels [e]).filter _

private theorem reduced_if_three_omitted {todo : Form} (subset : todo ⊆ fano)
    (few : 3 ≤ (omitted todo).length) {e : Eqn} (reduced : e.vars.Nodup)
    (entails : ∀ a : Assignment, todo.eval a = true → e.Holds a) :
    (e.vars = [] ∧ e.rhs = false) ∨
      ∃ v ∈ activeNames, e.vars = [v] ∧ omitted todo ⊆ incident v e.rhs := by
  obtain ⟨missing,hMissing⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0 < (omitted todo).length)
  have inside (r : Clause Nat) (hr : r ∈ omitted todo) : e.vars ⊆ namesOf r := by
    obtain ⟨hF,hNo⟩ := omitted_mem.mp hr
    exact fano_omission_support subset hF hNo reduced entails
  have names : e.vars ⊆ activeNames := fun _ hv =>
    row_inside (omitted_mem.mp hMissing).1 (inside missing hMissing hv)
  cases shape : e.vars with
  | nil =>
    obtain ⟨a,ha⟩ := private_exists (omitted_mem.mp hMissing).1
    have h : (e.vars.map a).sum = e.rhs := entails a
      (private_satisfies_omission ha subset (omitted_mem.mp hMissing).2)
    exact .inl ⟨rfl,by simpa [shape,Bool.zero_eq_false] using h.symm⟩
  | cons v tail =>
    have liveV : v ∈ e.vars := by simp [shape]
    cases tail with
    | nil =>
      refine .inr ⟨v,names liveV,rfl,?_⟩
      intro r hr
      obtain ⟨used,missing⟩ := omitted_mem.mp hr
      obtain ⟨line,hl,s,rfl⟩ := row_geometry used
      have on : v ∈ line := by simpa only [namesOf_signed] using inside (signed line s) hr liveV
      let a := phase line (!s) none
      have h : (e.vars.map a).sum = e.rhs := entails a
        (private_satisfies_omission (phase_private hl s none) subset missing)
      have reads : (!s) = e.rhs := by simpa [shape,a,phase,on] using h
      have pol : s = !e.rhs := by rw [← reads,Bool.not_not]
      apply incident_mem.mpr
      refine ⟨used,?_⟩
      rw [← pol]
      exact List.mem_map_of_mem on
    | cons w rest =>
      have liveW : w ∈ e.vars := by simp [shape]
      have distinct : v ≠ w := by
        rw [shape] at reduced
        exact fun eq => (List.nodup_cons.mp reduced).1 (List.mem_cons.mpr (.inl eq))
      have offered : omitted todo ⊆ containingBoth v w := by
        intro r hr
        refine List.mem_filter.mpr ⟨(omitted_mem.mp hr).1,Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩
        · exact List.contains_iff_mem.mpr (inside r hr liveV)
        · exact List.contains_iff_mem.mpr (inside r hr liveW)
      have size := (omitted_nodup todo).length_le_of_subset offered
      rw [containingBoth_count v (names liveV) w (names liveW) distinct] at size
      omega

theorem classification {todo : Form} (subset : todo ⊆ fano) (size : todo.length ≤ 11)
    {e : Eqn} (entails : ∀ a : Assignment, todo.eval a = true → e.Holds a)
    (new : ¬ ∀ a : Assignment, e.Holds a) :
    todo.length = 11 ∧ ∃ v ∈ activeNames,
      (reducedEquation e).vars = [v] ∧ omitted todo = incident v e.rhs := by
  have dropped := omission_count todo
  have above : 3 ≤ (omitted todo).length := by omega
  rcases reduced_if_three_omitted subset above (reducedEquation_nodup e)
    (fun a model => (reducedEquation_exact e a).mpr (entails a model)) with trivial | informative
  · exfalso
    apply new
    intro a
    apply (reducedEquation_exact e a).mp
    simp [AffineEquation.Holds,trivial.1,trivial.2,Bool.zero_eq_false]
  · obtain ⟨v,hv,shape,included⟩ := informative
    have sublist : (omitted todo).Sublist (incident v e.rhs) := by
      apply List.sublist_filter_iff.mpr
      refine ⟨omitted todo,List.filter_sublist,(List.filter_eq_self.mpr ?_).symm⟩
      exact fun r hr => List.contains_iff_mem.mpr (incident_mem.mp (included hr)).2
    have both := sublist.length_le
    have num := incident_count v hv e.rhs
    refine ⟨by omega,v,hv,shape,sublist.eq_of_length (by omega)⟩

theorem full_affine_through_ten {todo : Form} (subset : todo ⊆ fano) (size : todo.length ≤ 10)
    {e : Eqn} (entails : ∀ a : Assignment, todo.eval a = true → e.Holds a) (a : Assignment) : e.Holds a := by
  by_contra no
  have tooMany := (classification subset (size.trans (by decide)) entails (fun full => no (full a))).1
  omega

def blockFor (v : Nat) (b : Bool) : Form := fano.filter fun r => !(r.contains (v,!b))

theorem blockFor_subset (v : Nat) (b : Bool) : blockFor v b ⊆ fano := by
  intro r hr
  exact (List.mem_filter.mp hr).1

theorem blockFor_length {v : Nat} (active : v ∈ activeNames) (b : Bool) : (blockFor v b).length = 11 := by
  have parts : fano.length = (incident v b).length + (blockFor v b).length := List.length_eq_length_filter_add _
  rw [fano_length,incident_count v active b] at parts
  omega

theorem blockFor_forces (v : Nat) (b : Bool) {a : Assignment} (model : (blockFor v b).eval a = true) : a v = b := by
  by_contra no
  have opposite : a v = !b := by
    cases value : a v <;> cases b <;> simp_all
  have fanoModel : fano.eval a = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    by_cases contains : (v,!b) ∈ r
    · exact (Clause.eval_eq_true_iff ..).mpr ⟨(v,!b),contains,opposite⟩
    · exact (CNF.eval_eq_true_iff ..).mp model r
        (List.mem_filter.mpr ⟨used,by simpa [List.contains_iff_mem] using contains⟩)
  exact Feedback.Pairwise.Fano.unsat_stalled.1 ⟨a,fanoModel⟩

theorem blockFor_satisfiable {v : Nat} (active : v ∈ activeNames) (b : Bool) :
    (blockFor v b).Satisfiable := by
  have pos : 0 < (incident v b).length := by rw [incident_count v active b]; decide
  obtain ⟨r,hr⟩ := List.length_pos_iff_exists_mem.mp pos
  have info := incident_mem.mp hr
  have missing : r ∉ blockFor v b := by
    intro belongs
    have guard := (List.mem_filter.mp belongs).2
    simp [info.2] at guard
  obtain ⟨a,privateModel⟩ := private_exists info.1
  exact ⟨a,private_satisfies_omission privateModel (blockFor_subset _ _) missing⟩

theorem exact_threshold {v : Nat} (active : v ∈ activeNames) (b : Bool) :
    (blockFor v b).length = 11 ∧ (blockFor v b).Satisfiable ∧
      (∀ a : Assignment, (blockFor v b).eval a = true → a v = b) :=
  ⟨blockFor_length active b,blockFor_satisfiable active b,fun _ => blockFor_forces v b⟩

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull.Saturation.FanoClauseBlocks
