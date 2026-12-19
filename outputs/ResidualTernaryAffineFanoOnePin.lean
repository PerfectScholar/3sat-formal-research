import ResidualTernaryAffineHullFanoBarrier
import Mathlib.Data.List.Sublists

/-! One pin separates the Fano denials according to which private directions survive. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull.Saturation.FanoClauseBlocks.OnePin

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.NAE (fano fanoTriples)

abbrev Entry := Names × Bool

def clause (d : Entry) : Clause Nat := signed d.1 d.2

def entries : List Entry := fanoTriples.flatMap fun line => [(line,true),(line,false)]

theorem entries_rows : entries.map clause = fano := by
  decide +kernel

theorem entry_mem {d : Entry} : d ∈ entries ↔ d.1 ∈ fanoTriples := by
  rcases d with ⟨line,s⟩
  cases s <;> simp [entries,List.mem_flatMap]

def active (p : Nat) (b : Bool) (d : Entry) : Bool := !d.1.contains p || d.2 != b

def weak (p : Nat) (b : Bool) (d : Entry) : Bool := !d.1.contains p && d.2 != b

def strong (p : Nat) (b : Bool) (d : Entry) : Bool := active p b d && !weak p b d

def activeRows (p : Nat) (b : Bool) : Form := (entries.filter (active p b)).map clause

def missing (p : Nat) (b : Bool) (todo : Form) : Form := (activeRows p b).filter fun c => !todo.contains c

theorem phase_active_count : ∀ p ∈ activeNames, ∀ b : Bool, (activeRows p b).length = 11 := by
  decide +kernel

theorem weak_count : ∀ p ∈ activeNames, ∀ b : Bool, (entries.filter (weak p b)).length = 4 := by
  decide +kernel

theorem missing_size {p : Nat} (hp : p ∈ activeNames) (b : Bool) (todo : Form) :
    11 ≤ todo.length + (missing p b todo).length := by
  have order : (activeRows p b).Sublist fano := by
    rw [← entries_rows]
    exact List.filter_sublist.map _
  have noDup : fano.Nodup := by decide +kernel
  have count : ((activeRows p b).filter (todo.contains ·)).length ≤ todo.length :=
    (List.filter_sublist.nodup (order.nodup noDup)).length_le_of_subset
      (fun _ h => List.contains_iff_mem.mp (List.mem_filter.mp h).2)
  have parts : (activeRows p b).length =
      ((activeRows p b).filter (todo.contains ·)).length + (missing p b todo).length :=
    List.length_eq_length_filter_add _
  rw [phase_active_count p hp b] at parts
  omega

theorem missing_nodup (p : Nat) (b : Bool) (todo : Form) : (missing p b todo).Nodup := by
  have line : (activeRows p b).Sublist fano := by
    rw [← entries_rows]
    exact List.filter_sublist.map _
  exact (List.filter_sublist.trans line).nodup (by decide +kernel)

theorem missing_entry {p : Nat} {b : Bool} {todo : Form} {r : Clause Nat} (used : r ∈ missing p b todo) :
    ∃ d ∈ entries, active p b d = true ∧ clause d = r ∧ r ∉ todo := by
  obtain ⟨found,no⟩ := List.mem_filter.mp used
  obtain ⟨d,source,eq⟩ := List.mem_map.mp found
  obtain ⟨listed,enabled⟩ := List.mem_filter.mp source
  exact ⟨d,listed,enabled,eq,by simpa using no⟩

theorem active_of_inactive_not_holds {p : Nat} {b : Bool} {d : Entry} {a : Assignment}
    (pins : a p = b) (inactive : active p b d = false) : (clause d).eval a = true := by
  have both : p ∈ d.1 ∧ d.2 = b := by
    unfold active at inactive
    simpa [Bool.or_eq_false_iff] using inactive
  apply (Clause.eval_eq_true_iff ..).mpr
  exact ⟨(p,d.2),List.mem_map_of_mem both.1,pins.trans both.2.symm⟩

/-- This split leaves the other coordinates in their original order. -/
private theorem read_split (xs : Names) (unique : xs.Nodup) (p : Nat) (a : Assignment) :
    (xs.map a).sum = (if p ∈ xs then a p else 0) + ((xs.filter (· != p)).map a).sum := by
  by_cases yes : p ∈ xs
  · have tail : p ∉ xs.filter (· != p) := by simp
    have perm : xs.Perm (p :: xs.filter (· != p)) := by
      apply (List.perm_ext_iff_of_nodup unique (List.nodup_cons.mpr ⟨tail,unique.filter _⟩)).mpr
      intro v
      by_cases same : v = p
      · subst v
        simp [yes]
      · simp [same]
    simpa only [ite_eq_left yes,List.map_cons,List.sum_cons] using (perm.map a).sum_eq
  · have keep : xs.filter (· != p) = xs := List.filter_eq_self.mpr (fun v hv => by
      have ne : v ≠ p := fun eq => yes (eq ▸ hv)
      simp [ne])
    simp [yes,keep]

def removePin (p : Nat) (b : Bool) (e : Eqn) : Eqn :=
  let f := reducedEquation e
  ⟨f.vars.filter (· != p),f.rhs + (if p ∈ f.vars then b else 0)⟩

private theorem reduced_unique (e : Eqn) : (reducedEquation e).vars.Nodup :=
  (XORSAT.nodup_labels [e]).filter _

theorem removePin_unique (p : Nat) (b : Bool) (e : Eqn) : (removePin p b e).vars.Nodup :=
  (reduced_unique e).filter _

theorem removePin_avoids (p : Nat) (b : Bool) (e : Eqn) : p ∉ (removePin p b e).vars := by
  simp [removePin]

theorem removePin_exact (p : Nat) (b : Bool) (e : Eqn) (a : Assignment) (pinned : a p = b) :
    (removePin p b e).Holds a ↔ e.Holds a := by
  rw [← reducedEquation_exact e a]
  change (((reducedEquation e).vars.filter (· != p)).map a).sum =
      (reducedEquation e).rhs + (if p ∈ (reducedEquation e).vars then b else 0) ↔ _
  unfold AffineEquation.Holds
  rw [read_split _ (reduced_unique e) p a,pinned]
  generalize (((reducedEquation e).vars.filter (· != p)).map a).sum = x
  generalize (reducedEquation e).rhs = y
  generalize (if p ∈ (reducedEquation e).vars then b else 0) = z
  cases x <;> cases y <;> cases z <;> decide

theorem strong_phase_pin {p : Nat} {b : Bool} {d : Entry} (kind : strong p b d = true)
    (extra : Option Nat) (keepsPin : extra ≠ some p) :
    phase d.1 (!d.2) extra p = b := by
  obtain ⟨live,notWeak⟩ := Bool.and_eq_true_iff.mp kind
  by_cases on : p ∈ d.1
  · have ne : d.2 ≠ b := by simpa [active,on] using live
    have eq : (!d.2) = b := by
      rcases d with ⟨L,s⟩
      cases s <;> cases b <;> simp_all
    simp [phase,on,eq]
  · have eq : d.2 = b := by simpa [weak,on] using notWeak
    simp [phase,on,keepsPin,eq]

theorem strong_omission_support {p : Nat} {b : Bool} {todo : Form} {d : Entry}
    (subset : todo ⊆ fano) (source : d ∈ entries) (kind : strong p b d = true)
    (omitted : clause d ∉ todo) {e : Eqn} (unique : e.vars.Nodup) (free : p ∉ e.vars)
    (entails : ∀ a : Assignment, a p = b → todo.eval a = true → e.Holds a) :
    e.vars ⊆ d.1 := by
  intro v seen
  by_contra outside
  have notPin : v ≠ p := fun h => free (h ▸ seen)
  let A := phase d.1 (!d.2) none
  let B := phase d.1 (!d.2) (some v)
  have first : e.Holds A := entails A (strong_phase_pin kind none (by simp))
    (private_satisfies_omission (phase_private (entry_mem.mp source) d.2 none) subset omitted)
  have second : e.Holds B := entails B (strong_phase_pin kind (some v) (by simpa using notPin))
    (private_satisfies_omission (phase_private (entry_mem.mp source) d.2 (some v)) subset omitted)
  have same : ((e.vars.filter (· != v)).map A) = ((e.vars.filter (· != v)).map B) := by
    apply List.map_congr_left
    intro w hw
    have diff : w ≠ v := by simpa using (List.mem_filter.mp hw).2
    simp [A,B,phase,Ne.symm diff]
  unfold AffineEquation.Holds at first second
  rw [read_split _ unique v A,ite_eq_left seen,same] at first
  rw [read_split _ unique v B,ite_eq_left seen] at second
  have eq := add_right_cancel (first.trans second.symm)
  simp [A,B,phase,outside] at eq

theorem weak_phase_pin (p : Nat) (b : Bool) (d : Entry) :
    phase d.1 b (some p) p = b := by simp [phase]

theorem weak_phase_private {p : Nat} {b : Bool} {d : Entry} (used : d ∈ entries) (kind : weak p b d = true) :
    PrivateModel fano (clause d) (phase d.1 b (some p)) := by
  have ne : d.2 ≠ b := by simpa using (Bool.and_eq_true_iff.mp kind).2
  have eq : b = !d.2 := by
    rcases d with ⟨L,s⟩
    cases s <;> cases b <;> simp_all
  rw [eq]
  exact phase_private (entry_mem.mp used) d.2 (some p)

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull.Saturation.FanoClauseBlocks.OnePin
