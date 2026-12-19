
import ResidualCyclicWindowRelativeBinaryArmPathCutNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open AffineRelativeBasis (holds_append)

set_option maxHeartbeats 3500000
set_option maxRecDepth 15000

def size (n : Nat) : Nat := 3*n+2

def left (i : Nat) : Nat := 3*i+2
def right (i : Nat) : Nat := 3*i+3
def middle (i : Nat) : Nat := 3*i+4

def edge (k u v w : Nat) : AffineEquation Nat := ⟨[k+u,k+v,k+w],true⟩

def edgeRows (n i : Nat) : Rows :=
  [edge (size n) 0 (middle i) (left i), edge (size n) (middle i) 1 (right i)]

def topology (n : Nat) : Rows :=
  UniformPath.differ (size n) 0 :: (List.range n).flatMap (edgeRows n)

def quiet (n : Nat) : Rows :=
  pin 0 false :: pin 1 false :: (List.range n).map fun i => pin (middle i) false

def assemble (n : Nat) (outer : Rows) : State :=
  (outer ++ (quiet n ++ topology n), board (size n))

def Exterior (n : Nat) (outer : Rows) : Prop :=
  ∀ e ∈ outer, ∀ v ∈ e.vars, v ∉ targetNames (size n)

def Separate (n : Nat) (a : Nat → Bool) : Prop :=
  ∀ i < n, ¬ (a (left i) = true ∧ a (right i) = true)

private theorem edge_exact (k u v w : Nat) (a : Nat → Bool) :
    (edge k u v w).Holds a ↔ a (k+w) = !(a (k+u) ^^ a (k+v)) := by
  cases h : a (k+u) <;> cases j : a (k+v) <;> cases t : a (k+w) <;>
    simp [edge, AffineEquation.Holds, h, j, t] <;> decide

private theorem ends_exact (n : Nat) (a : Nat → Bool) :
    (UniformPath.differ (size n) 0).Holds a ↔ a (size n) ≠ a (size n+1) := by
  cases h : a (size n) <;> cases j : a (size n+1) <;>
    simp [UniformPath.differ, AffineEquation.Holds, h, j] <;> decide

theorem topology_exact (n : Nat) (a : Nat → Bool) :
    (topology n).Holds a ↔ a (size n) ≠ a (size n+1) ∧
      ∀ i < n, a (size n+left i) = !(a (size n) ^^ a (size n+middle i)) ∧
        a (size n+right i) = !(a (size n+middle i) ^^ a (size n+1)) := by
  simp only [topology, AffineSystem.Holds, List.forall_mem_cons, ends_exact, List.forall_mem_flatMap,
    List.mem_range, edgeRows, edge_exact, Nat.add_zero, List.not_mem_nil]
  have empty : (∀ x : AffineEquation Nat, False → x.Holds a) ↔ True := ⟨fun _ => trivial, fun _ _ h => h.elim⟩
  simp only [empty, and_true]

theorem quiet_exact (n : Nat) (a : Nat → Bool) :
    (quiet n).Holds a ↔ a 0 = false ∧ a 1 = false ∧ ∀ i < n, a (middle i) = false := by
  simp [quiet, AffineSystem.Holds, pin_exact]

theorem guard_lt {n i : Nat} (hi : i < n) :
    left i < size n ∧ right i < size n ∧ middle i < size n := by
  unfold left right middle size
  omega

theorem off_low {n v : Nat} (lo : v < size n) : v ∉ targetNames (size n) :=
  fun h => Nat.not_le_of_gt lo ((targetNames_exact ..).mp h).1

theorem off_source (n v : Nat) : sourceName (size n) v ∉ targetNames (size n) := by
  intro h
  have upper := ((targetNames_exact ..).mp h).2
  unfold sourceName at upper
  omega

private theorem quiet_exterior (n : Nat) : Exterior n (quiet n) := by
  intro e he v hv
  simp only [quiet, List.mem_cons, List.mem_map] at he
  rcases he with rfl | rfl | ⟨i, hi, rfl⟩
  · simp [pin] at hv
    subst v
    apply off_low
    unfold size
    omega
  · simp [pin] at hv
    subst v
    apply off_low
    unfold size
    omega
  · simp [pin] at hv
    subst v
    exact off_low (guard_lt (List.mem_range.mp hi)).2.2

theorem exterior_holds {n : Nat} {outer : Rows} {b a : Nat → Bool}
    (ext : Exterior n outer) (off : Cofactor.AgreesOutside (targetNames (size n)) b a) :
    outer.Holds b ↔ outer.Holds a := by
  have each (e : AffineEquation Nat) (he : e ∈ outer) : e.Holds b ↔ e.Holds a := by
    have maps : e.vars.map b = e.vars.map a := List.map_congr_left fun v hv => off v (ext e he v hv)
    unfold AffineEquation.Holds
    rw [maps]
  exact ⟨fun h e he => (each e he).mp (h e he), fun h e he => (each e he).mpr (h e he)⟩

private theorem guards_separate {n : Nat} {b : Nat → Bool} (top : (topology n).Holds b)
    (model : (board (size n)).eval b = true) : Separate n b := by
  obtain ⟨different, links⟩ := (topology_exact n b).mp top
  intro i hi active
  obtain ⟨ha, hb, _⟩ := guard_lt hi
  have demand := (board_exact (size n) b).mp model
  obtain ⟨ea, eb⟩ := links i hi
  rw [demand _ ha active.1] at ea
  rw [demand _ hb active.2] at eb
  have same : ∀ x y : Bool, true = !(x ^^ y) → x = y := by decide
  exact different ((same _ _ ea).trans (same _ _ eb))

private def targetValue (a : Nat → Bool) (v : Nat) : Bool :=
  if v = 0 then false
  else if v = 1 then true
  else if (v-2)%3 = 0 then !(a (right ((v-2)/3))) else a (right ((v-2)/3))

def rebuild (n : Nat) (a : Nat → Bool) (v : Nat) : Bool :=
  if v ∈ targetNames (size n) then targetValue a (v-size n) else a v

theorem rebuild_off (n : Nat) (a : Nat → Bool) :
    Cofactor.AgreesOutside (targetNames (size n)) (rebuild n a) a :=
  fun _ off => ite_eq_right off

private theorem read_target (n : Nat) (a : Nat → Bool) {v : Nat} (hv : v < size n) :
    rebuild n a (size n+v) = targetValue a v := by
  have yes := (targetNames_exact (size n) (size n+v)).mpr (by omega)
  simp [rebuild, yes]

private theorem at_left (a : Nat → Bool) (i : Nat) : targetValue a (left i) = !(a (right i)) := by
  have d : (left i-2)/3 = i := by unfold left; omega
  have r : (left i-2)%3 = 0 := by unfold left; omega
  have n0 : left i ≠ 0 := by unfold left; omega
  have n1 : left i ≠ 1 := by unfold left; omega
  simp [targetValue, n0, n1, d, r]

private theorem at_right (a : Nat → Bool) (i : Nat) : targetValue a (right i) = a (right i) := by
  have d : (right i-2)/3 = i := by unfold right; omega
  have r : (right i-2)%3 ≠ 0 := by unfold right; omega
  have n0 : right i ≠ 0 := by unfold right; omega
  have n1 : right i ≠ 1 := by unfold right; omega
  simp [targetValue, n0, n1, d, r]

private theorem at_middle (a : Nat → Bool) (i : Nat) : targetValue a (middle i) = a (right i) := by
  have d : (middle i-2)/3 = i := by unfold middle; omega
  have r : (middle i-2)%3 ≠ 0 := by unfold middle; omega
  have n0 : middle i ≠ 0 := by unfold middle; omega
  have n1 : middle i ≠ 1 := by unfold middle; omega
  simp [targetValue, n0, n1, d, r]

private theorem low_or_path {n v : Nat} (hv : v < size n) :
    v = 0 ∨ v = 1 ∨ ∃ i < n, v = left i ∨ v = right i ∨ v = middle i := by
  by_cases small : v < 2
  · omega
  · let i := (v-2)/3
    have q : v = 3*i+2 ∨ v = 3*i+3 ∨ v = 3*i+4 := by dsimp [i]; omega
    unfold size at hv
    exact .inr (.inr ⟨i, by dsimp [i]; omega, q⟩)

theorem rebuild_topology (n : Nat) (a : Nat → Bool) : (topology n).Holds (rebuild n a) := by
  have h0 := read_target n a (v := 0) (by unfold size; omega)
  have h1 := read_target n a (v := 1) (by unfold size; omega)
  simp [targetValue] at h0 h1
  apply (topology_exact _ _).mpr
  refine ⟨by simp [h0, h1], ?_⟩
  intro i hi
  obtain ⟨hl, hr, hm⟩ := guard_lt hi
  rw [read_target n a hl, read_target n a hr, read_target n a hm, h0, h1,
    at_left, at_right, at_middle]
  cases a (right i) <;> decide

theorem rebuild_satisfies {n : Nat} {a : Nat → Bool}
    (silent : (quiet n).Holds a) (sep : Separate n a) :
    (board (size n)).eval (rebuild n a) = true := by
  apply (board_exact _ _).mpr
  intro v hv on
  have active : a v = true := (rebuild_off n a v (off_low hv)).symm.trans on
  obtain ⟨h0, h1, hm⟩ := (quiet_exact n a).mp silent
  rcases low_or_path hv with rfl | rfl | ⟨i, hi, rfl | rfl | rfl⟩
  · simp [h0] at active
  · simp [h1] at active
  · rw [read_target n a hv, at_left]
    cases r : a (right i)
    · rfl
    · exact (sep i hi ⟨active, r⟩).elim
  · rw [read_target n a hv, at_right]
    exact active
  · simp [hm i hi] at active

theorem projection {n : Nat} {outer : Rows} (ext : Exterior n outer) (a : Nat → Bool) :
    ((outer ++ quiet n : Rows).Holds a ∧ Separate n a) ↔
      ∃ b, Cofactor.AgreesOutside (targetNames (size n)) b a ∧
        (assemble n outer).1.Holds b ∧ (assemble n outer).2.eval b = true := by
  have law (b : Nat → Bool) :
      (assemble n outer).1.Holds b ↔ (outer ++ quiet n : Rows).Holds b ∧ (topology n).Holds b := by
    simp only [assemble]
    rw [← List.append_assoc, holds_append]
  have onlyOuter : Exterior n (outer ++ quiet n : Rows) := by
    intro e he
    rcases List.mem_append.mp he with h | h
    · exact ext e h
    · exact quiet_exterior n e h
  constructor
  · rintro ⟨h, sep⟩
    have off := rebuild_off n a
    have both := (exterior_holds onlyOuter off).mpr h
    exact ⟨rebuild n a, off, (law _).mpr ⟨both, rebuild_topology n a⟩,
      rebuild_satisfies ((holds_append ..).mp h).2 sep⟩
  · rintro ⟨b, off, aff, cnf⟩
    obtain ⟨outerB, top⟩ := (law b).mp aff
    refine ⟨(exterior_holds onlyOuter off).mp outerB, ?_⟩
    have sep := guards_separate top cnf
    intro i hi
    obtain ⟨hl, hr, _⟩ := guard_lt hi
    rw [← off _ (off_low hl), ← off _ (off_low hr)]
    exact sep i hi

theorem mixed_exact {n : Nat} {outer : Rows} (ext : Exterior n outer) :
    Satisfiable (assemble n outer) ↔ ∃ a, (outer ++ quiet n : Rows).Holds a ∧ Separate n a := by
  constructor
  · rintro ⟨a, rows, ordinary⟩
    exact ⟨a, (projection ext a).mpr ⟨a, fun _ _ => rfl, rows, ordinary⟩⟩
  · rintro ⟨a, out⟩
    obtain ⟨b, _, rows, ordinary⟩ := (projection ext a).mp out
    exact ⟨b, rows, ordinary⟩

#print axioms topology_exact
#print axioms rebuild_topology
#print axioms rebuild_satisfies
#print axioms projection
#print axioms mixed_exact

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths
