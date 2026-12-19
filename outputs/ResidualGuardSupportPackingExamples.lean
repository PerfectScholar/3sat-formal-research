import ResidualGuardSupportPackingNative

namespace CanonicalResidual.GuardSupport.Packing

open Cslib.Logic.PL Cslib.Complexity

def square : CNF Nat :=
  [[(0,true),(1,true)], [(1,true),(2,true)], [(2,true),(3,true)], [(3,true),(0,true)]]

def triangle : CNF Nat :=
  [[(0,true),(1,true)], [(1,true),(2,true)], [(2,true),(0,true)]]

def sixCycle : CNF Nat :=
  [[(0,true),(1,true)], [(1,true),(2,true)], [(2,true),(3,true)],
   [(3,true),(4,true)], [(4,true),(5,true)], [(5,true),(0,true)]]

theorem square_no_single : chooseOne square = none := by decide +kernel

theorem square_two_seeds : reduce square = ([], [(0,true),(2,true)]) := by decide +kernel

theorem square_minimum : ∀ s : Finset (Literal Nat), Covers square s → 2 ≤ s.card := by
  have h := (closed_minimum (congrArg Prod.fst square_two_seeds)).2.2
  simpa [square_two_seeds] using h

private def sixPicks : List (Pick (Literal Nat)) :=
  [([(0,true),(1,true)], (0,true)), ([(2,true),(3,true)], (2,true)), ([(4,true),(5,true)], (4,true))]

theorem sixCycle_fixed : reduce sixCycle = (sixCycle, []) := by decide +kernel

theorem sixCycle_three_valid : Valid sixCycle sixPicks := by
  refine ⟨by simp [sixPicks], ?_, ?_, by decide +kernel⟩
  · intro q used
    simp [sixPicks] at used
    rcases used with rfl | rfl | rfl <;> decide +kernel
  · simp [sixPicks, List.pairwise_cons, DisjointRows]

theorem sixCycle_minimum (k : Nat) : Within sixCycle k ↔ 3 ≤ k := by
  have eq := remove_exact sixCycle_three_valid k
  have empty : remaining sixCycle sixPicks = [] := by decide +kernel
  rw [empty] at eq
  refine eq.trans ⟨fun h => h.1, fun cap => ⟨cap, ?_⟩⟩
  exact ⟨∅, by simp [Covers], by simp⟩

theorem triangle_fixed : reduce triangle = (triangle, []) := by decide +kernel

private theorem triangle_rows_overlap (r s : Clause Nat) (hr : r ∈ triangle) (hs : s ∈ triangle) :
    overlaps r s = true := by
  simp [triangle] at hr hs
  rcases hr with rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl <;> decide +kernel

theorem triangle_no_batch {ps : List (Pick (Literal Nat))} (valid : Valid triangle ps) : False := by
  have missing : choose triangle = none := by decide +kernel
  have size := no_small_batch missing valid
  cases ps with
  | nil => simp at size
  | cons p rest =>
    cases rest with
    | nil => simp at size
    | cons q tail =>
      have hd := (List.pairwise_cons.mp valid.apart).1 q (by simp)
      have rowP := (valid.inFormula p List.mem_cons_self).1
      have rowQ := (valid.inFormula q (by simp)).1
      obtain ⟨x, left, right⟩ := (overlaps_iff ..).mp (triangle_rows_overlap p.1 q.1 rowP rowQ)
      exact hd x left right

theorem triangle_minimum : Within triangle 2 ∧ ¬ Within triangle 1 := by
  constructor
  · exact ⟨{(0,true),(1,true)}, (scan_exact triangle [(0,true),(1,true)]).mp (by decide +kernel), by decide⟩
  · rintro ⟨s, hit, cap⟩
    obtain ⟨p, _, seen⟩ := hit [(0,true),(1,true)] (by simp [triangle])
    have count : s.card = 1 := Nat.le_antisymm cap (Finset.card_pos.mpr ⟨p,seen⟩)
    obtain ⟨q,rfl⟩ := Finset.card_eq_one.mp count
    have one (r : Clause Nat) (hr : r ∈ triangle) : q ∈ r := by
      obtain ⟨x, inside, chosen⟩ := hit r hr
      exact (Finset.mem_singleton.mp chosen) ▸ inside
    have x := one [(0,true),(1,true)] (by simp [triangle])
    have y := one [(1,true),(2,true)] (by simp [triangle])
    have z := one [(2,true),(0,true)] (by simp [triangle])
    rcases List.mem_cons.mp x with first | second
    · rw [first] at y
      simp at y
    · rw [List.mem_singleton.mp second] at z
      simp at z

theorem triangle_reports_unknown : solve (triangle,2) = none := by decide +kernel

theorem source_membership_detected : probeThree [[(0,true),(1,true)]] = some true := by decide +kernel

theorem source_contradiction_detected : probeThree [[(0,false)],[(0,true)]] = some false := by decide +kernel

def fourSigns : CNF Nat :=
  [[(0,false),(1,false)], [(0,false),(1,true)], [(0,true),(1,false)], [(0,true),(1,true)]]

theorem fourSigns_unsatisfiable : fourSigns ∉ ThreeSAT := by
  rintro ⟨_, a, ok⟩
  cases x : a 0 <;> cases y : a 1 <;>
    simp [fourSigns, CNF.eval_cons, Clause.eval_cons, Literal.eval, x, y] at ok

theorem fourSigns_reports_unknown : probeThree fourSigns = none := by decide +kernel

end CanonicalResidual.GuardSupport.Packing

#print axioms CanonicalResidual.GuardSupport.Packing.square_minimum
#print axioms CanonicalResidual.GuardSupport.Packing.triangle_no_batch
