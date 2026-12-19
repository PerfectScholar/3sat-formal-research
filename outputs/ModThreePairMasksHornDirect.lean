import ModThreePairMasksHornTernary

namespace CanonicalResidual.ModThreeDense.PairMasks.Prime.Threshold

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.Cofactor.HornBlock
open CoordinateMasks (active)

set_option maxHeartbeats 1800000
set_option maxRecDepth 16500

private theorem meet_short {n : Nat} {r : Row} (size : r.coeffs.length = n)
    (cap : (support r).length ≤ 1) (m : Nat → Bool) : MeetClosed n r m := by
  rw [meet_iff_nearTop size]
  intro a bad i hi j hj _ _
  cases h : support r with
  | nil => simp [h] at hi
  | cons s tail =>
    cases tail with
    | nil =>
      have left : i = s := by simpa [h] using hi
      have right : j = s := by simpa [h] using hj
      exact left.trans right.symm
    | cons t ts => simp [h] at cap

private theorem meet_two {n : Nat} {r : Row} (size : r.coeffs.length = n) {i j : Nat}
    (shape : support r = [i,j]) (m : Nat → Bool) :
    MeetClosed n r m ↔ value r (seed n m) ≠ 2 := by
  rw [meet_iff_nearTop size]
  have distinct : i ≠ j := by simpa [shape] using support_nodup r
  constructor
  · intro near bad
    exact distinct (near m bad i (by simp [shape]) j (by simp [shape]) rfl rfl)
  · intro admissible a bad p hp q hq apo aqo
    by_contra off
    have agree : ∀ k ∈ support r,a k = m k := by
      simp only [shape,List.mem_cons,List.not_mem_nil,or_false] at hp hq
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
      · contradiction
      · simpa [shape] using And.intro apo aqo
      · simpa [shape] using And.intro aqo apo
      · contradiction
    exact admissible ((value_congr size agree).symm.trans bad)

def pins (r : Row) (flip : Bool) : CNF Nat :=
  (support r).map (fun i => [(i,if flip then !plusMask r i else plusMask r i)])

def ternary (r : Row) : CNF Nat :=
  if basePlus r == 0 then pins r false else if basePlus r == 1 then pins r true else [[]]

def directRow (r : Row) : CNF Nat :=
  match support r with
  | [] | [_] => []
  | [_,_] => PairMasks.rowsFor r
  | [_,_,_] => ternary r
  | _ => [[]]

def directChecks (rows : System) : CNF Nat := rows.flatMap directRow

private theorem pins_exact (r : Row) (flip : Bool) (m : Nat → Bool) :
    (pins r flip).eval m = true ↔ ∀ i ∈ support r,m i = (if flip then !plusMask r i else plusMask r i) := by
  simp [pins,CNF.eval_eq_true_iff,Clause.eval_cons,Clause.eval_nil]

private theorem ternary_exact {n : Nat} {r : Row} (size : r.coeffs.length = n)
    {i j k : Nat} (shape : support r = [i,j,k]) (m : Nat → Bool) :
    (ternary r).eval m = true ↔ MeetClosed n r m := by
  rw [ternary_orientation_iff size shape]
  by_cases zero : basePlus r = 0
  · simp [ternary,zero,pins_exact]
  · by_cases one : basePlus r = 1
    · simp [ternary,one,pins_exact]
    · simp [ternary,zero,one,CNF.eval_cons,Clause.eval_nil]

theorem directRow_exact {n : Nat} {r : Row} (size : r.coeffs.length = n) (m : Nat → Bool) :
    (directRow r).eval m = true ↔ MeetClosed n r m := by
  cases eq : support r with
  | nil =>
    have closed := meet_short size (by simp [eq]) m
    simp [directRow,eq,closed]
  | cons i rest =>
    rcases rest with _ | ⟨j,_ | ⟨k,_ | ⟨l,tail⟩⟩⟩
    · have closed := meet_short size (by simp [eq]) m
      simp [directRow,eq,closed]
    · have bound : (active r.coeffs 0).length ≤ 2 := by
        have small : (support r).length ≤ 2 := by simp [eq]
        simpa [support] using small
      simpa only [directRow,eq,meet_two size eq] using rowsFor_eval size (decide_eq_true bound) m
    · simpa only [directRow,eq] using ternary_exact size eq m
    · have closed := wide_not_meet size (by simp [eq]) m
      simp [directRow,eq,closed,CNF.eval_cons,Clause.eval_nil]

theorem directRow_width (r : Row) : ∀ c ∈ directRow r,c.length ≤ 2 := by
  intro c hc
  cases eq : support r with
  | nil => simp [directRow,eq] at hc
  | cons i rest =>
    rcases rest with _ | ⟨j,_ | ⟨k,_ | ⟨l,tail⟩⟩⟩
    · simp [directRow,eq] at hc
    · exact rowsFor_width r c (by simpa [directRow,eq] using hc)
    · have used : c ∈ ternary r := by simpa [directRow,eq] using hc
      have cap (b : Bool) (h : c ∈ pins r b) : c.length ≤ 2 := by
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
        simp
      unfold ternary at used
      split at used
      · exact cap false used
      · split at used
        · exact cap true used
        · simp_all
    · simp [directRow,eq] at hc
      simp [hc]

theorem directChecks_exact {n : Nat} {rows : System} (size : Width n rows) (m : Nat → Bool) :
    (directChecks rows).eval m = true ↔ ∀ r ∈ rows,MeetClosed n r m := by
  rw [directChecks,CNF.eval_flatMap_eq_true_iff]
  exact forall₂_congr fun r hr => directRow_exact (size r hr) m

theorem directChecks_width (rows : System) : ∀ c ∈ directChecks rows,c.length ≤ 2 := by
  intro c hc
  obtain ⟨r,_,used⟩ := List.mem_flatMap.mp hc
  exact directRow_width r c used

theorem direct_negative {n : Nat} {rows : System} (size : Width n rows)
    (miss : TwoSAT.solve (directChecks rows) = false) : solveRows rows = none := by
  cases result : solveRows rows with
  | none => rfl
  | some b =>
    obtain ⟨f,compiled,_⟩ := Option.bind_eq_some_iff.mp result
    obtain ⟨m,yes⟩ := (solveRows_available size compiled).mp (by simp [result])
    have passed := (TwoSAT.solve_eq_true_iff _).mpr ⟨directChecks_width rows,m,(directChecks_exact size m).mpr yes⟩
    rw [miss] at passed
    contradiction

end CanonicalResidual.ModThreeDense.PairMasks.Prime.Threshold
