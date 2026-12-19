import ResidualAffineObservationRankPackets

/-! A rank potential pays for every phase when each surviving packet is rank-balanced. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned

open Cslib.Logic.PL Cslib.Complexity
open AffineClauseVolume (Query)
open ClosedComponentSqueeze (assignments assignments_count assignments_of_fits)
open ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge (mem_bitWords)

set_option maxHeartbeats 2600000
set_option maxRecDepth 13500

def phasePackets (q : Query) (cut : List Nat) (word : List Bool) : List Query :=
  Components.pieces (condition q (cutBasis q.1 cut) word)

def halfBalanced (k : Nat) (q : Query) (cut : List Nat) : Bool :=
  (assignments k (cutBasis q.1 cut)).all fun w =>
    (phasePackets q cut w).all fun p => decide (2 * observationRank p ≤ observationRank q)

theorem halfBalanced_exact {k : Nat} {q : Query} {cut : List Nat} :
    halfBalanced k q cut = true ↔ ∀ word ∈ assignments k (cutBasis q.1 cut),
      ∀ p ∈ phasePackets q cut word, 2 * observationRank p ≤ observationRank q := by
  simp only [halfBalanced,List.all_eq_true,decide_eq_true_eq]

private theorem sum_map_bound {α : Type} (xs : List α) {f g : α → Nat}
    (bound : ∀ x ∈ xs, f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simpa only [List.map_cons,List.sum_cons] using
      Nat.add_le_add (bound _ List.mem_cons_self) (ih fun y hy => bound y (List.mem_cons_of_mem x hy))

private theorem sum_map_mul {α : Type} (xs : List α) (f : α → Nat) (c : Nat) :
    (xs.map (fun x => c * f x)).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,Nat.mul_add,ih]

private theorem sum_map_const {α : Type} (xs : List α) (c : Nat) :
    (xs.map (fun _ => c)).sum = xs.length * c := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [Nat.add_mul,Nat.add_comm]

def powerMass (k : Nat) (ps : List Query) : Nat :=
  (ps.map fun p => observationRank p ^ (k+1)).sum

def phaseMass (k : Nat) (q : Query) (cut : List Nat) : Nat :=
  ((assignments k (cutBasis q.1 cut)).map fun word => powerMass k (phasePackets q cut word)).sum

/-- The parent power pays all child powers with an explicit remainder for the cut. -/
theorem phase_mass_credit (k : Nat) {q : Query} (live : XORSAT.Satisfiable q.1)
    {cut : List Nat} (inside : cut ⊆ q.2.distinctVars)
    (fit : rank q.1 cut ≤ k) (balanced : halfBalanced k q cut = true) :
    phaseMass k q cut + observationRank q ^ k * rank q.1 cut ≤ observationRank q ^ (k+1) := by
  let n := observationRank q
  let r := rank q.1 cut
  let words := assignments k (cutBasis q.1 cut)
  have rLe : r ≤ n := rank_mono_scope _ live inside
  have perWord (word : List Bool) (used : word ∈ words) :
      powerMass k (phasePackets q cut word) ≤ (n/2)^k * (n-r) := by
    have len : word.length = r := by
      dsimp only [words] at used
      rw [assignments_of_fits fit] at used
      exact (mem_bitWords _ _).mp used
    let ps := phasePackets q cut word
    have total : (ps.map observationRank).sum ≤ n-r := by
      have shrink := phase_pieces_rank live inside len
      change r + (ps.map observationRank).sum ≤ n at shrink
      omega
    calc
      powerMass k ps ≤ (ps.map (fun p => (n/2)^k * observationRank p)).sum := by
        apply sum_map_bound
        intro p hp
        have h := halfBalanced_exact.mp balanced word used p hp
        have small : observationRank p ≤ n/2 := by change 2 * observationRank p ≤ n at h; omega
        rw [Nat.pow_succ]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left small _)
      _ ≤ (n/2)^k * (n-r) := by rw [sum_map_mul]; exact Nat.mul_le_mul_left _ total
  have wordCount : words.length ≤ 2^k := by
    rw [assignments_count fit]
    exact Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) fit
  have powCap : (2 : Nat)^k * (n/2)^k ≤ n^k := by
    rw [← Nat.mul_pow]
    apply Nat.pow_le_pow_left
    omega
  have mass : phaseMass k q cut ≤ n^k * (n-r) := by
    calc
      _ ≤ words.length * ((n/2)^k * (n-r)) := by
        simpa only [phaseMass,sum_map_const] using
          (sum_map_bound (g := fun _ => (n/2)^k * (n-r)) words perWord)
      _ ≤ 2^k * ((n/2)^k * (n-r)) := Nat.mul_le_mul_right _ wordCount
      _ ≤ n^k * (n-r) := by
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ powCap
  change phaseMass k q cut + n^k * r ≤ n^(k+1)
  calc
    _ ≤ n^k * (n-r) + n^k * r := Nat.add_le_add_right mass _
    _ = n^(k+1) := by rw [← Nat.mul_add,Nat.sub_add_cancel rLe,Nat.pow_succ]

theorem phase_mass_strict (k : Nat) {q : Query} (live : XORSAT.Satisfiable q.1)
    {cut : List Nat} (inside : cut ⊆ q.2.distinctVars)
    (pos : 0 < rank q.1 cut) (fit : rank q.1 cut ≤ k) (balanced : halfBalanced k q cut = true) :
    phaseMass k q cut < observationRank q ^ (k+1) := by
  have positive := pos.trans_le (rank_mono_scope _ live inside)
  have credit : 0 < observationRank q ^ k * rank q.1 cut := Nat.mul_pos (Nat.pow_pos positive) pos
  have full := phase_mass_credit k live inside fit balanced
  omega


/-- Child packets with multiplicity across the independently considered phases. -/
def allPhasePackets (k : Nat) (q : Query) (cut : List Nat) : List Query :=
  (assignments k (cutBasis q.1 cut)).flatMap (phasePackets q cut)

theorem phase_mass_flat (k : Nat) (q : Query) (cut : List Nat) :
    powerMass k (allPhasePackets k q cut) = phaseMass k q cut := by
  let ws := assignments k (cutBasis q.1 cut)
  change powerMass k (ws.flatMap (phasePackets q cut)) = (ws.map fun w => powerMass k (phasePackets q cut w)).sum
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simpa only [List.flatMap_cons,powerMass,List.map_append,List.sum_append,List.map_cons,List.sum_cons] using
      congrArg (powerMass k (phasePackets q cut w) + ·) ih

/-- Count visits to positive-rank nodes, including leaves stopped by the chooser or fuel. -/
def rankVisits (k : Nat) (choose : Query → Option (List Nat)) : Nat → Query → Nat
  | 0,q => if 0 < observationRank q then 1 else 0
  | fuel+1,q =>
    if 0 < observationRank q then
      match choose q with
      | none => 1
      | some cut => 1 + ((allPhasePackets k q cut).map (rankVisits k choose fuel)).sum
    else 0

theorem rankVisits_le (k : Nat) (choose : Query → Option (List Nat))
    (certified : ∀ q cut, choose q = some cut → XORSAT.Satisfiable q.1 ∧
      cut ⊆ q.2.distinctVars ∧ 0 < rank q.1 cut ∧ rank q.1 cut ≤ k ∧ halfBalanced k q cut = true)
    (fuel : Nat) (q : Query) :
    rankVisits k choose fuel q ≤ observationRank q ^ (k+1) := by
  have one (q : Query) (pos : 0 < observationRank q) : 1 ≤ observationRank q ^ (k+1) := Nat.pow_pos pos
  induction fuel generalizing q with
  | zero =>
    by_cases pos : 0 < observationRank q
    · simpa only [rankVisits,ite_eq_left pos] using one q pos
    · simp [rankVisits,pos]
  | succ fuel ih =>
    by_cases pos : 0 < observationRank q
    · cases h : choose q with
      | none => simpa only [rankVisits,ite_eq_left pos,h] using one q pos
      | some cut =>
        obtain ⟨live,inside,nonzero,fit,good⟩ := certified q cut h
        have cost := phase_mass_strict k live inside nonzero fit good
        have lower : ((allPhasePackets k q cut).map (rankVisits k choose fuel)).sum ≤ phaseMass k q cut := by
          rw [← phase_mass_flat]
          exact sum_map_bound _ (fun p _ => ih p)
        simp only [rankVisits,ite_eq_left pos,h]
        omega
    · simp [rankVisits,pos]
end CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned