import ResidualAffineCoverGuardLinearStable

/-! Relative affine rank obeys a chain rule on compatible restrictions. -/
namespace CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineRelativeBasis (holds_append select select_exact select_minimal compact_append compact_minimal)
open GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.GuardBasis (compact compact_exact)

set_option maxRecDepth 11200
set_option maxHeartbeats 1500000

abbrev rank (base rows : Equations) : Nat := (select base rows).length

def Entails (base rows : Equations) : Prop :=
  ∀ a : Assignment,base.Holds a → rows.Holds a

private theorem compact_size_eq {x y : Equations} (live : XORSAT.Satisfiable x)
    (same : ∀ a : Assignment,x.Holds a ↔ y.Holds a) :
    (compact x).length = (compact y).length := by
  obtain ⟨a,on⟩ := live
  have other : XORSAT.Satisfiable y := ⟨a,(same a).mp on⟩
  exact Nat.le_antisymm
    (compact_minimal x (compact y) ⟨a,on⟩ (fun a => (compact_exact y a).trans (same a).symm))
    (compact_minimal y (compact x) other (fun a => (compact_exact x a).trans (same a)))

theorem chain {base h d : Equations} (live : XORSAT.Satisfiable (d ++ (h ++ base))) :
    rank base h + rank (h ++ base) d = rank base d + rank (d ++ base) h := by
  have all : XORSAT.Satisfiable ((base ++ h) ++ d) := by
    obtain ⟨a,on⟩ := live
    exact ⟨a,by simp only [holds_append] at on ⊢; tauto⟩
  have equal := compact_size_eq (y := (base ++ d) ++ h) all (fun a => by
    simp only [holds_append]
    tauto)
  rw [compact_append (base ++ h),compact_append (base ++ d),List.length_append,List.length_append,
    compact_append base h,compact_append base d,List.length_append,List.length_append] at equal
  have congr_rank (x y : Equations) (live : XORSAT.Satisfiable (y ++ (x ++ base))) :
      rank (base ++ x) y = rank (x ++ base) y := by
    have flipped : XORSAT.Satisfiable (y ++ (base ++ x)) := by
      obtain ⟨a,on⟩ := live
      exact ⟨a,by simp only [holds_append] at on ⊢; tauto⟩
    have same (a : Assignment) : (base ++ x).Holds a ↔ (x ++ base).Holds a :=
      (holds_append ..).trans (and_comm.trans (holds_append ..).symm)
    exact Nat.le_antisymm
      (select_minimal _ _ _ flipped (fun a on => select_exact _ _ a ((same a).mp on)))
      (select_minimal _ _ _ live (fun a on => select_exact _ _ a ((same a).mpr on)))
  have rightLive : XORSAT.Satisfiable (h ++ (d ++ base)) := by
    obtain ⟨a,on⟩ := live
    exact ⟨a,by simp only [holds_append] at on ⊢; tauto⟩
  change rank (base ++ h) d + (rank base h + (compact base).length) =
    rank (base ++ d) h + (rank base d + (compact base).length) at equal
  rw [congr_rank h d live,congr_rank d h rightLive] at equal
  omega

theorem rank_drop_le {base h d : Equations} (live : XORSAT.Satisfiable (d ++ (h ++ base))) :
    rank base d ≤ rank base h + rank (h ++ base) d := by
  have eq := chain live
  omega

theorem rank_zero_iff {base rows : Equations} (live : XORSAT.Satisfiable (rows ++ base)) :
    rank base rows = 0 ↔ Entails base rows := by
  constructor
  · intro zero a on
    have nil : select base rows = [] := List.length_eq_zero_iff.mp zero
    exact (select_exact base rows a on).mp (by simp [nil,AffineSystem.Holds])
  · intro all
    have minimal := select_minimal base rows [] live (fun a on =>
      iff_of_true (by simp [AffineSystem.Holds]) (all a on))
    change rank base rows ≤ 0 at minimal
    omega

theorem rank_two_activation {base h d : Equations} (live : XORSAT.Satisfiable (d ++ (h ++ base)))
    (initial : rank base d = 3) (small : rank base h ≤ 2) :
    rank (h ++ base) d ≤ 1 ↔ rank base h = 2 ∧ Entails (d ++ base) h := by
  have eq := chain live
  have reverseLive : XORSAT.Satisfiable (h ++ (d ++ base)) := by
    obtain ⟨a,on⟩ := live
    exact ⟨a,by simp only [holds_append] at on ⊢; tauto⟩
  rw [← rank_zero_iff reverseLive]
  omega

theorem rank_one_guard_stable {q : AffineCoverLeaf.Query} {h : Equations}
    (large : ∀ d ∈ q.2, 3 ≤ rank q.1 d) (thin : rank q.1 h ≤ 1) :
    AffineCoverClosure.Stable q.2 (h ++ q.1) := by
  intro d used live
  have bound := rank_drop_le live
  have width := large d used
  change 1 < rank (h ++ q.1) d
  omega

theorem impossible_iff_inconsistent_of_stable {q : AffineCoverLeaf.Query} {h : Equations}
    (stable : AffineCoverClosure.Stable q.2 (h ++ q.1)) :
    impossible q h = true ↔ ¬ XORSAT.Satisfiable (h ++ q.1) := by
  let p : AffineCoverLeaf.Query := (h ++ q.1,q.2)
  have affineLive : XORSAT.Satisfiable (AffineCoverClosure.close p).1 ↔ XORSAT.Satisfiable p.1 := by
    constructor
    · rintro ⟨a,on⟩
      exact ⟨a,(AffineCoverClosure.round_invariants p p.2.length).1 a on⟩
    · rintro ⟨a,on⟩
      exact ⟨a,AffineCoverClosure.close_greatest p (fun _ h => h) stable a on⟩
  simpa only [impossible,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,XORSAT.solve_eq_true_iff] using not_congr affineLive

theorem any_guard_no_new_cut {q : AffineCoverLeaf.Query}
    (large : ∀ d ∈ q.2,3 ≤ rank q.1 d) (h : Equations) (a : Assignment) (on : q.1.Holds a) :
    (exclude q h).Holds a := by
  by_cases short : rank q.1 h ≤ 1
  · by_cases fail : impossible q h = true
    · have notBoth := (impossible_iff_inconsistent_of_stable (rank_one_guard_stable large short)).mp fail
      have off : ¬ h.Holds a := fun hh => notBoth ⟨a,(holds_append ..).mpr ⟨hh,on⟩⟩
      have proof := AffineCoverEnvelope.blockNeg_sound on off
      by_cases empty : (AffineCoverEnvelope.blockNeg q.1 h).isEmpty = true
      · simp [exclude,empty,AffineSystem.Holds]
      · simpa [exclude,empty,fail] using proof
    · simp [exclude,fail,AffineSystem.Holds]
  · have empty : AffineCoverEnvelope.blockNeg q.1 h = [] := by
      change ¬ (select q.1 h).length ≤ 1 at short
      rw [AffineCoverEnvelope.blockNeg]
      cases found : select q.1 h with
      | nil => simp [found] at short
      | cons r rest =>
        cases rest with
        | nil => simp [found] at short
        | cons s tail => rfl
    simp [exclude,empty,AffineSystem.Holds]

end CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction
