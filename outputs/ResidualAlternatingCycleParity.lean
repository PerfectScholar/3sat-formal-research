import ResidualConditionalPairAffineHullNative
import ResidualConditionalPairAffineHullWitness

/-! On a path, adjacent-pair flips generate every even assignment.
Preserving the exterior in this statement also handles an unconstrained
guard and labels outside the ring. -/
namespace CanonicalResidual.AlternatingCycleParity

open Cslib.Logic.PL
open CanonicalResidual.OppositeBinaryBalance (Assignment Equations)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram

set_option maxRecDepth 9000
set_option maxHeartbeats 2600000

def edgeBit (u v : Nat) : Assignment := fun p => (p == u) || (p == v)

def clear (start count : Nat) (a : Assignment) : Assignment :=
  fun p => if start ≤ p ∧ p < start+count then false else a p

def intervalParity (start count : Nat) (a : Assignment) : Bool :=
  ((List.range' start count).map a).sum

abbrev zero : Assignment := fun _ => false

private theorem pair_bit_left (u v : Nat) : edgeBit u v u = true := by
  simp [edgeBit]

private theorem pair_bit_right (u v : Nat) : edgeBit u v v = true := by
  simp [edgeBit]

private theorem pair_bit_away {u v w : Nat} (hu : w ≠ u) (hv : w ≠ v) :
    edgeBit u v w = false := by
  simp [edgeBit,hu,hv]

private def flipped (u v : Nat) (a : Assignment) : Assignment :=
  fun p => a p + edgeBit u v p

private theorem flipped_holds {B : Equations} {a : Assignment} {u v : Nat}
    (ha : B.Holds a) (zeroOn : B.Holds zero) (pairOn : B.Holds (edgeBit u v)) :
    B.Holds (flipped u v a) := by
  have h := Support.twist_holds ha zeroOn pairOn
  have same : Support.twist a zero (edgeBit u v) = flipped u v a := by
    funext p
    change a p + false + edgeBit u v p = a p + edgeBit u v p
    cases a p <;> simp [Bool.add_eq_xor]
  exact same ▸ h

private theorem flipped_twice (u v : Nat) (a : Assignment) :
    flipped u v (flipped u v a) = a := by
  funext p
  cases ah : a p <;> cases ph : edgeBit u v p <;> simp [flipped,Bool.add_eq_xor,ah,ph]

private theorem intervalParity_cons (s k : Nat) (a : Assignment) :
    intervalParity s (k+1) a = a s + intervalParity (s+1) k a := by
  simp [intervalParity,List.range'_succ]

private theorem suffix_even {s k : Nat} {a : Assignment}
    (even : intervalParity s (k+2) a = false) :
    intervalParity (s+1) (k+1) (if a s then flipped s (s+1) a else a) = false := by
  cases h : a s
  · simpa [intervalParity_cons,h,Bool.zero_eq_false,Bool.add_eq_xor] using even
  have tail : intervalParity (s+2) k (flipped s (s+1) a) = intervalParity (s+2) k a := by
    unfold intervalParity
    congr 1
    apply List.map_congr_left
    intro v hv
    have range := List.mem_range'.mp hv
    rw [flipped,pair_bit_away (by omega) (by omega)]
    simp [Bool.add_eq_xor]
  rw [intervalParity_cons,intervalParity_cons,h] at even
  simp only [ite_true,intervalParity_cons,tail,flipped,pair_bit_right]
  cases value : a (s+1) <;> cases total : intervalParity (s+1+1) k a <;>
    simp_all [Bool.add_eq_xor,Nat.add_assoc]

private theorem clear_tail (s k : Nat) (a : Assignment) :
    clear (s+1) (k+1) (if a s then flipped s (s+1) a else a) = clear s (k+2) a := by
  funext v
  by_cases suffix : s+1 ≤ v ∧ v < s+1+(k+1)
  · have old : s ≤ v ∧ v < s+(k+2) := by omega
    simp [clear,suffix,old]
  · by_cases head : v = s
    · subst v
      have inside : s ≤ s ∧ s < s+(k+2) := by omega
      simp only [clear,ite_eq_right suffix,ite_eq_left inside]
      cases bit : a s <;> simp [bit,flipped,pair_bit_left,Bool.add_eq_xor]
    · have outside : ¬ (s ≤ v ∧ v < s+(k+2)) := by omega
      have away : v ≠ s+1 := by
        intro atNext
        apply suffix
        omega
      simp only [clear,ite_eq_right suffix,ite_eq_right outside]
      cases a s <;> simp [flipped,pair_bit_away head away,Bool.add_eq_xor]

theorem generated_by_adjacent {B : Equations} (zeroOn : B.Holds zero) (count start : Nat)
    (a : Assignment) (base : B.Holds (clear start count a))
    (pairOn : ∀ i,start ≤ i → i+1 < start+count → B.Holds (edgeBit i (i+1)))
    (even : intervalParity start count a = false) : B.Holds a := by
  induction count generalizing start a with
  | zero =>
    have eq : clear start 0 a = a := by
      funext v
      exact ite_eq_right (by omega)
    exact eq ▸ base
  | succ k ih =>
    cases k with
    | zero =>
      have val : a start = false := by
        simpa [intervalParity,Bool.zero_eq_false,Bool.add_eq_xor] using even
      have eq : clear start 1 a = a := by
        funext v
        by_cases h : start ≤ v ∧ v < start+1
        · have same : v = start := by omega
          rw [clear,ite_eq_left h,same,val]
        · exact ite_eq_right h
      exact eq ▸ base
    | succ k =>
      let tail := if a start then flipped start (start+1) a else a
      have stays : B.Holds (clear (start+1) (k+1) tail) := by
        rw [show clear (start+1) (k+1) tail = clear start (k+2) a from clear_tail start k a]
        exact base
      have tailEven : intervalParity (start+1) (k+1) tail = false := suffix_even even
      have built := ih (start+1) tail stays (fun i lo hi => pairOn i (by omega) (by omega)) tailEven
      cases bit : a start
      · simpa [tail,bit] using built
      · have flippedOn : B.Holds (flipped start (start+1) a) := by simpa [tail,bit] using built
        have revertOn := flipped_holds flippedOn zeroOn (pairOn start (by omega) (by omega))
        rwa [flipped_twice] at revertOn

theorem missing_name_allows_completion {r : AffineEquation Nat} {s k : Nat} {v : Nat}
    (used : v ∈ List.range' s k) (missing : v ∉ r.vars)
    (entails : ∀ a : Assignment,intervalParity s k a = false → r.Holds a) :
    ∀ a : Assignment,r.Holds a := by
  classical
  intro a
  let rest := (List.range' s k).erase v
  let chosen := (rest.map a).sum
  let filled := Function.update a v chosen
  have ndup := List.nodup_range' (s := s) (n := k)
  have outside : v ∉ rest := fun h => ((List.Nodup.mem_erase_iff ndup).mp h).1 rfl
  have residual : rest.map filled = rest.map a := by
    apply List.map_congr_left
    intro w hw
    apply Function.update_of_ne
    intro h
    exact outside (by simpa [h] using hw)
  have perm : (List.range' s k).Perm (v :: rest) := List.perm_cons_erase used
  have even : intervalParity s k filled = false := by
    rw [intervalParity,(perm.map filled).sum_eq]
    simp only [List.map_cons,List.sum_cons,Function.update_self,filled]
    change chosen + (rest.map filled).sum = false
    rw [residual]
    change chosen + chosen = false
    cases chosen <;> decide
  have full := entails filled even
  have same : r.vars.map filled = r.vars.map a := by
    apply List.map_congr_left
    intro w hw
    apply Function.update_of_ne
    intro h
    exact missing (by simpa [h] using hw)
  simpa [AffineEquation.Holds,same] using full

theorem short_equation_is_taut {r : AffineEquation Nat} {s k : Nat}
    (small : r.vars.length < k)
    (entailed : ∀ a : Assignment,intervalParity s k a = false → r.Holds a) :
    ∀ a : Assignment,r.Holds a := by
  have hole : ∃ v ∈ List.range' s k,v ∉ r.vars := by
    by_contra! all
    have le := (List.nodup_range' (s := s) (n := k)).length_le_of_subset all
    rw [List.length_range'] at le
    omega
  obtain ⟨v,used,missing⟩ := hole
  exact missing_name_allows_completion used missing entailed

end CanonicalResidual.AlternatingCycleParity
