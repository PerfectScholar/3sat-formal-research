import ResidualAffinePhaseMaskSmallCoverage

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.Partial

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineClauseVolume (Bits Covered worlds mem_worlds nonempty_worlds)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors

set_option maxRecDepth 17500
set_option maxHeartbeats 4100000

noncomputable def potential (s : Finset Nat) (F : Equations) : Nat :=
  (2 * (worlds s F).card).log2

private theorem monotone_log {n m : Nat} (bound : n ≤ m) : n.log2 ≤ m.log2 := by
  by_cases zero : n = 0
  · subst n; simp
  · have pos : m ≠ 0 := fun h => zero (Nat.eq_zero_of_le_zero (h ▸ bound))
    exact (Nat.le_log2 pos).mpr ((Nat.log2_self_le zero).trans bound)

theorem potential_mono {s : Finset Nat} {F G : Equations}
    (keeps : ∀ a : Assignment,G.Holds a → F.Holds a) : potential s G ≤ potential s F := by
  have sub : worlds s G ⊆ worlds s F := fun _ ha => mem_worlds.mpr (keeps _ (mem_worlds.mp ha))
  exact monotone_log (Nat.mul_le_mul_left 2 (Finset.card_le_card sub))

theorem potential_bound (s : Finset Nat) (F : Equations) : potential s F ≤ s.card + 1 := by
  classical
  have total : Fintype.card (Bits s) = 2^s.card := by simp [Bits]
  have count : (worlds s F).card ≤ 2^s.card := (Finset.card_le_univ _).trans_eq total
  have bound : potential s F ≤ (2^(s.card+1)).log2 := by
    unfold potential
    rw [Nat.pow_succ,Nat.mul_comm (2^s.card) 2]
    exact monotone_log (Nat.mul_le_mul_left 2 count)
  simpa only [Nat.log2_two_pow] using bound

theorem potential_strict {s : Finset Nat} {F : Equations} {e : Eqn}
    (scope : Covered s F) (edge : Covered s [e]) (live : XORSAT.solve F = true)
    (fresh : AffineWidthTwo.implies (F,e) = false) :
    potential s (e :: F) < potential s F := by
  have pos := Finset.card_pos.mpr ((nonempty_worlds scope).mpr ((XORSAT.solve_eq_true_iff _).mp live))
  have choose : AffineRelativeBasis.select F [e] = [e] := by
    simp [AffineRelativeBasis.select,AffineRelativeBasis.step,fresh]
  have mass := SmallCoverage.mass_exact (D := [e]) (budget := 1) scope edge (by simp)
  cases status : XORSAT.solve (e :: F) with
  | false =>
    have empty : (worlds s (e::F)).card = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.not_nonempty_iff_eq_empty.mp
      rintro ⟨a,ha⟩
      have yes := (XORSAT.solve_eq_true_iff _).mpr ⟨_,mem_worlds.mp ha⟩
      rw [status] at yes
      contradiction
    unfold potential
    rw [empty]
    change 0 < (2 * (worlds s F).card).log2
    apply (Nat.le_log2 (by omega)).mpr
    omega
  | true =>
    have total : (worlds s F).card = 2 * (worlds s (e::F)).card := by
      simpa [SmallCoverage.mass,SmallCoverage.scale,status,choose] using mass
    have next : 2 * (worlds s (e::F)).card ≠ 0 := by omega
    unfold potential
    rw [total,Nat.log2_two_mul next]
    omega

#print axioms potential_mono
#print axioms potential_bound
#print axioms potential_strict
end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.Partial
