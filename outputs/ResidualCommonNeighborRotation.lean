import ResidualCommonNeighborCirculantCoverage
import ResidualCommonNeighborBinaryNative

namespace CanonicalResidual.SettledCutBarriers.CommonNeighbors

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.NAE.LowOccurrence (Formula)
open CanonicalResidual.NAE.LowOccurrence.PrefixAutarky (pairRows)

set_option maxRecDepth 23000
set_option maxHeartbeats 13000000

theorem no_odd_stride_coloring {n stride length : Nat} (positive : 0 < n) (odd : length % 2 = 1)
    (closed : n ∣ stride*length) :
    ¬ ∃ a : Nat → Bool,∀ i < n,a ((i+stride)%n) = !a i := by
  rintro ⟨a,diff⟩
  have walk (k : Nat) : a ((stride*k)%n) = if k%2=0 then a 0 else !a 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have step := diff ((stride*k)%n) (Nat.mod_lt _ positive)
      rw [Nat.mod_add_mod] at step
      rw [Nat.mul_succ,step,ih]
      have parity : (k+1)%2 = 0 ↔ k%2 ≠ 0 := by omega
      by_cases b : k%2 = 0 <;> simp [parity,b]
  have finish := walk length
  rw [Nat.mod_eq_zero_of_dvd closed,odd] at finish
  cases h : a 0 <;> simp [h] at finish


def rotateOne (r : Clause Nat) : Clause Nat := r.drop 1 ++ r.take 1

def rotated (n : Nat) : Formula := (circulant n).map rotateOne

theorem rotation_presentation (n : Nat) : Presentation (Function.Embedding.refl Nat) (circulant n) (rotated n) := by
  have perm (r : Clause Nat) : (r.relabel (Function.Embedding.refl Nat)).Perm (rotateOne r) := by
    have unchanged : r.relabel (Function.Embedding.refl Nat) = r := by
      unfold Clause.relabel
      calc
        _ = r.map id := List.map_congr_left (fun l _ => by cases l; rfl)
        _ = r := by simp
    rw [unchanged]
    exact (List.Perm.of_eq (List.take_append_drop 1 r).symm).trans List.perm_append_comm
  refine ⟨fun r hr => ⟨rotateOne r,List.mem_map_of_mem hr,perm r⟩,?_⟩
  intro s hs
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
  exact ⟨r,hr,perm r⟩

private theorem rotated_pair_rows {n i : Nat} (hi : i < n) (b : Bool) :
    [((i+1)%n,b),((i+3)%n,b)] ∈ pairRows (rotated n) := by
  have row : [(i,b),((i+1)%n,b),((i+3)%n,b)] ∈ circulant n := by
    have hs : signed b (span n i) ∈ circulant n := by
      cases b
      · exact negative_row hi (keeps_iff.mpr (fun _ _ => List.not_mem_nil))
      · simpa [circulant,trim] using (positive_row (pins := []) hi)
    simpa [signed,span,offsets,Nat.mod_eq_of_lt hi] using hs
  exact List.mem_map_of_mem (f := List.take 2) (List.mem_map_of_mem (f := rotateOne) row)

theorem rotated_prefix_none {n : Nat} (wide : 14 ≤ n) (odd : n%4 = 2) : prefixProbe (rotated n) = none := by
  have width : ∀ r ∈ pairRows (rotated n), r.length ≤ 2 := by
    intro r member
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp member
    simp
  have stop : TwoSAT.solve (pairRows (rotated n)) ≠ true := by
    intro solved
    obtain ⟨a,model⟩ := (CanonicalResidual.PhaseEnvelopes.twoSAT_correct width).mp solved
    have edge (u : Nat) (hu : u < n) : a ((u+2)%n) = !a u := by
      let i := back n u 1
      have hi : i < n := Nat.mod_lt _ (by omega)
      have hu' : (i+1)%n = u := back_position (by omega) hu (by decide)
      have jump : i+1 ≡ u [MOD n] := hu'.trans (Nat.mod_eq_of_lt hu).symm
      have hv := jump.add_right 2
      change (i+1+2)%n = (u+2)%n at hv
      rw [Nat.add_assoc] at hv
      have both (b : Bool) : Clause.eval a [(u,b),((u+2)%n,b)] = true := by
        have member := rotated_pair_rows hi b
        rw [hu',hv] at member
        exact (CNF.eval_eq_true_iff ..).mp model _ member
      have yes := both true
      have no := both false
      cases bu : a u <;> cases bv : a ((u+2)%n) <;>
        simp_all [Clause.eval_cons,Clause.eval_nil,Literal.eval]
    apply (no_odd_stride_coloring (n := n) (stride := 2) (length := n/2) (by omega) (by omega) ?_) ⟨a,edge⟩
    rw [show 2*(n/2) = n by omega]
  exact ite_eq_right stop

theorem rotated_probe_recovers {n : Nat} (wide : 14 ≤ n) (odd : n%4 = 2) :
    prefixProbe (rotated n) = none ∧ probe (rotated n) = some true :=
  ⟨rotated_prefix_none wide odd,circulant_presentation_probe wide (by omega) (rotation_presentation n)⟩

theorem solve_circulant_presentation {n : Nat} (tailCap : Nat) (wide : 14 ≤ n) (even : n%2 = 0)
    {ren : Nat ↪ Nat} {f : Formula} (layout : Presentation ren (circulant n) f) :
    solve tailCap f = some true := by
  simp [solve,circulant_presentation_probe wide even layout]

private def pinned : Formula :=
  [[(0,true),(1,true),(2,true)],[(0,true),(1,true),(3,true)],
   [(0,false)],[(1,false)],[(2,true)],[(3,true)]]

theorem forced_third_literals_escape :
    score pinned 0 1 = 2 ∧ score pinned 0 2 = 1 ∧ score pinned 1 2 = 1 ∧
    probe pinned = none ∧ pinned.Satisfiable := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    ⟨fun v => decide (2 ≤ v),by decide +kernel⟩⟩

#print axioms no_odd_stride_coloring
#print axioms rotated_prefix_none
#print axioms rotated_probe_recovers
#print axioms solve_circulant_presentation
#print axioms forced_third_literals_escape

end CanonicalResidual.SettledCutBarriers.CommonNeighbors
