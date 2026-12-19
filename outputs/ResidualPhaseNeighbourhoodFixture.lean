import ResidualPhaseNeighbourhood
import ResidualPhaseRectangleFixture

namespace CanonicalResidual.PhaseJoin.Neighbourhood.Fixture

open Cslib.Logic.PL
open Rectangle (Pair)

private def parityCut : Rectangle.Cut := (Rectangle.Fixture.parityFactor,[0])

theorem parity_needs_two_states :
    (states (Rectangle.pairs parityCut)).length = 2 ∧
    Rectangle.isRectangle (Rectangle.pairs parityCut) = false := by decide +kernel

theorem parity_grouped (a : Nat → Bool) : eval (compile parityCut) a = evalFactor parityCut.1 a :=
  eval_compile parityCut a

private def leftCode (i : Nat) : CNF Nat := [[(2*i,true)]]
private def rightCode (i : Nat) : CNF Nat := [[(2*i+1,true)]]

private theorem left_injective : Function.Injective leftCode := by
  intro i j h
  simp only [leftCode,List.cons.injEq,Prod.mk.injEq,and_true] at h
  omega

private theorem right_injective : Function.Injective rightCode := by
  intro i j h
  simp only [rightCode,List.cons.injEq,Prod.mk.injEq,and_true] at h
  omega

def diagonal (n : Nat) : List Pair := (List.range n).map fun i => (leftCode i,rightCode i)

theorem diagonal_pair {n i j : Nat} : (leftCode i,rightCode j) ∈ diagonal n ↔ i < n ∧ i = j := by
  simp only [diagonal,List.mem_map,List.mem_range,Prod.mk.injEq,left_injective.eq_iff,right_injective.eq_iff]
  exact ⟨fun ⟨k,hk,hi,hj⟩ => ⟨hi ▸ hk,hi.symm.trans hj⟩,fun ⟨h,rfl⟩ => ⟨i,h,rfl,rfl⟩⟩

def diagonalCut (n : Nat) : Rectangle.Cut :=
  (([],(List.range n).map fun i => leftCode i ++ rightCode i),(List.range n).map fun i => 2*i)

theorem diagonal_realized (n : Nat) : Rectangle.pairs (diagonalCut n) = diagonal n := by
  simp only [diagonalCut,Rectangle.pairs,List.map_map,diagonal]
  apply List.map_congr_left
  intro i hi
  have even : 2*i ∈ (List.range n).map (fun j => 2*j) := List.mem_map.mpr ⟨i,hi,rfl⟩
  have odd : 2*i+1 ∉ (List.range n).map (fun j => 2*j) := by
    rintro h
    obtain ⟨j,_,eq⟩ := List.mem_map.mp h
    omega
  let cut := (List.range n).map (fun j => 2*j)
  have keep : TwoTerminal.touches cut [(2*i,true)] = true :=
    (TwoTerminal.touches_iff _ _).mpr ⟨(2*i,true),List.mem_cons_self,even⟩
  have drop : TwoTerminal.touches cut [(2*i+1,true)] = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨l,hl,hit⟩ := (TwoTerminal.touches_iff _ _).mp h
    obtain rfl := List.mem_singleton.mp hl
    exact odd hit
  change Rectangle.slice cut (leftCode i ++ rightCode i) = (leftCode i,rightCode i)
  simp [Rectangle.slice,TwoTerminal.localRows,TwoTerminal.outsideRows,leftCode,rightCode,keep,drop]

theorem diagonal_many_states (n : Nat) : (states (diagonal n)).length = n := by
  classical
  let s := states (diagonal n)
  have seen (i : Fin n) : neighbours (diagonal n) (leftCode i) ∈ s :=
    mem_states.mpr ⟨leftCode i,Rectangle.mem_lefts.mpr
      ⟨(leftCode i,rightCode i),diagonal_pair.mpr ⟨i.isLt,rfl⟩,rfl⟩,rfl⟩
  let put (i : Fin n) : {v // v ∈ s.toFinset} := ⟨_,List.mem_toFinset.mpr (seen i)⟩
  have inj : Function.Injective put := by
    intro i j eq
    have same := (neighbours_eq_iff.mp (congrArg Subtype.val eq)) (rightCode i)
    have hit := diagonal_pair.mp (same.mp (diagonal_pair.mpr ⟨i.isLt,rfl⟩))
    exact Fin.ext hit.2.symm
  have bound := Fintype.card_le_of_injective put inj
  have uniq : s.Nodup := List.nodup_dedup _
  rw [Fintype.card_fin,Fintype.card_coe,List.toFinset_card_of_nodup uniq] at bound
  exact Nat.le_antisymm (by simpa [diagonal] using states_le_pairs (diagonal n)) bound

theorem diagonal_forces_labels (n : Nat) {κ : Type*} [Fintype κ]
    (label : CNF Nat → κ) (allowed : κ → CNF Nat → Prop)
    (exactPairs : ∀ l ∈ Rectangle.lefts (diagonal n), ∀ r,
      allowed (label l) r ↔ (l,r) ∈ diagonal n) : n ≤ Fintype.card κ := by
  rw [← diagonal_many_states n]
  exact deterministic_state_lower (diagonal n) label fun _ hl _ hl' same =>
    equivalent_labels_exact (diagonal n) label allowed exactPairs hl hl' same

end CanonicalResidual.PhaseJoin.Neighbourhood.Fixture

#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.Fixture.parity_needs_two_states
#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.Fixture.diagonal_realized
#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.Fixture.diagonal_forces_labels
