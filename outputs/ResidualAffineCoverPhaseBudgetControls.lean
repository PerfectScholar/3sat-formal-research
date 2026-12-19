import ResidualAffineCoverPhaseBudget
import ResidualAffineCoverTwoParentsControls

namespace CanonicalResidual.PhaseJoin.AffineCoverPhaseBudget.Controls

open Cslib Cslib.Logic.PL Cslib.Complexity
open AffineCoverLeaf (SAT Denials strip bottom)
open AffineRows (Equations)

set_option maxRecDepth 12000
set_option maxHeartbeats 3200000

def block (i : Nat) (b c : Bool) : Equations :=
  [⟨[0,2*i+1],b⟩,⟨[2*i+2],c⟩]

def family (n : Nat) : Denials := (List.range n).map fun i => block i false false

def positiveCase (n : Nat) : Source := ([],family n)

def negativeCase : Source := ([],family 6 ++ [block 0 true false,block 0 false true,block 0 true true])

def wideCase : Source := ([],[(List.range 32).map fun i => ⟨[i],false⟩])

theorem all_blocks_share_hub {n : Nat} {d : Equations} (h : d ∈ family n) :
    ∃ e ∈ d,0 ∈ e.vars := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  exact ⟨⟨[0,2*i+1],false⟩,List.mem_cons_self,List.mem_cons_self⟩

private def signalAssignment (x y : Nat → Bool) (v : Nat) : Bool :=
  if v = 0 then false else if v % 2 = 1 then x ((v-1)/2) else y ((v-2)/2)

theorem shared_hub_signals_independent (x y : Nat → Bool) :
    ∃ a : Nat → Bool,∀ i,
      AffineSignalProjection.value a [0,2*i+1] = x i ∧
      AffineSignalProjection.value a [2*i+2] = y i := by
  refine ⟨signalAssignment x y,fun i => ?_⟩
  have odd : (2*i+1)%2 = 1 := by omega
  simp [AffineSignalProjection.value,signalAssignment,odd,Bool.zero_eq_false]
  cases x i <;> rfl

private def mark (i j v : Nat) : Bool := if v = 0 then false else !((v-1)/2 == i || (v-1)/2 == j)

private theorem mark_exact (i j k : Nat) : (block k false false).Holds (mark i j) ↔ k = i ∨ k = j := by
  have y : (2*k+1)/2 = k := by omega
  simp [block,mark,AffineSystem.Holds,AffineEquation.Holds,y,Bool.zero_eq_false]
  tauto

private theorem block_injective : Function.Injective (fun i => block i false false) := by
  intro i j h
  simp only [block,List.cons.injEq,AffineEquation.mk.injEq,and_true] at h
  omega

private abbrev rest (n i : Nat) : Denials := strip (family n) (block i false false)

theorem shared_hub_parent_lower {n i : Nat} (hi : i < n) (ps : Denials)
    (fromRest : ∀ p ∈ ps,p = bottom ∨ p ∈ rest n i)
    (covers : ∀ d ∈ rest n i,∀ a : Nat → Bool,
      (block i false false).Holds a → d.Holds a → ∃ p ∈ ps,p.Holds a) :
    n-1 ≤ ps.length := by
  have need (j : Nat) (hj : j < n) (different : j ≠ i) : block j false false ∈ ps := by
    have present : block j false false ∈ family n := List.mem_map_of_mem (List.mem_range.mpr hj)
    have survives : block j false false ∈ rest n i :=
      List.mem_filter.mpr ⟨present,by simp [show block j false false ≠ block i false false from
        fun eq => different (block_injective eq)]⟩
    obtain ⟨p,listed,holds⟩ := covers _ survives (mark i j)
      ((mark_exact i j i).mpr (.inl rfl)) ((mark_exact i j j).mpr (.inr rfl))
    rcases fromRest p listed with rfl | later
    · simp [bottom,AffineSystem.Holds,AffineEquation.Holds,Bool.zero_eq_false] at holds
    · obtain ⟨used,away⟩ := List.mem_filter.mp later
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp used
      have notI : k ≠ i := by
        rintro rfl
        simp at away
      have eq : k = j := ((mark_exact i j k).mp holds).resolve_left notI
      exact eq ▸ listed
  let required := ((List.range n).erase i).map fun k => block k false false
  have distinct : required.Nodup := (List.nodup_range.erase i).map block_injective
  have included : required ⊆ ps := by
    intro d used
    obtain ⟨k,seen,rfl⟩ := List.mem_map.mp used
    obtain ⟨ne,hk⟩ := List.nodup_range.mem_erase_iff.mp seen
    exact need k (List.mem_range.mp hk) ne
  simpa only [required,List.length_map,List.length_erase_of_mem (List.mem_range.mpr hi),
    List.length_range] using distinct.length_le_of_subset included

theorem shared_hub_no_pick {n : Nat} (large : 4 ≤ n) :
    AffineCoverTwoParents.pick (positiveCase n) = none := by
  cases got : AffineCoverTwoParents.pick (positiveCase n) with
  | none => rfl
  | some t =>
    obtain ⟨used,left,right,complete⟩ := AffineCoverTwoParents.pick_spec got
    obtain ⟨i,hi,eq⟩ := List.mem_map.mp used
    have lower := shared_hub_parent_lower (List.mem_range.mp hi) [t.2.1,t.2.2]
      (by
        intro p present
        simp only [List.mem_cons,List.not_mem_nil,or_false] at present
        rcases present with rfl | rfl
        · simpa only [rest,eq,positiveCase] using left
        · simpa only [rest,eq,positiveCase] using right)
      (by
        intro d used a child denied
        have dh : d ∈ strip (family n) t.1 := eq ▸ used
        obtain yes | yes := complete d dh a (fun _ he => (List.not_mem_nil he).elim) (eq ▸ child) denied
        · exact ⟨t.2.1,List.mem_cons_self,yes⟩
        · exact ⟨t.2.2,List.mem_cons_of_mem _ List.mem_cons_self,yes⟩)
    simp only [List.length_cons,List.length_nil] at lower
    omega

theorem shared_hub_sat (n : Nat) : SAT (positiveCase n) := by
  let a (v : Nat) : Bool := v != 0
  refine ⟨a,fun _ h => (List.not_mem_nil h).elim,?_⟩
  intro d used holds
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp used
  have first := holds ⟨[0,2*i+1],false⟩ List.mem_cons_self
  simp [AffineEquation.Holds,a,Bool.zero_eq_false] at first

#print axioms all_blocks_share_hub
#print axioms shared_hub_signals_independent
#print axioms shared_hub_parent_lower
#print axioms shared_hub_no_pick
#print axioms shared_hub_sat

end CanonicalResidual.PhaseJoin.AffineCoverPhaseBudget.Controls
