import ResidualAffineCoverTwoParentsNative
import ResidualAffineCoverBranchHullControls

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoParents.Controls

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn Equations)
open AffineCoverLeaf (Query Denials SAT)
open AffineCoverBranchHull.Controls (target)

def square (b : Bool) : Denials :=
  [[target 0 b,target 6 false],[target 0 b,target 6 true],
   [target 0 b,target 12 false],[target 0 b,target 12 true]]

def diagonal : Eqn := ⟨(target 6 false).vars ++ (target 12 false).vars,true⟩

def triangle : Denials :=
  [[target 0 true,target 6 false],[target 0 true,target 12 false],[target 0 true,diagonal]]

def bridge : Equations := [target 6 false,target 12 false]

def negative : Query := ([],square false ++ square true ++ [bridge])

def positive : Query := ([],square false ++ triangle ++ [bridge])

theorem negative_unsat : ¬ SAT negative := by
  rintro ⟨a,_,safe⟩
  let b := ((target 0 false).vars.map a).sum
  let c := ((target 6 false).vars.map a).sum
  have member : [target 0 b,target 6 c] ∈ negative.2 := by
    cases bx : b <;> cases cy : c <;> simp [negative,square]
  apply safe _ member
  simp only [AffineSystem.Holds,List.forall_mem_cons]
  exact ⟨rfl,rfl,fun _ h => (List.not_mem_nil h).elim⟩

theorem positive_sat : SAT positive := by
  let a : Nat → Bool := fun v => [3,9,15].contains v
  have pass : positive.2.all (fun d => !(AffineRows.test d a)) = true := by decide +kernel
  refine ⟨a,fun _ h => (List.not_mem_nil h).elim,?_⟩
  intro d used holds
  have check := List.all_eq_true.mp pass d used
  rw [(AffineRows.test_exact d a).mpr holds] at check
  exact Bool.false_ne_true check

theorem triple_live : XORSAT.Satisfiable
    (([target 0 false,target 6 false] : Equations) ++ [target 0 false,target 12 false] ++ bridge) := by
  refine ⟨fun _ => false,?_⟩
  apply (AffineRows.test_exact _ _).mp
  decide +kernel

def independent (i : Nat) : Equations := [⟨[2*i],false⟩,⟨[2*i+1],false⟩]

def independentFamily (n : Nat) : Denials := (List.range n).map independent

def wideNeighborhood : Query := ([],independentFamily 4)

theorem independent_sat (n : Nat) : SAT ([],independentFamily n) := by
  refine ⟨fun _ => true,fun _ h => (List.not_mem_nil h).elim,?_⟩
  intro d present holds
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp present
  have first := holds ⟨[2*i],false⟩ List.mem_cons_self
  simp [AffineEquation.Holds,Bool.zero_eq_false] at first

private theorem independent_injective : Function.Injective independent := by
  intro i j equal
  simp only [independent,List.cons.injEq,AffineEquation.mk.injEq,and_true] at equal
  omega

private def mark (i j v : Nat) : Bool := !(v/2 == i || v/2 == j)

private theorem mark_exact (i j e : Nat) : (independent e).Holds (mark i j) ↔ e = i ∨ e = j := by
  have even : (2*e)/2 = e := by omega
  have odd : (2*e+1)/2 = e := by omega
  simp [mark,independent,AffineSystem.Holds,AffineEquation.Holds,even,odd,Bool.zero_eq_false]
  tauto

private abbrev rest (n i : Nat) : Denials := AffineCoverLeaf.strip (independentFamily n) (independent i)

theorem independent_parent_lower {n i : Nat} (hi : i < n) (ps : Denials)
    (fromRest : ∀ p ∈ ps, p = AffineCoverLeaf.bottom ∨ p ∈ rest n i)
    (covers : ∀ d ∈ rest n i, ∀ a : Nat → Bool,
      (independent i).Holds a → d.Holds a → ∃ p ∈ ps,p.Holds a) :
    n-1 ≤ ps.length := by
  have need (j : Nat) (hj : j < n) (distinct : j ≠ i) : independent j ∈ ps := by
    have inFamily : independent j ∈ independentFamily n :=
      List.mem_map_of_mem (List.mem_range.mpr hj)
    have survives : independent j ∈ rest n i :=
      List.mem_filter.mpr ⟨inFamily,by simp [show independent j ≠ independent i from
        fun eq => distinct (independent_injective eq)]⟩
    obtain ⟨p,listed,holds⟩ := covers _ survives (mark i j)
      ((mark_exact i j i).mpr (.inl rfl)) ((mark_exact i j j).mpr (.inr rfl))
    rcases fromRest p listed with rfl | later
    · simp [AffineCoverLeaf.bottom,AffineSystem.Holds,AffineEquation.Holds,Bool.zero_eq_false] at holds
    · obtain ⟨used,away⟩ := List.mem_filter.mp later
      obtain ⟨e,_,rfl⟩ := List.mem_map.mp used
      have notI : e ≠ i := by
        rintro rfl
        simp at away
      have eq : e = j := ((mark_exact i j e).mp holds).resolve_left notI
      exact eq ▸ listed
  let required := ((List.range n).erase i).map independent
  have distinct : required.Nodup :=
    (List.nodup_range.erase i).map independent_injective
  have included : required ⊆ ps := by
    intro p used
    obtain ⟨j,seen,rfl⟩ := List.mem_map.mp used
    obtain ⟨ne,hj⟩ := List.nodup_range.mem_erase_iff.mp seen
    exact need j (List.mem_range.mp hj) ne
  have amount := distinct.length_le_of_subset included
  simpa only [required,List.length_map,List.length_erase_of_mem (List.mem_range.mpr hi),
    List.length_range] using amount

theorem independent_no_pick {n : Nat} (large : 4 ≤ n) :
    pick ([],independentFamily n) = none := by
  cases got : pick ([],independentFamily n) with
  | none => rfl
  | some t =>
    obtain ⟨used,left,right,complete⟩ := pick_spec got
    obtain ⟨i,hi,eq⟩ := List.mem_map.mp used
    have lower := independent_parent_lower (List.mem_range.mp hi) [t.2.1,t.2.2]
      (by
        intro p present
        simp only [List.mem_cons,List.not_mem_nil,or_false] at present
        rcases present with rfl | rfl
        · simpa only [rest,eq] using left
        · simpa only [rest,eq] using right)
      (by
        intro d used a child denied
        have dh : d ∈ AffineCoverLeaf.strip (independentFamily n) t.1 := eq ▸ used
        obtain yes | yes := complete d dh a (fun _ he => (List.not_mem_nil he).elim) (eq ▸ child) denied
        · exact ⟨t.2.1,List.mem_cons_self,yes⟩
        · exact ⟨t.2.2,List.mem_cons_of_mem _ List.mem_cons_self,yes⟩)
    simp only [List.length_cons,List.length_nil] at lower
    omega

def parentContext : Context :=
  (([],[⟨[0],false⟩]),[[⟨[1],false⟩,⟨[2],false⟩],[⟨[1],true⟩,⟨[2],false⟩],[⟨[3],false⟩,⟨[2],false⟩]])

#print axioms negative_unsat
#print axioms positive_sat
#print axioms triple_live
#print axioms independent_sat
#print axioms independent_parent_lower
#print axioms independent_no_pick

end CanonicalResidual.PhaseJoin.AffineCoverTwoParents.Controls
