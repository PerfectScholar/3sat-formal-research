import ResidualAffineCoverMultiplicity
import ResidualAffineCoverPhaseBudget

namespace CanonicalResidual.PhaseJoin.AffineCoverMultiplicity.Controls

open Cslib Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open AffineCoverLeaf (SAT)
open AffineCoverMultiplicity
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors

set_option maxHeartbeats 5000000
set_option maxRecDepth 15000

def cell (i : Nat) (b c : Bool) : Equations :=
  [⟨[2*i],b⟩,⟨[2*i+1],c⟩]

def panel (i : Nat) : List Equations :=
  [cell i false false,cell i false true,cell i true false,cell i true true]

def wide (n : Nat) : Equations := (List.range n).map fun i => ⟨[i],false⟩

def dense (n : Nat) : AffineCoverLeaf.Query :=
  ([],(List.range n).flatMap panel ++ [wide (2*n)])

def overlapping : AffineCoverLeaf.Query :=
  ([],(List.range 6).map (fun i => [⟨[0],false⟩,⟨[i+1],false⟩]) ++ [wide 24])

def ambiguous (b : Bool) : AffineCoverLeaf.Query :=
  ([],[[⟨[0],false⟩],[⟨[1],false⟩],[⟨[0,1],b⟩]])

theorem full_panel (i : Nat) (a : Nat → Bool) : ∃ d ∈ panel i,d.Holds a := by
  refine ⟨cell i (a (2*i)) (a (2*i+1)),?_,?_⟩
  · cases a (2*i) <;> cases a (2*i+1) <;> simp [panel]
  · simp [cell,AffineSystem.Holds,AffineEquation.Holds,Bool.zero_eq_false]

theorem dense_unsat {n : Nat} (nonzero : 0 < n) : ¬ SAT (dense n) := by
  rintro ⟨a,_,avoids⟩
  obtain ⟨d,used,model⟩ := full_panel 0 a
  exact avoids d (List.mem_append_left _ (List.mem_flatMap.mpr ⟨0,List.mem_range.mpr nonzero,used⟩)) model

theorem overlapping_sat : SAT overlapping := by
  let a (_ : Nat) := true
  refine ⟨a,fun _ he => (List.not_mem_nil he).elim,?_⟩
  intro d hd model
  change d ∈ _ ++ [wide 24] at hd
  rcases List.mem_append.mp hd with fromSix | fromWide
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp fromSix
    have bad := model ⟨[0],false⟩ List.mem_cons_self
    simp [a,AffineEquation.Holds,Bool.zero_eq_false] at bad
  · obtain rfl := List.mem_singleton.mp fromWide
    have bad := model ⟨[0],false⟩ (List.mem_map_of_mem (List.mem_range.mpr (by decide : 0 < 24)))
    simp [a,AffineEquation.Holds,Bool.zero_eq_false] at bad

theorem ambiguous_sat : SAT (ambiguous true) := by
  refine ⟨fun _ => true,fun _ h => (List.not_mem_nil h).elim,?_⟩
  intro d hd h
  simp only [ambiguous,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl
  all_goals
    have bad := h _ List.mem_cons_self
    cases bad

theorem ambiguous_unsat : ¬ SAT (ambiguous false) := by
  rintro ⟨a,_,avoids⟩
  have ax : a 0 = true := by
    cases b : a 0
    · exfalso
      exact (avoids [⟨[0],false⟩] (by simp [ambiguous])) (by
          simp [AffineSystem.Holds,AffineEquation.Holds,b,Bool.zero_eq_false])
    · rfl
  have ay : a 1 = true := by
    cases b : a 1
    · exfalso
      exact (avoids [⟨[1],false⟩] (by simp [ambiguous])) (by
          simp [AffineSystem.Holds,AffineEquation.Holds,b,Bool.zero_eq_false])
    · rfl
  exact (avoids [⟨[0,1],false⟩] (by simp [ambiguous])) (by
    simp [AffineSystem.Holds,AffineEquation.Holds,ax,ay,Bool.zero_eq_false]
    rfl)

private def weightProfile (q : AffineCoverLeaf.Query) : List Nat × List Nat :=
  (q.2.map (fun d => SmallCoverage.mass (precision q) (q.1,d)),
    (pairs q.2).map (fun d => SmallCoverage.mass (precision q) (q.1,d.1 ++ d.2)))

theorem ambiguous_profiles : weightProfile (ambiguous true) = weightProfile (ambiguous false) := by
  decide +kernel

theorem ambiguous_moments :
    (scale (ambiguous true),single (ambiguous true),double (ambiguous true)) =
      (scale (ambiguous false),single (ambiguous false),double (ambiguous false)) ∧
    run (ambiguous true) = none ∧ run (ambiguous false) = none := by
  decide +kernel

#print axioms full_panel
#print axioms dense_unsat
#print axioms overlapping_sat
#print axioms ambiguous_sat
#print axioms ambiguous_unsat
#print axioms ambiguous_profiles
#print axioms ambiguous_moments

end CanonicalResidual.PhaseJoin.AffineCoverMultiplicity.Controls
