import ResidualCyclicWindowAffineBinaryCutLinksSolver

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.BinaryCutLinks.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)

set_option maxHeartbeats 3800000
set_option maxRecDepth 17000

def ring (n start : Nat) : CNF Nat :=
  (List.range n).map fun i => [(start+i,false),(start+(i+1)%n,false)]

def bridgeState (n : Nat) (pinned twist : Bool) : State :=
  ((List.range n).map fun i => ⟨[i,n+i,2*n+i,3*n+i],twist && i == 0⟩,
    ring n 0 ++ ring n n ++ if pinned then (List.range (4*n)).map (fun v => [(v,false)]) else [])

def side (n : Nat) : List Nat := List.range n ++ (List.range n).map (fun i => 2*n+i)

theorem original_sat_without_twist (n : Nat) (pinned : Bool) : Satisfiable (bridgeState n pinned false) := by
  let a : Nat → Bool := fun _ => false
  refine ⟨a,?_,?_⟩
  · intro e he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    rfl
  · have ringSat (base : Nat) : (ring n base).eval a = true := by
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r hr
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
      rfl
    change (ring n 0 ++ ring n n ++ if pinned then (List.range (4*n)).map (fun v => [(v,false)]) else []).eval a = true
    simp only [CNF.eval_append,Bool.and_eq_true]
    refine ⟨⟨ringSat 0,ringSat n⟩,?_⟩
    split
    · apply (CNF.eval_eq_true_iff ..).mpr
      intro r hr
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
      rfl
    · rfl

theorem original_twist_unsat (n : Nat) (positive : 0 < n) : ¬ Satisfiable (bridgeState n true true) := by
  rintro ⟨a,aHolds,body⟩
  have off (v : Nat) (hv : v < 4*n) : a v = false := by
    have unit : [(v,false)] ∈ (bridgeState n true true).2 := by
      change [(v,false)] ∈ ring n 0 ++ ring n n ++ (List.range (4*n)).map (fun v => [(v,false)])
      exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.mpr hv))
    have eval := (CNF.eval_eq_true_iff ..).mp body _ unit
    simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval] using eval
  have existsAxis : (⟨[0,n,2*n,3*n],true⟩ : AffineRows.Eqn) ∈ (bridgeState n true true).1 :=
    List.mem_map.mpr ⟨0,List.mem_range.mpr positive,by simp⟩
  have bad := aHolds _ existsAxis
  simp [AffineEquation.Holds,off 0 (by omega),off n (by omega),off (2*n) (by omega),
    off (3*n) (by omega),Bool.zero_eq_false,Bool.add_eq_xor] at bad

theorem translated_twist (n : Nat) (positive : 0 < n) :
    ¬ Satisfiable (compile (bridgeState n true true) (side n)) :=
  fun h => original_twist_unsat n positive ((compile_exact ..).mp h)

theorem no_total_word_cap (s : State) (g : List Nat) (k cap : Nat)
    (large : k < (CutStream.cutRows s.1 g).length) :
    PartialJoin.offer k cap s g = none := by
  simp [PartialJoin.offer,PartialJoin.scan,PartialJoin.prepare,Nat.not_le_of_gt large]

#print axioms original_sat_without_twist
#print axioms original_twist_unsat
#print axioms translated_twist
#print axioms no_total_word_cap

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.BinaryCutLinks.Controls
