
import ResidualAffineDenialOrbitOrderedOverlapBanks

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.OrderedOverlap.Controls

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open AffineCoverLeaf (Query SAT)

set_option maxRecDepth 15000
set_option maxHeartbeats 4200000

def pin (v : Nat) (b : Bool) : Equations := [⟨[v],b⟩]

def independent : Query := ([],[pin 0 false,pin 1 false,pin 2 false])
def monochrome : Query := ([],[pin 0 false,pin 1 false,[⟨[0,1],false⟩]])
def contained : Query := ([],[pin 0 false,pin 1 false,pin 0 false ++ pin 2 false])

def partition : Query :=
  ([],[pin 0 false ++ pin 1 false,
    pin 0 false ++ pin 1 true ++ pin 2 false,
    pin 0 false ++ pin 1 true ++ pin 2 true,
    pin 0 true])

def cycleCell (a b : Bool) (v : Nat) : Equations :=
  pin 0 a ++ pin 1 b ++ pin v true

def cycle : Query :=
  ([],[cycleCell false false 2,cycleCell true true 2,
    cycleCell false false 3,cycleCell false true 3,
    cycleCell false true 4,cycleCell true false 4,
    cycleCell true false 5,cycleCell true true 5])

def stats (q : Query) : Nat × Option Bool × Option Bool :=
  ((compileBanks q).length,TwoKernels.run q,run q)

theorem independent_sat : SAT independent := by
  refine ⟨fun _ => true,by simp [independent,AffineSystem.Holds],?_⟩
  intro d hd
  simp only [independent,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl <;>
    simp [pin,AffineSystem.Holds,AffineEquation.Holds]

theorem monochrome_unsat : ¬ SAT monochrome := by
  rintro ⟨a,_,avoid⟩
  have hx := avoid (pin 0 false) (by simp [monochrome])
  have hy := avoid (pin 1 false) (by simp [monochrome])
  have same := avoid [⟨[0,1],false⟩] (by simp [monochrome])
  simp [pin,AffineSystem.Holds,AffineEquation.Holds] at hx hy
  apply same
  simp [AffineSystem.Holds,AffineEquation.Holds,hx,hy]
  decide

theorem pair_data_agrees :
    matrix independent.1 (compileBanks independent) =
      matrix monochrome.1 (compileBanks monochrome) := by decide +kernel

theorem no_pair_decider :
    ¬ ∃ f : Matrix → Bool, ∀ q : Query,
      f (matrix q.1 (compileBanks q)) = true ↔ SAT q := by
  rintro ⟨f,exactness⟩
  have yes := (exactness independent).mpr independent_sat
  exact monochrome_unsat ((exactness monochrome).mp (pair_data_agrees ▸ yes))

theorem certified_answers : SAT contained ∧ SAT cycle ∧ ¬ SAT partition := by
  have ht : run contained = some true := by decide +kernel
  have hc : run cycle = some true := by decide +kernel
  have hp : run partition = some false := by decide +kernel
  exact ⟨(run_exact ht).mp rfl,(run_exact hc).mp rfl,
    fun sat => Bool.false_ne_true ((run_exact hp).mpr sat)⟩

/-- info: [(3, none, none), (3, none, none), (3, none, some true), (4, none, some true), (3, none, some false)] -/
#guard_msgs in
#eval [independent,monochrome,contained,cycle,partition].map stats

#print axioms pair_data_agrees
#print axioms no_pair_decider
#print axioms certified_answers
end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.OrderedOverlap.Controls
