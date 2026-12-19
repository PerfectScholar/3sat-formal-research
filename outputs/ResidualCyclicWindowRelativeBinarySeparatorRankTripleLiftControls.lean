import ResidualCyclicWindowRelativeBinarySeparatorRankTripleLift
import ResidualCyclicWindowRelativeBinarySeparatorRankTripleSubbatchControls
import ResidualTernaryBoundaryLiftObstruction

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.SeparatorRank.TripleLift.Control

open Cslib.Logic.PL
open AffineAbsorption (State)
open TernaryMixedRelation (Point points)
open TripleBatch (Ports)
open TripleSubbatch.Control (arm fixture)

set_option maxRecDepth 28000
set_option maxHeartbeats 12000000

def ports : Ports := (0,1,2)

def single : State :=
  let w := arm 3 (false,false,false)
  (w.1,[[(0,true),(0,false)],[(1,true),(1,false)],[(2,true),(2,false)]] ++ w.2)

def trace (adjacent : Bool) :=
  let s := fixture adjacent
  let q := (s,ports)
  let gs := TripleBatch.reports 2 q
  ((TripleBatch.Encoding.admitted (TripleBatch.joined gs)).length,TripleSubbatch.score (TripleSubbatch.best ports gs),
    (prepare 2 q).map fun p =>
      let out := TripleBatch.replace s (assembly p)
      ((TripleBatch.erased p.1).dedup.length,p.2.1,(candidates out).length,JointSaturation.solveFixed 2 out))

#eval ([true,false] : List Bool).map trace

#eval let gs := TripleBatch.reports 2 (single,ports)
  ((TripleBatch.erased gs).dedup.length,TripleBatch.Encoding.complete (TripleBatch.joined gs),
    (prepare 2 (single,ports)).isNone,(assemble ports [([3,4,5],([],[]))]).isNone)

def antipodalTable (p : Point) := points.filter (TernaryMixedRelation.Lift.avoids p)

theorem antipodal_requires_two (p : Point) :
    ¬ ∃ e : AffineSystem (Fin 4), ∃ f : CNF (Fin 4), (∀ r ∈ f,r.length ≤ 2) ∧
      (∀ q,(antipodalTable p).contains q = true ↔ ∃ b,e.Holds (TernaryMixedRelation.Lift.readOne (q,b)) ∧
        f.eval (TernaryMixedRelation.Lift.readOne (q,b)) = true) := by
  apply TernaryMixedRelation.Lift.one_bit_obstruction (p := p)
  · apply Bool.eq_false_iff.mpr
    intro hit
    have selected := (List.mem_filter.mp (List.contains_iff_mem.mp hit)).2
    simp [TernaryMixedRelation.Lift.avoids] at selected
  · intro q seen
    apply List.contains_iff_mem.mpr
    exact List.mem_filter.mpr ⟨TernaryMixedRelation.points_complete q,seen⟩

def singletonTable (p : Point) := points.filter fun q => q != p

theorem singleton_requires_two (p : Point) :
    ¬ ∃ e : AffineSystem (Fin 4), ∃ f : CNF (Fin 4), (∀ r ∈ f,r.length ≤ 2) ∧
      (∀ q,(singletonTable p).contains q = true ↔ ∃ b,e.Holds (TernaryMixedRelation.Lift.readOne (q,b)) ∧
        f.eval (TernaryMixedRelation.Lift.readOne (q,b)) = true) := by
  apply TernaryMixedRelation.Lift.one_bit_obstruction (p := p)
  · apply Bool.eq_false_iff.mpr
    intro hit
    have selected := (List.mem_filter.mp (List.contains_iff_mem.mp hit)).2
    simp at selected
  · intro q seen
    apply List.contains_iff_mem.mpr
    exact List.mem_filter.mpr ⟨TernaryMixedRelation.points_complete q,(Bool.and_eq_true_iff.mp seen).1⟩

#eval ((Compiler.compile (ports,3,4) (singletonTable (false,false,false))).1,
  (Compiler.compile (ports,3,4) (antipodalTable (false,false,false))).1)

#print axioms singleton_requires_two
#print axioms antipodal_requires_two

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.SeparatorRank.TripleLift.Control
