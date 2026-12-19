import ResidualNAEQuadraticReduction

namespace CanonicalResidual.NAE.QuadraticStar.Controls

open Cslib.Logic.PL Matrix
open scoped Matrix
open CanonicalResidual.SignedKernelAutarky (Direction rowSum signed)
open CanonicalResidual.SignedKernelAutarky.SingleSlack (Nonnegative paired_nonnegative_is_balanced)
open CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier.GraphImage.Recovery (paired paired_eval)

set_option maxHeartbeats 2000000
set_option maxRecDepth 18000

def filler (v : Nat) : Clause Nat := [(v,true),(v,true),(v,false)]

def source (switch : Bool) : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(0,true),(1,true),(3,true)],[(0,!switch),(1,true),(4,true)]]
    ++ (List.range 5).map filler

def raw (switch : Bool) : CNF Nat := paired (source switch)

theorem both_signed_frozen (switch : Bool) (z : Direction)
    (h : Nonnegative (raw switch) z) (v : Nat) (hv : v < 5) : z v = 0 := by
  have balanced := paired_nonnegative_is_balanced (f := source switch) h
  have used : filler v ∈ source switch := List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.mpr hv))
  have zero := balanced _ used
  simp [filler,rowSum,signed] at zero
  linarith

private def markedCount (switch : Bool) : Nat :=
  (CanonicalResidual.SignedKernelAutarky.TwoSlack.marked (raw switch,[])).length

private def readout (switch : Bool) :=
  ((occurrences (raw switch)).length,
    (compile (raw switch)).map (fun e => (e.1,e.2.length,spokes 0 e.2)),
    markedCount switch,(rawStep (raw switch) 0).isSome)

#guard readout false == (48,some (-16,12,[(1,6),(2,2),(3,2),(4,2)]),0,true)
#guard readout true == (48,some (-16,12,[(1,2),(2,2),(3,2),(4,-2)]),0,false)
#eval (readout false,readout true)

theorem one_sign_obstruction :
    ¬ ∃ q : Quadratic, ∀ x y z w, q.eval x y z w = star 2 2 2 (-2) x y z w := by
  have law := signed_exact_quadratic_iff (a := 2) (b := 2) (c := 2) (d := -2)
    (by norm_num) (by norm_num) (by norm_num)
  rw [law]
  norm_num

theorem original_extends (a : Nat → Bool) : ∃ b : Bool, (raw false).eval (Function.update a 0 b) = true := by
  refine ⟨!(a 1),?_⟩
  rw [raw,paired_eval]
  have all (b : Nat → Bool) (h : b 0 ≠ b 1) : (source false).eval b = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    rcases List.mem_append.mp hr with known | fixed
    · have h0 : b 0 = true ∨ b 1 = true := by cases h₀ : b 0 <;> cases h₁ : b 1 <;> simp_all
      simp only [List.mem_cons,List.not_mem_nil,or_false] at known
      rcases known with rfl | rfl | rfl <;>
        simp [Clause.eval_cons,Literal.eval] <;> tauto
    · obtain ⟨v,_,rfl⟩ := List.mem_map.mp fixed
      cases hb : b v <;> simp [filler,Clause.eval_cons,Literal.eval,hb]
  rw [CNF.evalNAE]
  apply Bool.and_eq_true_iff.mpr
  have h : Function.update a 0 (!(a 1)) 0 ≠ Function.update a 0 (!(a 1)) 1 := by
    cases ha : a 1 <;> simp [ha,Function.update_of_ne]
  exact ⟨all _ h,all _ (fun eq => h (by simpa only [Bool.not_not] using congrArg Bool.not eq))⟩

theorem switched_rejects_uniform_ports (b : Bool) :
    (raw true).eval (Function.update (fun _ => true) 0 b) = false := by
  cases b <;> decide +kernel

#print axioms both_signed_frozen
#print axioms one_sign_obstruction
#print axioms original_extends
#print axioms switched_rejects_uniform_ports

end CanonicalResidual.NAE.QuadraticStar.Controls
