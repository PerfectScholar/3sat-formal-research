import ResidualProbeSharedSeedPairCoverSignedInteractionRAM
import CslibFrontier.Computability.WordRAM.Turing

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction

open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Algorithms.WordRAM.EdmondsKarp (ekWorkspace ekBound exists_edmondsKarp_program)
open Cslib.WordRAM (Program Fits Executes InputFits)
open Turing.MultiTapeTM ComputableInPolyTime

abbrev encRows := encList (encPair (encPair encNat encNat) (encPair encNat (encPair encNat (encPair encNat encNat))))
abbrev encQuery := encPair encRows encNat

def allowedWidth (rows : List Term) (w : Nat) : Prop :=
  Fits w (ekWorkspace ((names rows).length+2)) ∧ Fits w (ekBound ((names rows).length+2) (capBound rows))

def transportWidth (rows : List Term) : Nat := width rows+(encList encNat (words rows)).length

theorem transport_width_poly : ComputableInPolyTime transportWidth encRows encUnary :=
  unary_add' (binary_size.comp word_budget_poly)
    ((encoding_length (encList encNat)).comp words_poly)

theorem transport_width_allowed (rows : List Term) : allowedWidth rows (transportWidth rows) := by
  have enough : width rows ≤ transportWidth rows := Nat.le_add_right ..
  have fit := width_fits rows
  exact ⟨fit.1.mono enough,fit.2.mono enough⟩

theorem transport_width_input_fits (rows : List Term) : InputFits (transportWidth rows) (words rows) :=
  Cslib.WordRAM.inputFits_of_length_encList_le (Nat.le_add_left ..)

theorem minimum_cut_word_program :
    ∃ (r C : Nat), ∃ p : Program .exact r,
      p.ComputesInTime (fun _ => words) (fun rows _ => C*((names rows).length+3)^5) allowedWidth minimumCutCost := by
  obtain ⟨r,C,pc,_,p,run⟩ := exists_edmondsKarp_program
  refine ⟨r,C,p,?_⟩
  intro rows w allowed _
  obtain ⟨data,n,result,_,runs,halt,cost,_,_,cut,_,_,value⟩ :=
    run (network rows) (capBound rows) w (terminals_different rows)
      (bound_every_capacity rows) allowed.1 allowed.2
  have other := minimum_cut_spec rows
  have agrees : result = minimumCutCost rows := by
    rw [value,minimumCutCost]
    exact Nat.le_antisymm (cut.2 _ other.1) (other.2 _ cut.1)
  refine ⟨n+1,?_,cost⟩
  change Executes w p (.init (words rows)) (minimumCutCost rows) (n+1)
  rw [words_exact,← agrees]
  exact Executes.of_runs runs (Executes.halt halt)

theorem minimum_cut_cost_poly : ComputableInPolyTime minimumCutCost encRows encNat := by
  obtain ⟨r,C,p,program⟩ := minimum_cut_word_program
  have nodes : PolyBounded (fun rows : List Term => (encRows rows).length) (fun rows => (names rows).length+3) :=
    (unary_add' ((length_list encNat).comp names_poly) (const 3)).polyBounded
  have time : PolyBounded (fun rows : List Term => (encRows rows).length)
      (fun rows => C*((names rows).length+3)^5) := by
    simpa only [pow_succ,pow_zero,one_mul] using
      (PolyBounded.const C).mul ((((nodes.mul nodes).mul nodes).mul nodes).mul nodes)
  exact program.turingComputableInPolyTime_of_width Cslib.WordRAM.checkedExactOp_polyTime
    transport_width_poly transport_width_allowed transport_width_input_fits words_poly time

theorem decide_prepared_poly : ComputableInPolyTime decidePrepared encQuery encBool :=
  binary_le' (minimum_cut_cost_poly.comp (fst encRows encNat)) threshold_poly

theorem solve_poly : ComputableInPolyTime solve encQuery (encOption encBool) :=
  optionMapWithInput (f := fun (_ : Query) (p : Query) => decidePrepared p) prepare_poly
    (decide_prepared_poly.comp (snd encQuery encQuery))

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction
