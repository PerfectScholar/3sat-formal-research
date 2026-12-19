import ResidualBinaryTorsoCenterSubsumingNative
import ResidualBinaryTorsoCenterSaturationCoverage
import ResidualScopeGuardStarLinearNative

namespace CanonicalResidual.BinaryTorsoPath.TwoCut.CenterSelector.Saturation.Subsuming

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open DistinctSupports (support support_mem)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences

private def crossed : CNF Nat :=
  [[(0,true),(2,true),(3,true)],[(1,false),(2,true),(3,false)],
   [(0,false),(2,false),(3,true)],[(1,true),(2,false),(3,false)]]

def padded (changeSign : Bool) : CNF Nat :=
  [[(4,true),(0,true),(1,true)],[(0,true),(4,false),(1,true)],
   [(4,true),(0,false),(1,false)],[(0,false),(4,changeSign),(1,false)]] ++ crossed

def boot : CNF Nat := Guards.screen (0,1) true ++ crossed

def crossedAfter : CNF Nat :=
  [[(0,true),(2,true),(3,true)],[(0,true),(2,true),(3,false)],
   [(0,false),(2,false),(3,true)],[(0,false),(2,false),(3,false)]]

theorem padded_same_support : (padded false).map (List.map Prod.fst) = (padded true).map (List.map Prod.fst) := rfl

theorem padded_old_fixed : Saturation.run (padded false) = padded false := by
  apply Saturation.ternary_run_fixed
  have shape : (padded false).all (fun r => decide (r.length = 3)) = true := rfl
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp shape r hr)

theorem padded_boots : shorten (padded false) = boot := rfl

theorem changed_does_not_boot : Saturation.pick (shorten (padded true)) = none := rfl

theorem boot_needs_alias : shorten boot = boot ∧ Saturation.pick boot = some (0,1) := ⟨rfl,rfl⟩

theorem alias_exposes_resolution : Saturation.step boot = crossedAfter ∧ Saturation.pick crossedAfter = none ∧
    shorten crossedAfter = Guards.screen (0,2) true := by
  refine ⟨?_,?_,rfl⟩
  · rw [Saturation.step,boot_needs_alias.2]
    rfl
  · apply Saturation.ternary_pick_none
    have shape : crossedAfter.all (fun r => decide (r.length = 3)) = true := rfl
    exact fun r hr => of_decide_eq_true (List.all_eq_true.mp shape r hr)

theorem padded_four_steps : (step^[4]) (padded false) = [] := by
  have one : step (padded false) = boot := by
    have changed : shorten (padded false) ≠ padded false := by decide
    simpa only [step,beq_eq_false_iff_ne.mpr changed,Bool.false_eq_true,ite_false] using padded_boots
  have two : step boot = crossedAfter := by simpa [step,boot_needs_alias.1] using alias_exposes_resolution.1
  have three : step crossedAfter = Guards.screen (0,2) true := by
    have changed : shorten crossedAfter ≠ crossedAfter := by decide
    simpa only [step,beq_eq_false_iff_ne.mpr changed,Bool.false_eq_true,ite_false] using alias_exposes_resolution.2.2
  have four : step (Guards.screen (0,2) true) = [] := rfl
  change step (step (step (step (padded false)))) = []
  rw [one,two,three,four]

theorem padded_run_empty : run (padded false) = [] := by
  have n : 4 ≤ fuel (padded false) := by decide
  have fuelCount : (fuel (padded false) - 4) + 4 = fuel (padded false) := by omega
  have stopped : step ([] : CNF Nat) = [] := rfl
  rw [run_projection]
  rw [← fuelCount,Function.iterate_add_apply,padded_four_steps,Function.iterate_fixed stopped]

theorem padded_accepted : solve (padded false) = some true := by
  have got := sweep_solves_binary ([] : CNF Nat) (by simp)
  have yes := (Articulation.Contraction.Sweep.solve_exact got).mpr ⟨fun _ => false,rfl⟩
  simp only [solve,padded_run_empty,got,yes,Option.orElse_some]

private theorem exact_three_no_opposites {r : Row} (len : r.length = 3) (card : (support r).card = 3)
    {l : Lit} (pos : l ∈ r) (neg : l.negate ∈ r) : False := by
  have counts : (r.map Prod.fst).toFinset.card = (r.map Prod.fst).length := by rw [List.length_map,len]; exact card
  have unique : (r.map Prod.fst).Nodup := by
    change ((r.map Prod.fst : List Nat) : Multiset Nat).Nodup
    exact Multiset.toFinset_card_eq_card_iff_nodup.mp counts
  have pairs : r.Pairwise (fun (x y : Lit) => x.1 ≠ y.1) := List.pairwise_map.mp unique
  let : Std.Symm (fun (x y : Lit) => x.1 ≠ y.1) := ⟨fun _ _ h => Ne.symm h⟩
  have different : l ≠ l.negate := by rcases l with ⟨v,b⟩; cases b <;> simp [Std.Sat.Literal.negate]
  exact pairs.forall pos neg different rfl

theorem linear_no_removal {f : CNF Nat} (linear : HornPair.LinearThree f)
    {r : Row} (hr : r ∈ f) {l : Lit} (hl : l ∈ r) : available f r l = false := by
  apply Bool.eq_false_iff.mpr
  intro seen
  obtain ⟨s,hs,opposite,inside⟩ := available_iff.mp seen
  have distinct : r ≠ s := fun eq => exact_three_no_opposites (linear.1 r hr).1 (linear.1 r hr).2 hl (eq.symm ▸ opposite)
  have subset : support s ⊆ support r := by
    intro v used
    obtain ⟨t,ht,name⟩ := support_mem.mp used
    by_cases isOpposite : t = l.negate
    · exact support_mem.mpr ⟨l,hl,by simpa [isOpposite,Std.Sat.Literal.negate] using name⟩
    · have tail : t ∈ remove l.negate s := List.mem_filter.mpr ⟨ht,bne_iff_ne.mpr isOpposite⟩
      exact support_mem.mpr ⟨t,(List.mem_filter.mp (inside tail)).1,name⟩
  have overlap := linear.2 r hr s hs distinct
  rw [Finset.inter_eq_right.mpr subset,(linear.1 s hs).2] at overlap
  omega

theorem linear_shorten {f : CNF Nat} (linear : HornPair.LinearThree f) : shorten f = f.dedup := by
  unfold shorten
  have unchanged : f.map (trim f) = f.map id := by
    apply List.map_congr_left
    intro r hr
    have absent : chosen f r = none := by
      apply List.find?_eq_none.mpr
      exact fun l hl => Bool.eq_false_iff.mp (linear_no_removal linear hr hl)
    simp [trim,absent]
  rw [unchanged,List.map_id]

theorem linear_fixed {f : CNF Nat} (linear : HornPair.LinearThree f) (distinct : f.Nodup) : run f = f := by
  have h : shorten f = f := (linear_shorten linear).trans distinct.dedup
  have none := Saturation.ternary_pick_none (fun r hr => (linear.1 r hr).1)
  have fixed : step f = f := by simp [step,h,Saturation.step,none]
  rw [run_projection]
  exact Function.iterate_fixed fixed _

private theorem linear_dedup {f : CNF Nat} (linear : HornPair.LinearThree f) : HornPair.LinearThree f.dedup :=
  ⟨fun r hr => linear.1 r (List.mem_dedup.mp hr),
    fun r hr s hs neq => linear.2 r (List.mem_dedup.mp hr) s (List.mem_dedup.mp hs) neq⟩

theorem P_eq_NP_if_linear_fixed_backend_total
    (total : ∀ f : CNF Nat, HornPair.LinearThree f → f.Nodup →
      (Articulation.Contraction.Sweep.solve f).isSome = true) {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  apply EUThreeSAT_npComplete.P_eq_NP_of_mem_P ?_ enc
  let image (f : CNF Nat) : CNF Nat := (LinearEncoding.reduce f).dedup
  have imageCost : ComputableInPolyTime image encCNF encCNF :=
    (AutarkyProfile.dedup_poly BatchBinary.encRow).comp LinearEncoding.reduce_poly
  let answer (f : CNF Nat) := (Articulation.Contraction.Sweep.solve (image f)).getD false
  have cost : ComputableInPolyTime answer encCNF encBool :=
    optionGetDWithInput (Articulation.Contraction.Sweep.solve_poly.comp imageCost) (const false)
  refine ⟨answer,cost,fun f => ?_⟩
  have linear : HornPair.LinearThree (image f) := linear_dedup (LinearEncoding.reduce_linear f).1
  have distinct : (image f).Nodup := List.nodup_dedup _
  have reduced : (image f).Satisfiable ↔ (LinearEncoding.reduce f).Satisfiable := by
    simp only [image,CNF.Satisfiable,WidthThreeProjection.dedup_eval]
  cases h : Articulation.Contraction.Sweep.solve (image f) with
  | none => have bad := total _ linear distinct; simp [h] at bad
  | some b =>
    simpa only [answer,h,Option.getD_some] using
      (((Articulation.Contraction.Sweep.solve_exact h).trans reduced).trans (LinearEncoding.reduce_preserves f)).symm

end CanonicalResidual.BinaryTorsoPath.TwoCut.CenterSelector.Saturation.Subsuming
