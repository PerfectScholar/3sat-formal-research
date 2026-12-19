import ResidualIncidenceAutarkyDisjoint
import ResidualIncidenceSaturatedRelativeRoundsNative
import ResidualScopeGuardStarLinearEncoding

namespace CanonicalResidual.IncidenceSaturated.Relative.Rounds.LinearFixed

open Cslib.Logic.PL Cslib.Complexity
open IncidenceAutarky (erase hasName has_name_exact inside same_exact selected touch zone zone_nodup zones)
open HornPair (LinearThree)
open DistinctSupports (support support_mem)
open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.LinearEncoding (relabel_linear)
open ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.Barrier (padding)
open ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.GlobalFailure.Signed.Trace
  (earlyResidual input_of_exact_three)

set_option maxHeartbeats 750000
set_option maxRecDepth 10500

private theorem exact_three_of_linear {f : CNF Nat} (linear : LinearThree f) :
    f.IsExactThreeDistinct := by
  intro r hr
  have shape := linear.1 r hr
  refine ⟨shape.1,List.nodup_iff_length_dedup_eq.mpr ?_⟩
  rw [← List.card_toFinset,List.length_map,shape.1]
  exact shape.2

private theorem same_clause_literal {r : Clause Nat} (unique : (r.map Prod.fst).Nodup)
    {l m : Literal Nat} (hl : l ∈ r) (hm : m ∈ r) (equal : l.1 = m.1) : l = m :=
  (List.nodup_map_iff_inj_on (unique.of_map Prod.fst)).mp unique l hl m hm equal

theorem linear_balanced_separates {f : CNF Nat} (linear : LinearThree f)
    (balanced : PureSweep.BothSigns f) {v w : Nat} (live : v ∈ f.vars) (diff : v ≠ w) :
    ∃ r ∈ f, ∃ b : Bool, (v,b) ∈ r ∧ w ∉ support r := by
  have source := exact_three_of_linear linear
  obtain ⟨r,hr,plus⟩ := balanced v live true
  obtain ⟨s,hs,minus⟩ := balanced v live false
  have apart : r ≠ s := by
    intro eq
    subst s
    have both := same_clause_literal (source r hr).2 plus minus rfl
    have impossible : true = false := congrArg Prod.snd both
    contradiction
  by_cases inR : w ∈ support r
  · have inS : w ∉ support s := by
      intro hit
      have both : ({v,w} : Finset Nat) ⊆ support r ∩ support s := by
        intro n hn
        simp only [Finset.mem_insert,Finset.mem_singleton] at hn
        rcases hn with eq | eq
        · subst n
          exact Finset.mem_inter.mpr
            ⟨support_mem.mpr ⟨(v,true),plus,rfl⟩,support_mem.mpr ⟨(v,false),minus,rfl⟩⟩
        · subst n
          exact Finset.mem_inter.mpr ⟨inR,hit⟩
      have size := (Finset.card_le_card both).trans (linear.2 r hr s hs apart)
      simp [diff] at size
    exact ⟨s,hs,false,minus,inS⟩
  · exact ⟨r,hr,true,plus,inR⟩

theorem linear_balanced_zone_singleton {f : CNF Nat} (linear : LinearThree f)
    (balanced : PureSweep.BothSigns f) {v : Nat} (live : v ∈ f.vars) :
    zone f v = [v] := by
  have mine : v ∈ zone f v := List.mem_filter.mpr
    ⟨CNF.mem_distinctVars.mpr live,(same_exact f v v).mpr (fun _ _ => rfl)⟩
  have single : zone f v ⊆ [v] := by
    intro w hw
    by_contra missing
    have diff : v ≠ w := fun eq => missing (List.mem_singleton.mpr eq.symm)
    have eq := (same_exact f v w).mp (List.mem_filter.mp hw).2
    obtain ⟨r,hr,b,hb,off⟩ := linear_balanced_separates linear balanced live diff
    obtain ⟨c,hc⟩ := has_name_exact.mp ((eq r hr).symm.trans (has_name_exact.mpr ⟨b,hb⟩))
    exact off (support_mem.mpr ⟨(w,c),hc,rfl⟩)
  have upper : (zone f v).length ≤ 1 := (zone_nodup f v).length_le_of_subset single
  have positive : 0 < (zone f v).length := List.length_pos_iff_exists_mem.mpr ⟨v,mine⟩
  obtain ⟨x,eq⟩ := List.length_eq_one_iff.mp (show (zone f v).length = 1 by omega)
  have same : x = v := by simpa [eq,eq_comm] using mine
  rw [eq,same]

theorem linear_balanced_no_selected {f : CNF Nat} (linear : LinearThree f)
    (balanced : PureSweep.BothSigns f) : selected f = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro ns used
  obtain ⟨a,witness⟩ := IncidenceAutarky.selected_witness used
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp (List.mem_filter.mp used).1)
  have live := CNF.mem_distinctVars.mp hv
  have one := linear_balanced_zone_singleton linear balanced live
  rw [one] at witness
  obtain ⟨r,hr,hl⟩ := balanced v live (!a v)
  have used := witness r hr (List.any_eq_true.mpr ⟨(v,!a v),hl,by simp⟩)
  obtain ⟨l,hl',sat⟩ := (Clause.eval_eq_true_iff ..).mp used
  have info := List.mem_filter.mp hl'
  have same : l.1 = v := List.mem_singleton.mp (List.contains_iff_mem.mp info.2)
  have eq := same_clause_literal ((exact_three_of_linear linear) r hr).2 info.1 hl same
  rw [eq] at sat
  change a v = !a v at sat
  cases h : a v <;> simp [h] at sat

theorem erase_of_linear_balanced {f : CNF Nat} (linear : LinearThree f)
    (balanced : PureSweep.BothSigns f) : erase f = f := by
  simp [erase,linear_balanced_no_selected linear balanced,IncidenceAutarky.kept]

theorem reduce_of_linear_balanced {f : CNF Nat} (linear : LinearThree f)
    (balanced : PureSweep.BothSigns f) : reduce f = none := by
  apply reduce_none_of_no_two
  intro ns used
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp used)
  rw [linear_balanced_zone_singleton linear balanced (CNF.mem_distinctVars.mp hv)]
  change 1 ≠ 2
  decide

/-- Even offering every pair cannot enable four unary cofactors on these inputs. -/
theorem linear_balanced_no_ready {f : CNF Nat} (linear : LinearThree f)
    (balanced : PureSweep.BothSigns f) {x y : Nat} (live : x ∈ f.vars) :
    ready (f,x,y) = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  let p : Input := (f,x,y)
  obtain ⟨diff,small⟩ := (ready_exact p).mp ok
  obtain ⟨r,hr,b,inRow,withoutY⟩ := linear_balanced_separates linear balanced live diff
  have shape := exact_three_of_linear linear r hr
  have notX : (x,!b) ∉ r := by
    intro on
    have equal := same_clause_literal shape.2 on inRow rfl
    have bad : (!b) = b := congrArg Prod.snd equal
    cases b <;> contradiction
  let mid := r.erase (x,b)
  have build : mid = r.filter (· ≠ (x,b)) := by
    change r.erase (x,b) = _
    rw [(shape.2.of_map Prod.fst).erase_eq_filter]
    apply List.filter_congr
    intro l _
    apply Bool.eq_iff_iff.mpr
    simp
  have old : r ∈ touched p := List.mem_filter.mpr
    ⟨hr,List.any_eq_true.mpr ⟨(x,b),inRow,by simp [p,pairNames]⟩⟩
  have inMid : mid ∈ (touched p).restrict x (!b) := CNF.mem_restrict.mpr
    ⟨r,old,notX,by simpa only [Bool.not_not] using build.symm⟩
  have midNoY : ∀ l ∈ mid, l.1 ≠ y := by
    intro l hl eq
    exact withoutY (support_mem.mpr ⟨l,List.mem_of_mem_erase hl,eq⟩)
  have final : mid ∈ frame p (!b) false := by
    refine CNF.mem_restrict.mpr ⟨mid,inMid,fun bad => (midNoY _ bad) rfl,?_⟩
    change mid.filter (fun l => decide (l ≠ (y,true))) = mid
    apply List.filter_eq_self.mpr
    intro l hl
    apply decide_eq_true
    intro eq
    exact midNoY l hl (show l.1 = y from congrArg Prod.fst eq)
  have tooBig : mid.length = 2 := by
    change (r.erase (x,b)).length = 2
    rw [List.length_erase_of_mem inRow,shape.1]
  have verify := small (!b) false mid final
  omega

theorem linear_balanced_offered_pair_declines {f : CNF Nat} (linear : LinearThree f)
    (balanced : PureSweep.BothSigns f) {x y : Nat} (live : x ∈ f.vars) :
    compile (f,x,y) = none := by
  simp [compile,linear_balanced_no_ready (y := y) linear balanced live]

theorem balanced_relabel {f : CNF Nat} (balanced : PureSweep.BothSigns f) (name : Nat → Nat) :
    PureSweep.BothSigns (f.relabel name) := by
  intro v hv b
  rw [CNF.vars_relabel] at hv
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
  obtain ⟨r,hr,lit⟩ := balanced x hx b
  exact ⟨r.relabel name,List.mem_map_of_mem (f := Clause.relabel name) hr,List.mem_map_of_mem lit⟩

theorem sweep_of_no_offer {f : CNF Nat} (no : reduce f = none) : sweep f = f := by
  have begin : advance (f,false) = (f,true) := by
    cases narrow : NAE.SharedSelectors.widthCheck f <;> simp [advance,narrow,no]
  rw [sweep,run,Function.iterate_succ_apply,begin,Function.iterate_fixed (advance_halted (s := (f,true)) rfl)]

private theorem shift_injective : Function.Injective (fun v : Nat => v+4) := fun _ _ h =>
  Nat.add_right_cancel h

private theorem padding_off_body (f : CNF Nat) :
    ∀ v ∈ padding.vars, v ∉ (f.relabel (·+4)).vars := by
  intro v here away
  have low : v < 4 := by
    change v ∈ ([0,1,0,1,2,3,2,3] : List Nat) at here
    simp only [List.mem_cons,List.not_mem_nil,or_false] at here
    rcases here with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [CNF.vars_relabel] at away
  obtain ⟨w,_,eq⟩ := List.mem_map.mp away
  omega

theorem source_sweep_linear_balanced {f : CNF Nat} (linear : LinearThree f)
    (balanced : PureSweep.BothSigns f) : sourceSweep f = f.relabel (·+4) := by
  have sh := relabel_linear linear shift_injective
  have sb := balanced_relabel balanced (·+4)
  have paddingErase : erase padding = [] := by decide +kernel
  rw [sourceSweep,earlyResidual,input_of_exact_three (exact_three_of_linear linear),
    IncidenceAutarky.erase_append_disjoint _ _ (padding_off_body f),paddingErase,List.nil_append,
    erase_of_linear_balanced sh sb,sweep_of_no_offer (reduce_of_linear_balanced sh sb)]

theorem finish_binary_declines_linear_balanced {f : CNF Nat} (linear : LinearThree f)
    (balanced : PureSweep.BothSigns f) (nonempty : f ≠ []) : finishBinary f = none := by
  obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil f nonempty
  have tooWide : (r.relabel (·+4)).length = 3 := by
    simpa only [Clause.relabel,List.length_map] using (linear.1 r hr).1
  rw [finishBinary,source_sweep_linear_balanced linear balanced]
  change (if (f.relabel (·+4)).all (fun l => decide (l.length ≤ 2))
    then some (TwoSAT.solve (f.relabel (·+4))) else none) = none
  have bad : ¬ ((f.relabel (·+4)).all (fun l => decide (l.length ≤ 2)) = true) := by
    intro model
    have thin := of_decide_eq_true (List.all_eq_true.mp model _ (List.mem_map_of_mem hr))
    omega
  exact ite_eq_right bad

end CanonicalResidual.IncidenceSaturated.Relative.Rounds.LinearFixed
