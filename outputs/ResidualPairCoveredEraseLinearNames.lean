import ResidualPairCoveredEraseClosure
import ResidualCoveredPivotLinear
import ResidualHornOrientation

namespace CanonicalResidual.PairCoveredErase

open Cslib.Logic.PL Finset
open HornPair (LinearThree)
open CanonicalResidual.PhaseJoin.Cofactor.HornBlock

set_option maxHeartbeats 720000

private theorem name_count_mono {f g : CNF Nat} (sub : f ⊆ g) : f.distinctVars.length ≤ g.distinctVars.length := by
  have included : f.distinctVars.toFinset ⊆ g.distinctVars.toFinset := by
    intro v hv
    obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp (List.mem_toFinset.mp hv))
    exact List.mem_toFinset.mpr (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,sub hr,b,hl⟩))
  have bound := Finset.card_le_card included
  rwa [List.toFinset_card_of_nodup (CNF.nodup_distinctVars _),List.toFinset_card_of_nodup (CNF.nodup_distinctVars _)] at bound

theorem step_name_drop {f : CNF Nat} {p : Nat × Nat} (found : pick f = some p) (apart : p.1 ≠ p.2) :
    (step f).distinctVars.length + 2 ≤ f.distinctVars.length := by
  obtain ⟨hu,hv,_⟩ := pick_sound found
  have inside : (step f).distinctVars.toFinset ⊆ (f.distinctVars.toFinset.erase p.1).erase p.2 := by
    intro v hv
    obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp (List.mem_toFinset.mp hv))
    rw [step,found,Option.elim_some,PairUniversalErase.outside_eq_erase] at hr
    obtain ⟨used,free⟩ := UniformAutarky.mem_erase.mp hr
    have no : v ≠ p.1 ∧ v ≠ p.2 := by simpa using free (v,b) hl
    exact Finset.mem_erase.mpr ⟨no.2,Finset.mem_erase.mpr ⟨no.1,List.mem_toFinset.mpr
      (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,used,b,hl⟩))⟩⟩
  have hU : p.1 ∈ f.distinctVars.toFinset := List.mem_toFinset.mpr (CNF.mem_distinctVars.mpr hu)
  have hV : p.2 ∈ f.distinctVars.toFinset.erase p.1 := Finset.mem_erase.mpr
    ⟨Ne.symm apart,List.mem_toFinset.mpr (CNF.mem_distinctVars.mpr hv)⟩
  have bound := Finset.card_le_card inside
  have two : 2 ≤ f.distinctVars.toFinset.card := Finset.one_lt_card.mpr ⟨p.1,hU,p.2,(Finset.mem_erase.mp hV).2,apart⟩
  rw [Finset.card_erase_of_mem hV,Finset.card_erase_of_mem hU,List.toFinset_card_of_nodup (CNF.nodup_distinctVars _),
    List.toFinset_card_of_nodup (CNF.nodup_distinctVars _)] at bound
  rw [List.toFinset_card_of_nodup (CNF.nodup_distinctVars _)] at two
  omega

theorem closure_name_drop_linear {f : CNF Nat} (shape : LinearThree f) (both : PureSweep.BothSigns f) {p : Nat × Nat}
    (uLive : p.1 ∈ f.vars) (vLive : p.2 ∈ f.vars) (ready : safe (f,p) = true) :
    (closure f).distinctVars.length + 2 ≤ f.distinctVars.length := by
  have chosen : ∃ q,pick f = some q := by
    rcases p with ⟨u,v⟩
    cases h : pick f with
    | none => exact (Bool.false_ne_true (((pick_none_iff f).mp h u uLive v vLive).symm.trans ready)).elim
    | some q => exact ⟨q,rfl⟩
  obtain ⟨⟨u,v⟩,found⟩ := chosen
  obtain ⟨hu,_,hit⟩ := pick_sound found
  have apart : u ≠ v := by
    intro eq
    subst v
    have one := diagonal_implies_single u hit
    exact (CoveredPivot.Linear.safe_iff_unipolar shape u).mp one ⟨both u hu true,both u hu false⟩
  have count := step_name_drop found apart
  have noGrowth : (closure f).distinctVars.length ≤ (step f).distinctVars.length := by
    cases h : f.length with
    | zero => have shorter := step_drops found; omega
    | succ n =>
      rw [closure,h,Function.iterate_succ_apply]
      exact name_count_mono (rounds_sublist (step f) n).subset
  omega

private theorem horn_positive_bound (f : CNF Nat) (oriented : f.IsHorn) :
    (f.flatMap (fun r => r.filter Prod.snd)).length ≤ f.length := by
  induction f with
  | nil => exact le_rfl
  | cons r rest ih =>
    have first : (r.filter Prod.snd).length ≤ 1 := oriented r List.mem_cons_self
    have tail := ih (fun q hq => oriented q (List.mem_cons_of_mem _ hq))
    change ((r.filter Prod.snd) ++ rest.flatMap (fun q => q.filter Prod.snd)).length ≤ rest.length+1
    rw [List.length_append]
    omega

theorem both_signs_block_horn {f : CNF Nat} (both : PureSweep.BothSigns f) (more : f.length < f.distinctVars.length) :
    ¬ Orientation.Renamable f := by
  rintro ⟨mask,oriented⟩
  let after := PolarityChange.formula mask f
  let positive := after.flatMap (fun r => r.filter Prod.snd)
  have represented : f.distinctVars.toFinset ⊆ (positive.map Prod.fst).toFinset := by
    intro v hv
    have live := CNF.mem_distinctVars.mp (List.mem_toFinset.mp hv)
    obtain ⟨r,hr,hl⟩ := both v live (SignedPropagationSubstitution.signedValue true (mask v))
    have hit : (v,true) ∈ PolarityChange.row mask r := by
      apply List.mem_map.mpr
      refine ⟨_,hl,?_⟩
      cases h : mask v <;> simp [PolarityChange.lit,SignedPropagationSubstitution.signedValue,h]
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(v,true),List.mem_flatMap.mpr
      ⟨PolarityChange.row mask r,List.mem_map_of_mem hr,List.mem_filter.mpr ⟨hit,rfl⟩⟩,rfl⟩)
  have count := (Finset.card_le_card represented).trans (List.toFinset_card_le (positive.map Prod.fst))
  rw [List.toFinset_card_of_nodup (CNF.nodup_distinctVars _),List.length_map] at count
  have upper := horn_positive_bound after oriented
  have same : after.length = f.length := List.length_map _
  exact (Nat.not_le_of_gt more) (count.trans (upper.trans_eq same))

end CanonicalResidual.PairCoveredErase
