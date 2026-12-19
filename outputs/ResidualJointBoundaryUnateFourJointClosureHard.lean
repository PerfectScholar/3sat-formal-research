import ResidualJointBoundaryUnateFourJointClosure
import ResidualIncidenceSaturatedRelativeLinearHard

namespace CanonicalResidual.WideAuxiliary.JointBoundary.UnateFour.PrivateSplits.PairScan.JointClosure

open Cslib.Logic.PL Cslib.Complexity DistinctSupports
open ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.Barrier (padding)
open ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.GlobalFailure.Signed.Trace
  (earlyResidual input_of_exact_three)
open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.LinearEncoding (relabel_linear)
open IncidenceSaturated.Relative.Rounds.LinearFixed (balanced_relabel erase_of_linear_balanced)
open IncidenceSaturated.Relative.Rounds.LinearFixed
  (hardInput hardImage hard_input_dense hard_input_shape hard_image_shape hard_image_sat hard_image_poly hard_input_pass)

set_option maxHeartbeats 1600000
set_option maxRecDepth 15500

theorem no_extract_of_degree {f : CNF Nat} {v : Nat}
    (degree : 2 < (f.toFinset.filter fun r => v ∈ support r).card) : extract f v = none := by
  have filter_eq : (incident f v).toFinset = f.toFinset.filter (fun r => v ∈ support r) := by
    ext r
    simp only [incident,List.mem_toFinset,List.mem_filter,Finset.mem_filter,IncidenceAutarky.touch,
      List.any_eq_true,List.contains_iff_mem,List.mem_singleton,support_mem]
  have bound : 2 < (incident f v).length := by
    rw [← filter_eq] at degree
    exact degree.trans_le (List.toFinset_card_le _)
  unfold extract read
  rw [ite_eq_right]
  intro yes
  have : (incident f v).length = 2 := beq_iff_eq.mp yes
  omega

theorem dense_catalog_empty {f : CNF Nat} (dense : CNFPinHall.Dense f) : catalog f = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro p hp
  have live : p.1 ∈ f.vars := CNF.mem_distinctVars.mp
    ((catalog_pivots f).subset (List.mem_map_of_mem hp))
  have enough := dense p.1 live
  have no := no_extract_of_degree (show 2 < (f.toFinset.filter fun r => p.1 ∈ support r).card by omega)
  have yes := gather_verified f _ p hp
  rw [no] at yes
  contradiction

theorem dense_no_admissible {f : CNF Nat} (dense : CNFPinHall.Dense f) :
    ∀ ps,¬ Admissible f ps := by
  intro ps h
  have empty : ps = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro p used
    have inRaw := h.1 used
    simp [dense_catalog_empty dense] at inRaw
  have count := (splice_shapes h.2.2.2).1
  simp [empty] at count

private theorem relabel_clause_injective {name : Nat → Nat} (inj : Function.Injective name) :
    Function.Injective (Clause.relabel name) := by
  apply List.map_injective_iff.mpr
  rintro ⟨x,a⟩ ⟨y,b⟩ eq
  change (name x,a) = (name y,b) at eq
  obtain ⟨names,signs⟩ := Prod.mk.inj eq
  rw [inj names,signs]

theorem dense_relabel {f : CNF Nat} (dense : CNFPinHall.Dense f)
    {name : Nat → Nat} (inj : Function.Injective name) : CNFPinHall.Dense (f.relabel name) := by
  intro v live
  rw [CNF.vars_relabel] at live
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp live
  let old := f.toFinset.filter (fun r => x ∈ support r)
  have included : old.image (Clause.relabel name) ⊆
      (f.relabel name).toFinset.filter (fun r => name x ∈ support r) := by
    intro q used
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp used
    obtain ⟨source,on⟩ := Finset.mem_filter.mp hr
    apply Finset.mem_filter.mpr
    refine ⟨List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_toFinset.mp source)),?_⟩
    obtain ⟨l,hl,eq⟩ := support_mem.mp on
    exact support_mem.mpr ⟨(name l.1,l.2),List.mem_map_of_mem (f := Prod.map name id) hl,congrArg name eq⟩
  have bound := Finset.card_le_card included
  rw [Finset.card_image_of_injective _ (relabel_clause_injective inj)] at bound
  exact (dense x hx).trans bound

theorem hard_image_no_next (f : CNF Nat) : next (hardImage f) = none := by
  have dense : CNFPinHall.Dense (hardImage f) := by
    change CNFPinHall.Dense (IncidenceSaturated.Relative.Rounds.sourceSweep (hardInput f))
    rw [hard_input_pass]
    exact dense_relabel (hard_input_dense f) (fun _ _ h => Nat.add_right_cancel h)
  exact next_none.mpr ⟨(hard_image_shape f).2.2,dense_no_admissible dense⟩

theorem hard_image_joint_fixed (f : CNF Nat) : close (hardImage f) = hardImage f := by
  have halt : step (hardImage f) = hardImage f := by simp [step,hard_image_no_next f]
  exact Function.iterate_fixed halt _

def JointCoreSAT : Set (CNF Nat) :=
  {f | (∀ r ∈ f,r.length ≤ 3) ∧ next f = none ∧ f.Satisfiable}

theorem joint_core_npHard : NPHard encCNF JointCoreSAT := by
  refine ThreeSAT_npHard.trans ⟨hardImage,hard_image_poly,?_⟩
  intro f
  constructor
  · intro yes
    have width : ∀ r ∈ hardImage f,r.length ≤ 3 := fun r hr => ((hard_image_shape f).1.1 r hr).1.le
    exact ⟨width,hard_image_no_next f,(hard_image_sat f).mpr yes⟩
  · intro yes
    exact (hard_image_sat f).mp yes.2.2

private theorem exact_shape {f : CNF Nat} (linear : HornPair.LinearThree f) : f.IsExactThreeDistinct := by
  intro r hr
  have shape := linear.1 r hr
  refine ⟨shape.1,List.nodup_iff_length_dedup_eq.mpr ?_⟩
  rw [← List.card_toFinset,List.length_map,shape.1]
  exact shape.2

private theorem padding_disjoint (f : CNF Nat) : ∀ v ∈ padding.vars,v ∉ (f.relabel (·+4)).vars := by
  intro v here away
  have low : v < 4 := by
    change v ∈ ([0,1,0,1,2,3,2,3] : List Nat) at here
    simp only [List.mem_cons,List.not_mem_nil,or_false] at here
    rcases here with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [CNF.vars_relabel] at away
  obtain ⟨w,_,eq⟩ := List.mem_map.mp away
  omega

theorem hard_image_survives_source (f : CNF Nat) : sourceClose (hardInput f) = hardImage f := by
  let g := hardInput f
  have lin := (hard_input_shape f).1
  have both := (hard_input_shape f).2.1
  have shifted := relabel_linear lin (name := (·+4)) (fun _ _ h => Nat.add_right_cancel h)
  have early : earlyResidual g = g.relabel (·+4) := by
    have cleanPad : IncidenceAutarky.erase padding = [] := by decide +kernel
    rw [earlyResidual,input_of_exact_three (exact_shape lin),
      IncidenceAutarky.erase_append_disjoint _ _ (padding_disjoint g),cleanPad,List.nil_append,
      erase_of_linear_balanced shifted (balanced_relabel both (·+4))]
  have same : hardImage f = g.relabel (·+4) := hard_input_pass f
  rw [sourceClose,early,← same,hard_image_joint_fixed]

def SourceImageSAT : Set (CNF Nat) :=
  {g | g ∈ Set.range (fun f => sourceClose (hardInput f)) ∧ g.Satisfiable}

theorem joint_source_image_npHard : NPHard encCNF SourceImageSAT := by
  refine ThreeSAT_npHard.trans ⟨hardImage,hard_image_poly,?_⟩
  intro f
  constructor
  · intro yes
    exact ⟨⟨f,hard_image_survives_source f⟩,(hard_image_sat f).mpr yes⟩
  · intro yes
    exact (hard_image_sat f).mp yes.2

end CanonicalResidual.WideAuxiliary.JointBoundary.UnateFour.PrivateSplits.PairScan.JointClosure
