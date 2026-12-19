import ResidualThreeAnchorCubeBarrier
import ResidualUniformAutarkyAttachment
import ResidualJointBoundaryUnateFourJointClosureNative

namespace CanonicalResidual.ThreeAnchorCube

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SignedPropagationSubstitution (signedValue)
open PortedLinearPadding (home address)
open UniformAutarky.Attachment (Paid step_append)
open BinaryBankHull.UnitAnchor.Adaptive.ScopeProjection (width_iff width_poly)

set_option maxHeartbeats 2100000
set_option maxRecDepth 18500

def mask (v : Nat) : Bool := !(PortedCube.model false (v % 32))

def recover (f : CNF Nat) : CNF Nat :=
  PolarityChange.formula mask (UniformAutarky.step (PolarityChange.formula mask f) true)

theorem recover_sat (f : CNF Nat) : (recover f).Satisfiable ↔ f.Satisfiable :=
  (PolarityChange.formula_sat ..).trans ((UniformAutarky.step_sat ..).trans (PolarityChange.formula_sat ..))

theorem recover_sublist (f : CNF Nat) : (recover f).Sublist f := by
  have sub := (UniformAutarky.step_sublist (PolarityChange.formula mask f) true).map (PolarityChange.row mask)
  change (recover f).Sublist (PolarityChange.formula mask (PolarityChange.formula mask f)) at sub
  rwa [PolarityChange.formula_inverse] at sub

private theorem mod_home (n v : Nat) : home (stride n) v % 32 = 0 := by
  simp only [home,stride,Nat.mul_assoc,Nat.mul_mod_right]

private theorem mod_address (n root i k : Nat) (hk : k < 27) :
    address (stride n) root (place i k) % 32 = k := by
  unfold address
  rw [Nat.add_mod,mod_home,zero_add,Nat.mod_mod,place_mod _ hk]

private theorem head_mask (n v : Nat) : mask (home (stride n) v) = true := by
  unfold mask
  rw [mod_home]
  decide +kernel

private theorem signed_core (n : Nat) (f : CNF Nat) :
    PolarityChange.formula mask (f.relabel (home (stride n))) =
      (PolarityChange.formula (fun _ => true) f).relabel (home (stride n)) := by
  unfold PolarityChange.formula CNF.relabel
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  intro r _
  unfold Clause.relabel PolarityChange.row
  simp only [Function.comp_apply]
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  rintro ⟨v,b⟩ _
  simp [PolarityChange.lit,Function.comp_def,head_mask]

private def added (n : Nat) (f : CNF Nat) : CNF Nat :=
  f.distinctVars.flatMap (PortedLinearPadding.block (stride n) (table n))

private theorem pad_paid {n : Nat} (positive : 0 < n) (f : CNF Nat) {r : Clause Nat}
    (hr : r ∈ PolarityChange.formula mask (added n f)) :
    Paid ((PolarityChange.formula (fun _ => true) f).relabel (home (stride n))) true r := by
  obtain ⟨row,raw,rfl⟩ := List.mem_map.mp hr
  obtain ⟨root,_,inBlock⟩ := List.mem_flatMap.mp raw
  obtain ⟨base,hbase,rfl⟩ := List.mem_map.mp inBlock
  obtain ⟨i,hi,inCopy⟩ := List.mem_flatMap.mp hbase
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp inCopy
  obtain ⟨l,hl,off,hit⟩ := always_private_literal hq
  let v := address (stride n) root (place i l.1)
  have good : (v,l.2) ∈ (q.relabel (place i)).relabel (address (stride n) root) :=
    List.mem_map_of_mem (f := Prod.map (address (stride n) root) id)
      (List.mem_map_of_mem (f := Prod.map (place i) id) hl)
  have localLive := CNF.mem_vars.mpr ⟨q,hq,l.2,hl⟩
  have hk := PortedCube.table_range localLive
  have nameLive := live (List.mem_range.mp hi) hk
  have remains : place i l.1 ≠ 0 := by
    simp only [place,off,ite_false]
    omega
  have privateName : v ∉ ((PolarityChange.formula (fun _ => true) f).relabel (home (stride n))).vars := by
    rw [CNF.vars_relabel]
    intro used
    obtain ⟨x,_,eq⟩ := List.mem_map.mp used
    rw [PortedLinearPadding.home_eq] at eq
    exact remains ((PortedLinearPadding.address_eq (shape_template positive).positive (shape_template positive).positive
      ((shape_template positive).range _ nameLive) eq).2.symm)
  refine ⟨PolarityChange.lit mask (v,l.2),List.mem_map_of_mem good,privateName,?_⟩
  change signedValue l.2 (mask v) = true
  unfold mask v
  rw [mod_address n root i _ hk,hit]
  cases l.2 <;> rfl

theorem recover_image {n : Nat} (positive : 0 < n) (f : CNF Nat) :
    recover (image n f) =
      (PolarityChange.formula (fun _ => true)
        (UniformAutarky.step (PolarityChange.formula (fun _ => true) f) true)).relabel (home (stride n)) := by
  have eq : PolarityChange.formula mask (image n f) =
      (PolarityChange.formula (fun _ => true) f).relabel (home (stride n)) ++
        PolarityChange.formula mask (added n f) := by
    rw [← signed_core]
    exact List.map_append ..
  have inj : Function.Injective (home (stride n)) := by
    intro v w eq
    apply Nat.eq_of_mul_eq_mul_left (shape_template positive).positive
    exact eq
  rw [recover,eq,step_append inj (fun _ hr => pad_paid positive f hr),signed_core]

theorem recover_source_sublist {n : Nat} (positive : 0 < n) (f : CNF Nat) :
    (recover (image n f)).Sublist (f.relabel (home (stride n))) := by
  have sub := (UniformAutarky.step_sublist (PolarityChange.formula (fun _ => true) f) true).map
    (PolarityChange.row (fun _ => true))
  change (PolarityChange.formula (fun _ => true)
    (UniformAutarky.step (PolarityChange.formula (fun _ => true) f) true)).Sublist
    (PolarityChange.formula (fun _ => true) (PolarityChange.formula (fun _ => true) f)) at sub
  rw [PolarityChange.formula_inverse] at sub
  rw [recover_image positive]
  exact sub.map (Clause.relabel (home (stride n)))

theorem removed_rows {n : Nat} (positive : 0 < n) (f : CNF Nat) :
    (recover (image n f)).length + 36*n*f.numVars ≤ (image n f).length := by
  have bounded : (recover (image n f)).length ≤ f.length := by
    simpa only [CNF.relabel,List.length_map] using (recover_source_sublist positive f).length_le
  rw [image_size]
  exact Nat.add_le_add_right bounded _

private theorem mask_poly : ComputableInPolyTime mask encNat encBool := by
  let on := (List.range 32).filter (PortedCube.model false)
  have slot := binary_mod' (id' (encIn := encNat)) (const 32)
  have lookup := bool_not.comp (contains (const (encOut := encList encNat) on) slot)
  apply lookup.of_enc_eq
  intro v
  have h : on.contains (v%32) = PortedCube.model false (v%32) := Bool.eq_iff_iff.mpr (by
    rw [List.contains_iff_mem]
    simp [on,Nat.mod_lt v (by decide : 0 < 32)])
  change encBool (mask v) = encBool (!(on.contains (v%32)))
  rw [mask,h]

private theorem signed_poly : ComputableInPolyTime (PolarityChange.formula mask) encCNF encCNF := by
  let l := fst encNat encBool
  let s := snd encNat encBool
  exact map (map (l.prod ((mask_poly.comp l).ite (bool_not.comp s) s)))

attribute [local irreducible] PolarityChange.formula UniformAutarky.step in
theorem recover_poly : ComputableInPolyTime recover encCNF encCNF := by
  unfold recover
  exact signed_poly.comp ((UniformAutarky.step_poly true).comp signed_poly)

open WideAuxiliary.JointBoundary.UnateFour.PrivateSplits.PairScan.JointClosure
  (attemptFinish attempt_finish_exact attempt_finish_poly)

def tryAfterRecovery (f : CNF Nat) : Option Bool :=
  if NAE.SharedSelectors.widthCheck f then attemptFinish (recover f) else some false

theorem try_after_recovery_exact {f : CNF Nat} {b : Bool} (hit : tryAfterRecovery f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  by_cases width : NAE.SharedSelectors.widthCheck f = true
  · rw [tryAfterRecovery,ite_eq_left width] at hit
    have old := (width_iff _).mp width
    have new : ∀ r ∈ recover f,r.length ≤ 3 := fun r hr => old r ((recover_sublist f).subset hr)
    exact (attempt_finish_exact hit).trans
      ((and_iff_right new).trans ((recover_sat f).trans (and_iff_right old).symm))
  · rw [tryAfterRecovery,ite_eq_right width] at hit
    cases Option.some.inj hit
    exact ⟨fun no => Bool.noConfusion no,fun yes => (width ((width_iff _).mpr yes.1)).elim⟩

attribute [local irreducible] attemptFinish recover in
theorem try_after_recovery_poly : ComputableInPolyTime tryAfterRecovery encCNF (encOption encBool) := by
  unfold tryAfterRecovery
  exact width_poly.ite
    (ComputableInPolyTime.comp (f := attemptFinish) (g := recover) attempt_finish_poly recover_poly) (const (some false))

open IncidenceSaturated.Relative.Rounds.LinearFixed (hardInput hard_input_poly hard_input_sat)

def RecoveredImageSAT (n : Nat) : Set (CNF Nat) :=
  {g | g ∈ Set.range (fun f => recover (image n (hardInput f))) ∧ g.Satisfiable}

attribute [local irreducible] recover image hardInput in
theorem recovered_image_npHard {n : Nat} (positive : 0 < n) : NPHard encCNF (RecoveredImageSAT n) := by
  let make := fun f => recover (image n (hardInput f))
  have cost : ComputableInPolyTime make encCNF encCNF :=
    recover_poly.comp ((image_poly n).comp hard_input_poly)
  refine ThreeSAT_npHard.trans ⟨make,cost,?_⟩
  intro f
  have yes : (make f).Satisfiable ↔ f ∈ ThreeSAT :=
    (recover_sat _).trans ((image_sat positive _).trans (hard_input_sat f))
  exact ⟨fun model => ⟨⟨f,rfl⟩,yes.mpr model⟩,fun hit => yes.mp hit.2⟩

end CanonicalResidual.ThreeAnchorCube
