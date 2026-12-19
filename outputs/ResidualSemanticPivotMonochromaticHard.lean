import ResidualLinearDisjointPivot
import ResidualMonochromaticLinearPadding
import ResidualSemanticPivotHallNative
import ResidualIncidenceSaturatedRelativeLinearHard

namespace CanonicalResidual.SemanticPivotFactor

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Finset DistinctSupports
open ModThreeDense.MixedMasks.Relative
open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.LinearEncoding (relabel_linear support_relabel)
open IncidenceSaturated.Relative.Rounds.LinearFixed (balanced_relabel)

set_option maxHeartbeats 5150000
set_option maxRecDepth 22000
attribute [local irreducible] ComputableInPolyTime

private theorem row_relabel_inj {name : Nat → Nat} (inj : Function.Injective name) :
    Function.Injective (Clause.relabel name) := by
  apply List.map_injective_iff.mpr
  rintro ⟨x,a⟩ ⟨y,b⟩ eq
  change (name x,a) = (name y,b) at eq
  obtain ⟨key,bit⟩ := Prod.mk.inj eq
  exact Prod.ext (inj key) bit

private theorem dense_relabel {f : CNF Nat} (dense : CNFPinHall.Dense f) {name : Nat → Nat}
    (inj : Function.Injective name) : CNFPinHall.Dense (f.relabel name) := by
  intro v live
  rw [CNF.vars_relabel] at live
  obtain ⟨u,used,rfl⟩ := List.mem_map.mp live
  let source := f.toFinset.filter (fun r => u ∈ support r)
  have subset : source.image (Clause.relabel name) ⊆ (f.relabel name).toFinset.filter (fun r => name u ∈ support r) := by
    intro r hr
    obtain ⟨q,seen,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨before,key⟩ := Finset.mem_filter.mp seen
    refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_toFinset.mp before)),?_⟩
    rw [support_relabel]
    exact Finset.mem_image.mpr ⟨u,key,rfl⟩
  have count := Finset.card_le_card subset
  rw [Finset.card_image_of_injective _ (row_relabel_inj inj)] at count
  exact (dense u used).trans count

theorem solveWithHall_declines_linear {f : CNF Nat} (shape : HornPair.LinearThree f) (nd : f.Nodup)
    (both : PureSweep.BothSigns f) (dense : CNFPinHall.Dense f) (nonempty : f ≠ []) : solveWithHall f = none := by
  have injective : Function.Injective DemandSharedSign.signName := by
    intro x y eq
    unfold DemandSharedSign.signName at eq
    omega
  have signedShape : HornPair.LinearThree (signed f) := relabel_linear shape injective
  have signedNd : (signed f).Nodup := nd.map (row_relabel_inj injective)
  have signedBoth : PureSweep.BothSigns (signed f) := balanced_relabel both _
  have signedDense : CNFPinHall.Dense (signed f) := dense_relabel dense injective
  have fw (r : Clause Nat) (used : r ∈ f) : r.length ≤ 3 := (shape.1 r used).1.le
  have sw (r : Clause Nat) (used : r ∈ signed f) : r.length ≤ 3 := (signedShape.1 r used).1.le
  have trim : trimSigned f = signed f := CNFPinHall.trim_eq_of_dense (signed f,[]) sw signedDense
  have refused := DisjointPhases.linear_pick_none signedShape signedNd signedBoth
  have unchanged : step (signed f) = signed f := by simp [step,refused]
  have stable : prepare (signed f) = signed f := Function.iterate_fixed unchanged _
  have notThin : thin (signed f) = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨r,used⟩ := List.exists_mem_of_ne_nil f nonempty
    have inSigned : r.relabel DemandSharedSign.signName ∈ signed f := List.mem_map_of_mem used
    have bad := thin_exact.mp yes _ inSigned
    have size := (signedShape.1 _ inSigned).1
    omega
  simp [solveWithHall,withinThree_exact.mpr fw,trim,solve,withinThree_exact.mpr sw,stable,notThin]

def solveJoint (f : CNF Nat) : Option Bool :=
  if withinThree f then solveWithHall (UniformAutarky.prepare f) else some false

theorem solveJoint_exact {f : CNF Nat} {b : Bool} (hit : solveJoint f = some b) : b = true ↔ f ∈ ThreeSAT := by
  unfold solveJoint at hit
  split at hit
  · rename_i width
    have safeWidth : ∀ r ∈ UniformAutarky.prepare f,r.length ≤ 3 :=
      fun r hr => withinThree_exact.mp width r ((UniformAutarky.prepare_sublist f).subset hr)
    have check := (solveWithHall_exact hit).trans (and_iff_right safeWidth)
    exact check.trans ((UniformAutarky.prepare_sat f).trans (and_iff_right (withinThree_exact.mp width)).symm)
  · rename_i wide
    obtain rfl := (Option.some.inj hit).symm
    exact iff_of_false Bool.false_ne_true (fun yes => wide (withinThree_exact.mpr yes.1))

theorem solveJoint_poly : ComputableInPolyTime solveJoint encCNF (encOption encBool) :=
  withinThree_poly.ite (solveWithHall_poly.comp UniformAutarky.prepare_poly) (const (some false))

namespace HardImage

open MonochromaticLinearPadding (pad gadget table)
open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences
open IncidenceSaturated.Relative.Rounds.LinearFixed (hard_input_sat)

private abbrev C := encCNF
private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow

def source (f : CNF Nat) : CNF Nat := LinearEncoding.reduce (toEUThreeSAT (toPositiveOneInExactThreeSATThree f))

def image (f : CNF Nat) : CNF Nat := (pad (source f)).dedup

private theorem pad_poly : ComputableInPolyTime pad C C := by
  let homeName : ComputableInPolyTime DenseLinearPadding.home N N := binary_mul' (const 16) id'
  let original := CNF.computableInPolyTime_relabel homeName
  let packet := encPair N R
  let getName := homeName.comp (fst packet L).fst'
  let literal := snd packet L
  let read := (binary_add' getName literal.fst').prod literal.snd'
  have row : ComputableInPolyTime (fun p : Nat × Clause Nat => p.2.relabel (DenseLinearPadding.localName p.1))
      (encPair N R) R := mapWithInput (snd N R) read
  have block : ComputableInPolyTime gadget N C := by
    change ComputableInPolyTime _ N (encList R)
    exact mapWithInput (f := fun (v : Nat) r => r.relabel (DenseLinearPadding.localName v))
      (const (encIn := N) (encOut := encList R) table) row
  have attachments := flatMapWithInput (f := fun (_ : CNF Nat) v => gadget v)
    (CNF.computableInPolyTime_distinctVars N) (block.comp (snd C N))
  exact listAppend' original attachments

theorem image_poly : ComputableInPolyTime image C C :=
  (AutarkyProfile.dedup_poly R).comp (pad_poly.comp (LinearEncoding.reduce_poly.comp
    (computableInPolyTime_toEUThreeSAT.comp computableInPolyTime_toPositiveOneInExactThreeSATThree)))

theorem image_sat (f : CNF Nat) : (image f).Satisfiable ↔ f ∈ ThreeSAT := by
  have dedup : (image f).Satisfiable ↔ (pad (source f)).Satisfiable :=
    exists_congr fun a => by rw [image,WidthThreeProjection.dedup_eval]
  exact dedup.trans ((MonochromaticLinearPadding.pad_sat _).trans
    ((DenseLinearPadding.pad_sat _).symm.trans (hard_input_sat f)))

theorem image_shape (f : CNF Nat) : HornPair.LinearThree (image f) ∧ (image f).Nodup ∧
    CNFPinHall.Dense (image f) ∧ UniformAutarky.MonochromaticOccurrences (image f) ∧ image f ≠ [] := by
  have base := LinearEncoding.reduce_linear (toEUThreeSAT (toPositiveOneInExactThreeSATThree f))
  have linear := MonochromaticLinearPadding.pad_linear base.1
  have dense : CNFPinHall.Dense (pad (source f)) := MonochromaticLinearPadding.pad_dense base.1
  have preserved : (image f).vars ⊆ (pad (source f)).vars := by
    intro v hv
    obtain ⟨r,hr,b,used⟩ := CNF.mem_vars.mp hv
    exact CNF.mem_vars.mpr ⟨r,List.mem_dedup.mp hr,b,used⟩
  refine ⟨⟨fun r hr => linear.1 r (List.mem_dedup.mp hr),
    fun r hr q hq ne => linear.2 r (List.mem_dedup.mp hr) q (List.mem_dedup.mp hq) ne⟩,
    List.nodup_dedup _,?_,?_,?_⟩
  · intro v seen
    change 4 ≤ ((pad (source f)).dedup.toFinset.filter (fun r => v ∈ support r)).card
    rw [List.toFinset_dedup]
    exact dense v (preserved seen)
  · intro v seen b
    obtain ⟨r,used,present,all⟩ := MonochromaticLinearPadding.pad_mono (source f) _ (preserved seen) b
    exact ⟨r,List.mem_dedup.mpr used,present,all⟩
  · intro no
    obtain ⟨r,used⟩ := List.exists_mem_of_ne_nil (source f) base.2
    have inImage : r.relabel DenseLinearPadding.home ∈ image f := List.mem_dedup.mpr
      (List.mem_append_left _ (List.mem_map_of_mem used))
    simp [no] at inImage

theorem image_declines (f : CNF Nat) : solveJoint (image f) = none := by
  obtain ⟨linear,nd,dense,mono,nonempty⟩ := image_shape f
  have before := UniformAutarky.prepare_of_fixed (UniformAutarky.fixed_of_monochromatic mono true)
    (UniformAutarky.fixed_of_monochromatic mono false)
  have both : PureSweep.BothSigns (image f) := by
    intro v live b
    obtain ⟨r,hr,lit,_⟩ := mono v live b
    exact ⟨r,hr,lit⟩
  have shape : withinThree (image f) = true := withinThree_exact.mpr (fun r hr => (linear.1 r hr).1.le)
  rw [solveJoint,ite_eq_left shape,before]
  exact solveWithHall_declines_linear linear nd both dense nonempty

def UnresolvedSAT : Set (CNF Nat) := {f | solveJoint f = none ∧ f ∈ ThreeSAT}

theorem image_reduction : PolyTimeReducible C C ThreeSAT UnresolvedSAT := by
  refine ⟨image,image_poly,fun f => ?_⟩
  have width : ∀ r ∈ image f,r.length ≤ 3 := fun r hr => ((image_shape f).1.1 r hr).1.le
  exact ⟨fun yes => ⟨image_declines f,width,(image_sat f).mpr yes⟩,fun yes => (image_sat f).mp yes.2.2⟩

theorem unresolved_complete : NPComplete C UnresolvedSAT := by
  have back : PolyTimeReducible C C UnresolvedSAT ThreeSAT := by
    let miss := beq solveJoint_poly (const none)
    refine ⟨fun f => if solveJoint f == none then f else [[]],miss.ite id' (const [[]]),fun f => ?_⟩
    by_cases h : solveJoint f = none
    · simp [UnresolvedSAT,h]
    · have falseLaw : ([[]] : CNF Nat) ∉ ThreeSAT := by
        rintro ⟨_,a,no⟩
        simp [CNF.eval_cons,Clause.eval_nil] at no
      simp [UnresolvedSAT,h,falseLaw]
  exact ⟨back.mem_NP ThreeSAT_npComplete.1,ThreeSAT_npComplete.2.trans image_reduction⟩

theorem P_eq_NP_of_image_solver (ask : CNF Nat → Bool) (time : ComputableInPolyTime ask C B)
    (correct : ∀ f,ask (image f) = true ↔ (image f).Satisfiable) {A : Type} (enc : A ↪ List Bool) :
    P enc = NP enc :=
  PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (ask ∘ image) (time.comp image_poly)
    (fun f => (correct f).trans (image_sat f)) enc

end HardImage

end CanonicalResidual.SemanticPivotFactor
