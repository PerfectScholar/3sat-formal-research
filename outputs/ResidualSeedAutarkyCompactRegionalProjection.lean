import ResidualSeedAutarkyCompactCoverSearchNative
import ResidualBinaryFrameSharedProjectionNative
import ResidualJointPhaseHullNative
import ResidualJointPivotNative

namespace CanonicalResidual.SeedAutarky.Compact.Paired.RegionalProjection

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.BinaryFrameMonomials.SharedProjection (clauseCheck clauseCheck_exact clauseCheck_poly)
open GuardedCoreProjection (Projects)
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain

set_option maxRecDepth 14000
set_option maxHeartbeats 3500000

def project (f : CNF Nat) (ports : List Nat) : CNF Nat :=
  let table := GuardImplicationTable.build f
  (BinaryCoreSummary.catalog ports).filter (clauseCheck table)

theorem project_shape {f : CNF Nat} {ports : List Nat} {r : Clause Nat} (seen : r ∈ project f ports) :
    r.length ≤ 2 ∧ ∀ l ∈ r, l.1 ∈ ports :=
  (BinaryCoreSummary.catalog_spec _ _).mp (List.mem_filter.mp seen).1

private theorem project_eq (f : CNF Nat) (ports : List Nat) (binary : ∀ r ∈ f,r.length ≤ 2) :
    project f ports = GuardPrivate.summary f ports := by
  apply List.filter_congr
  intro r listed
  exact Bool.eq_iff_iff.mpr ((clauseCheck_exact binary r ((BinaryCoreSummary.catalog_spec _ _).mp listed).1).trans
    (GuardPrivate.rejects_exact binary r).symm)

theorem project_exact {f : CNF Nat} (binary : ∀ r ∈ f,r.length ≤ 2) (ports : List Nat) (a : Nat → Bool) :
    (project f ports).eval a = true ↔ Projects f ports a := by
  let active := ports.filter f.distinctVars.contains
  have inside : active ⊆ f.vars := fun _ used => CNF.mem_distinctVars.mp
    (List.contains_iff_mem.mp (List.mem_filter.mp used).2)
  have cut : ∀ {v}, v ∈ ports → v ∈ f.vars → v ∈ active := fun used read =>
    List.mem_filter.mpr ⟨used,List.contains_iff_mem.mpr (CNF.mem_distinctVars.mpr read)⟩
  rw [project_eq f ports binary]
  constructor
  · intro yes
    have smaller : (GuardPrivate.summary f active).eval a = true := by
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r used
      obtain ⟨listed,checked⟩ := List.mem_filter.mp used
      have shape := (BinaryCoreSummary.catalog_spec _ _).mp listed
      exact (CNF.eval_eq_true_iff ..).mp yes r (List.mem_filter.mpr
        ⟨(BinaryCoreSummary.catalog_spec _ _).mpr
          ⟨shape.1,fun l hl => (List.mem_filter.mp (shape.2 l hl)).1⟩,checked⟩)
    obtain ⟨w,model,agrees⟩ := (GuardPrivate.summary_exact binary inside a).mp smaller
    let b (v : Nat) := if v ∈ f.vars then w v else a v
    refine ⟨b,?_,?_⟩
    · rwa [CNF.eval_congr (fun v hv => show b v = w v from ite_eq_left hv)]
    · intro v hv
      by_cases read : v ∈ f.vars
      · exact (ite_eq_left read).trans (agrees v (cut hv read))
      · exact ite_eq_right read
  · rintro ⟨b,model,agrees⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    have inScope := GuardPrivate.summary_row used
    rw [← Clause.eval_congr (fun l hl => agrees l.1 (inScope.2 l hl))]
    exact (GuardPrivate.rejects_exact binary r).mp (List.mem_filter.mp used).2 b model

/-- Tautological tests cannot witness a failed phase. Drop them before the coverage check. -/
def trimPhase (f : CNF Nat) : CNF Nat :=
  f.filter (fun r => !SignedPropagationSubstitution.tautology r)

private theorem trimPhase_eval (f : CNF Nat) (a : Nat → Bool) : (trimPhase f).eval a = f.eval a := by
  rw [Bool.eq_iff_iff,CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  refine ⟨?_,fun model r hr => model r (List.mem_filter.mp hr).1⟩
  intro model r hr
  cases h : SignedPropagationSubstitution.tautology r with
  | false => exact model r (List.mem_filter.mpr ⟨hr,by simp [h]⟩)
  | true => exact SignedPropagationSubstitution.tautology_true r a h

def projectedPhases (bs : List (CNF Nat)) (ports : List Nat) : List (CNF Nat) :=
  JointPivot.prune (bs.map fun b => trimPhase (project b ports))

private theorem phases_binary (bs : List (CNF Nat)) (ports : List Nat) :
    ∀ s ∈ projectedPhases bs ports,SemanticJointPivot.Binary s := by
  intro s hs r hr
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp (JointPivot.prune_subset _ hs)
  exact (project_shape (List.mem_filter.mp hr).1).1

private theorem phases_length (bs : List (CNF Nat)) (ports : List Nat) :
    (projectedPhases bs ports).length ≤ bs.length :=
  (JointPivot.prune_length _).trans (List.length_map ..).le

def SlicesExact (f : CNF Nat) (bs : List (CNF Nat)) : Prop :=
  (∀ b ∈ bs,ClauseMinimum.narrow b = true) ∧
  ∀ a : Nat → Bool,f.eval a = true ↔ ∃ b ∈ bs,b.eval a = true

theorem phases_exact {f : CNF Nat} {bs : List (CNF Nat)} {ports : List Nat}
    (slices : SlicesExact f bs) (a : Nat → Bool) :
    (∃ s ∈ projectedPhases bs ports,s.eval a = true) ↔ Projects f ports a := by
  rw [projectedPhases,JointPivot.prune_eval]
  have ⟨width,cover⟩ := slices
  have binary (b : CNF Nat) (seen : b ∈ bs) := (ClauseMinimum.narrow_exact b).mp (width b seen)
  constructor
  · rintro ⟨s,seen,yes⟩
    obtain ⟨b,used,rfl⟩ := List.mem_map.mp seen
    rw [trimPhase_eval] at yes
    obtain ⟨w,model,agrees⟩ := (project_exact (binary b used) ports a).mp yes
    exact ⟨w,(cover w).mpr ⟨b,used,model⟩,agrees⟩
  · rintro ⟨w,model,agrees⟩
    obtain ⟨b,used,yes⟩ := (cover w).mp model
    refine ⟨_,List.mem_map_of_mem used,?_⟩
    rw [trimPhase_eval]
    exact (project_exact (binary b used) ports a).mpr ⟨w,yes,agrees⟩

abbrev RegionalPlan := CNF Nat × List (CNF Nat)

def fromSlices (bs : List (CNF Nat)) (ports : List Nat) : Option RegionalPlan :=
  (JointPhaseHull.checked (projectedPhases bs ports)).map fun hull => (hull,bs)

def package (f : CNF Nat) (ports : List Nat) : Option RegionalPlan :=
  (CoverSearch.plan 1 f).bind (fromSlices · ports)

theorem fromSlices_retains {bs : List (CNF Nat)} {ports : List Nat} {p : RegionalPlan}
    (hit : fromSlices bs ports = some p) : p.2 = bs := by
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hit
  rfl

theorem fromSlices_exact {f : CNF Nat} {bs : List (CNF Nat)} {ports : List Nat} {p : RegionalPlan}
    (slices : SlicesExact f bs) (hit : fromSlices bs ports = some p) :
    (∀ r ∈ p.1,r.length ≤ 2) ∧ (∀ b ∈ p.2,∀ r ∈ b,r.length ≤ 2) ∧
    (∀ a : Nat → Bool,f.eval a = true ↔ ∃ b ∈ p.2,b.eval a = true) ∧
    ∀ a : Nat → Bool,p.1.eval a = true ↔ Projects f ports a := by
  obtain ⟨hull,built,rfl⟩ := Option.map_eq_some_iff.mp hit
  exact ⟨fun r hr => JointPhaseHull.hull_binary r ((JointPhaseHull.checked_sublist built).subset hr),
    fun b seen => (ClauseMinimum.narrow_exact b).mp (slices.1 b seen),slices.2,
    fun a => (JointPhaseHull.checked_exact built a).trans (phases_exact slices a)⟩

theorem package_exact {f : CNF Nat} {ports : List Nat} {p : RegionalPlan}
    (hit : package f ports = some p) :
    (∀ r ∈ p.1,r.length ≤ 2) ∧ (∀ bs ∈ p.2,∀ r ∈ bs,r.length ≤ 2) ∧
    (∀ a : Nat → Bool,f.eval a = true ↔ ∃ bs ∈ p.2,bs.eval a = true) ∧
    ∀ a : Nat → Bool,p.1.eval a = true ↔ Projects f ports a := by
  obtain ⟨bs,picked,rest⟩ := Option.bind_eq_some_iff.mp hit
  exact fromSlices_exact (CoverSearch.plan_exact picked) rest


theorem package_slices_le {f : CNF Nat} {ports : List Nat} {p : RegionalPlan}
    (hit : package f ports = some p) : p.2.length ≤ 3 := by
  obtain ⟨bs,picked,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp rest
  exact CoverSearch.plan_table_bound picked

theorem package_complete {f : CNF Nat} {ports : List Nat} {bs : List (CNF Nat)}
    (picked : CoverSearch.plan 1 f = some bs) :
    (package f ports).isSome = true ↔ ∃ h : CNF Nat,(∀ r ∈ h,r.length ≤ 2) ∧
      ∀ a : Nat → Bool,h.eval a = true ↔ Projects f ports a := by
  constructor
  · intro yes
    cases result : package f ports with
    | none => simp [result] at yes
    | some p => exact ⟨p.1,(package_exact result).1,(package_exact result).2.2.2⟩
  · rintro ⟨h,binary,representation⟩
    have small : (projectedPhases bs ports).length ≤ 4 :=
      (phases_length bs ports).trans ((CoverSearch.plan_table_bound picked).trans (by decide))
    have ready := JointPhaseHull.checked_complete small (phases_binary bs ports) binary
      (fun a => (representation a).trans (phases_exact (CoverSearch.plan_exact picked) a).symm)
    cases answer : JointPhaseHull.checked (projectedPhases bs ports) <;> simp_all [package,fromSlices]

attribute [local irreducible] ComputableInPolyTime
private abbrev C := encCNF
private abbrev Cs := encList C
private abbrev R := BatchBinary.encRow
private abbrev Ns := encList encNat
private abbrev Q := GuardImplicationTable.encOracle
abbrev encRegionalPlan := encPair C Cs

theorem project_poly : ComputableInPolyTime (fun p : CNF Nat × List Nat => project p.1 p.2)
    (encPair C Ns) C := by
  let input := encPair Q Ns
  let p := fst input R
  let r := snd input R
  have scan := filterWithInput (test := fun (p : GuardImplicationTable.Oracle × List Nat) r => clauseCheck p.1 r)
    (GuardPrivate.catalog_poly.comp (snd Q Ns)) (clauseCheck_poly.comp (p.fst'.prod r))
  exact scan.comp ((GuardImplicationTable.build_poly.comp (fst C Ns)).prod (snd C Ns))

private theorem trimPhase_poly : ComputableInPolyTime trimPhase C C := by
  have taut : ComputableInPolyTime SignedPropagationSubstitution.tautology R encBool := by
    let l := snd R BatchBinary.encLit
    let flip := l.fst'.prod (bool_not.comp l.snd')
    exact anyWithInput (test := fun (r : Clause Nat) l => r.contains (l.1,!l.2)) id'
      (contains (fst R BatchBinary.encLit) flip)
  unfold trimPhase
  exact filterWithInput (test := fun (_ : CNF Nat) r => !SignedPropagationSubstitution.tautology r)
    id' (bool_not.comp (taut.comp (snd C R)))

theorem phases_poly : ComputableInPolyTime (fun p : List (CNF Nat) × List Nat =>
    projectedPhases p.1 p.2) (encPair Cs Ns) Cs := by
  let input := encPair Cs Ns
  have each := trimPhase_poly.comp (project_poly.comp ((snd input C).prod (fst input C).snd'))
  have all := mapWithInput (f := fun (p : List (CNF Nat) × List Nat) b => trimPhase (project b p.2))
    (fst Cs Ns) each
  unfold projectedPhases
  exact JointPivot.prune_poly.comp all

theorem fromSlices_poly : ComputableInPolyTime
    (fun p : List (CNF Nat) × List Nat => fromSlices p.1 p.2)
    (encPair Cs Ns) (encOption encRegionalPlan) := by
  unfold fromSlices
  exact optionMapWithInput
    (f := fun (p : List (CNF Nat) × List Nat) h => (h,p.1))
    (JointPhaseHull.checked_poly.comp phases_poly)
    ((snd (encPair Cs Ns) C).prod (fst (encPair Cs Ns) C).fst')

theorem package_poly : ComputableInPolyTime (fun p : CNF Nat × List Nat => package p.1 p.2)
    (encPair C Ns) (encOption encRegionalPlan) := by
  let arg := encPair C Ns
  let input := encPair arg Cs
  have keep := fromSlices_poly.comp ((snd arg Cs).prod (fst arg Cs).snd')
  have plan := (CoverSearch.plan_poly 1).comp (fst C Ns)
  refine (optionElimWithInput
    (body := fun (p : CNF Nat × List Nat) bs => fromSlices bs p.2)
    plan (const (encOut := encOption encRegionalPlan) none) keep).of_enc_eq ?_
  intro p
  cases h : CoverSearch.plan 1 p.1 <;> simp [package,Function.comp_apply,h]

#print axioms project_exact
#print axioms phases_exact
#print axioms phases_poly
#print axioms fromSlices_exact
#print axioms package_exact
#print axioms package_complete
#print axioms package_slices_le
#print axioms project_poly
#print axioms fromSlices_poly
#print axioms package_poly

end CanonicalResidual.SeedAutarky.Compact.Paired.RegionalProjection
