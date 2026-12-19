import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityLinearNative
import ResidualHornPairDepthOneNative
import ResidualProbeTransport
import ResidualTrailRestriction

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage

open SignedSharing (Form Triple Source)
open Cslib.Logic.PL
open SignedPropagationSubstitution (signedValue)

def body (f : Form) : CNF Nat := f.flatMap Anchors.rowCNF

theorem body_exact (f : Form) (a : Nat → Bool) : (body f).eval a = true ↔ Source f a := by
  constructor
  · intro yes r used
    apply (Anchors.rowCNF_exact a r).mp
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c comesFrom
    exact (CNF.eval_eq_true_iff ..).mp yes c (List.mem_flatMap.mpr ⟨r,used,comesFrom⟩)
  · intro valid
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c used
    obtain ⟨r,live,fromRow⟩ := List.mem_flatMap.mp used
    exact (CNF.eval_eq_true_iff ..).mp ((Anchors.rowCNF_exact a r).mpr (valid r live)) c fromRow

theorem body_relabel (f : Form) (rename : Nat → Nat) :
    body (f.map (Pivot.rename rename)) = (body f).relabel rename := by
  unfold body CNF.relabel
  simp only [List.flatMap_map,List.map_flatMap]
  rfl

theorem body_subset {f g : Form} (inside : f ⊆ g) : body f ⊆ body g := by
  intro c used
  obtain ⟨r,live,hit⟩ := List.mem_flatMap.mp used
  exact List.mem_flatMap.mpr ⟨r,inside live,hit⟩

private theorem base_phase_trace (b : Bool) :
    Probe.Trace 1 (HornPair.badPhase (body gadgetRows) (0,1,false) b) := by
  apply Probe.Trace.split 2
  · apply (Probe.scan_iff ..).mp
    cases b <;> decide +kernel
  · apply (Probe.scan_iff ..).mp
    cases b <;> decide +kernel

theorem gadget_depth_exact :
    HornPair.detectsAt 0 (body gadgetRows) (0,1,false) = false ∧
      HornPair.detectsAt 1 (body gadgetRows) (0,1,false) = true :=
  ⟨by decide +kernel,Bool.and_eq_true_iff.mpr
    ⟨(Probe.scan_iff ..).mpr (base_phase_trace false),(Probe.scan_iff ..).mpr (base_phase_trace true)⟩⟩

theorem control_never_detected (d : Nat) :
    HornPair.detectsAt d (body controlRows) (0,1,false) = false := by
  obtain ⟨a,model,yes,no⟩ := control_pinned_yes
  apply Bool.eq_false_iff.mpr
  intro hit
  have eq := HornPair.detectsAt_sound hit ((body_exact _ _).mpr model)
  change (a 0 ^^ a 1) = false at eq
  change a 0 = true at yes
  change a 1 = false at no
  rw [yes,no] at eq
  exact Bool.noConfusion eq

private theorem phase_relabel {f : CNF Nat} {g : Nat → Nat} (inj : Function.Injective g)
    (u v : Nat) (b : Bool) :
    HornPair.badPhase (f.relabel g) (g u,g v,false) b =
      (HornPair.badPhase f (u,v,false) b).relabel g := by
  unfold HornPair.badPhase
  rw [TrailRestriction.restrict_relabel inj,TrailRestriction.restrict_relabel inj]

theorem detects_mono {d : Nat} {f g : CNF Nat} {e : ParityReach.Edge} (sub : f ⊆ g)
    (hit : HornPair.detectsAt d f e = true) : HornPair.detectsAt d g e = true := by
  have lift (b : Bool) (success : Probe.scan d (HornPair.badPhase f e b) = true) :=
    (Probe.scan_iff d (HornPair.badPhase g e b)).mpr
      (((Probe.scan_iff ..).mp success).mono (Probe.restrict_mono (Probe.restrict_mono sub _ _) _ _))
  obtain ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp hit
  exact Bool.and_eq_true_iff.mpr ⟨lift false lo,lift true hi⟩

private theorem detects_swap_equal {d : Nat} {f : CNF Nat} {u v : Nat} (apart : u ≠ v) :
    HornPair.detectsAt d f (v,u,false) = HornPair.detectsAt d f (u,v,false) := by
  have phase (b : Bool) :
      HornPair.badPhase f (v,u,false) b = HornPair.badPhase f (u,v,false) (!b) := by
    cases b <;> simp only [HornPair.badPhase,signedValue,Bool.not_false,Bool.not_true] <;>
      apply Probe.restrict_comm f apart.symm
  simp only [HornPair.detectsAt,phase,Bool.not_false,Bool.not_true,Bool.and_comm]

theorem renamed_gadget_detected {f : CNF Nat} {g : Nat → Nat} (inj : Function.Injective g)
    (included : (body gadgetRows).relabel g ⊆ f) :
    HornPair.detectsAt 1 f (g 0,g 1,false) = true := by
  apply detects_mono included
  unfold HornPair.detectsAt
  apply Bool.and_eq_true_iff.mpr
  have each (b : Bool) : Probe.scan 1 (HornPair.badPhase ((body gadgetRows).relabel g) (g 0,g 1,false) b)
      = true := by
    rw [phase_relabel inj]
    exact (Probe.scan_iff ..).mpr ((base_phase_trace b).relabel g inj)
  exact ⟨each false,each true⟩

private theorem support_of_subset {f g : CNF Nat} (sub : f ⊆ g) {x : Nat} (live : x ∈ f.vars) :
    x ∈ g.vars := by
  obtain ⟨c,used,b,hit⟩ := CNF.mem_vars.mp live
  exact CNF.mem_vars.mpr ⟨c,sub used,b,hit⟩

theorem renamed_gadget_evidence {f : CNF Nat} {g : Nat → Nat} (inj : Function.Injective g)
    (included : (body gadgetRows).relabel g ⊆ f) :
    (min (g 0) (g 1),max (g 0) (g 1),false) ∈ HornPair.evidenceAt 1 f := by
  have live (n : Nat) (used : n ∈ (body gadgetRows).vars) : g n ∈ f.distinctVars := by
    apply CNF.mem_distinctVars.mpr
    apply support_of_subset included
    rw [CNF.vars_relabel]
    exact List.mem_map_of_mem used
  have l := live 0 (by decide)
  have r := live 1 (by decide)
  have apart : g 0 ≠ g 1 := fun eq => (by decide : (0 : Nat) ≠ 1) (inj eq)
  have found := renamed_gadget_detected inj included
  rcases lt_or_gt_of_ne apart with less | greater
  · rw [min_eq_left less.le,max_eq_right less.le]
    exact List.mem_filter.mpr ⟨(HornPair.pair_iff ..).mpr ⟨l,r,less⟩,found⟩
  · rw [min_eq_right greater.le,max_eq_left greater.le]
    exact List.mem_filter.mpr ⟨(HornPair.pair_iff ..).mpr ⟨r,l,greater⟩,
      (detects_swap_equal apart).trans found⟩

theorem wireName_injective (r : Triple) (j : Nat) : Function.Injective (wireName r j) := by
  intro k l same
  by_cases zero : k = 0
  · subst k
    by_contra h
    exact private_ne_master r j (Ne.symm h) _ same.symm
  · have active : l ≠ 0 := by
      rintro rfl
      exact private_ne_master r j zero _ same
    have tag := (Nat.pair_eq_pair.mp same).1
    simp [zero,active] at tag
    exact tag

theorem expanded_copy_detected {f : Form} {r : Triple} (used : r ∈ f) {j : Nat} (role : j < 3) :
    (min (wireName r j 0) (wireName r j 1),max (wireName r j 0) (wireName r j 1),false) ∈
      HornPair.evidenceAt 1 (body (expanded f)) := by
  apply renamed_gadget_evidence (wireName_injective r j)
  rw [← body_relabel]
  apply body_subset
  intro t live
  obtain ⟨a,aIn,rfl⟩ := List.mem_map.mp live
  exact copy_used used role aIn

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage
