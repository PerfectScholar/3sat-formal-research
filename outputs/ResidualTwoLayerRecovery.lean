import ResidualFenceRecovery
import ResidualGuardAlignedRecovery

/-! Check the second layer inside each trial before taking the union of certified domains. -/
namespace CanonicalResidual.TwoLayerRecovery

open Cslib.Logic.PL Cslib.Complexity AutarkyWidth DistinctSupports
open AutarkyProfile.UniqueBlocks

def certifiedPair (f : CNF Nat) : List Nat :=
  let first := GuardAlignment.certified f
  first ++ FenceLinks.chosen (UniformAutarky.erase first f)

def orient (f : CNF Nat) (extra : List Nat) : CNF Nat :=
  let evidence := GuardAlignment.positiveNames (SignedIncidence.crossRows f)
  PolarityChange.formula (fun v => evidence.contains v || extra.contains v) f

theorem orient_eq (f : CNF Nat) (extra : List Nat) :
    orient f extra = PolarityChange.formula (GuardAlignment.inferred f extra) f := by
  simp only [orient,GuardAlignment.positiveNames_observed]
  rfl

def trial (f : CNF Nat) (extra : List Nat) : List Nat := certifiedPair (orient f extra)

def selected (f : CNF Nat) : List Nat :=
  certifiedPair f ++ (GuardAlignment.choices f).flatMap (trial f)

def step (f : CNF Nat) : CNF Nat := UniformAutarky.erase (selected f) f

private theorem first_valid (f : CNF Nat) :
    Autarky f (GuardAlignment.certified f).toFinset (GuardDiscovery.value f) := by
  unfold GuardAlignment.certified
  split
  · exact (GuardDiscovery.safe_iff f).mp (by assumption)
  · simp [Autarky]

private theorem certifiedPair_sat {f g : CNF Nat} (sub : g ⊆ f) :
    (UniformAutarky.erase (certifiedPair f) g).Satisfiable ↔ g.Satisfiable := by
  unfold certifiedPair
  rw [AutarkyProfile.erase_append]
  exact (FenceLinks.erase_chosen_sat
    (fun _ hr => UniformAutarky.mem_erase.mpr ⟨sub (UniformAutarky.mem_erase.mp hr).1,
      (UniformAutarky.mem_erase.mp hr).2⟩)).trans
    (UniformAutarky.erase_prescribed_sat (fun r hr => first_valid f r (sub hr)))

private theorem erase_orient (mask : Nat → Bool) (d : List Nat) (g : CNF Nat) :
    UniformAutarky.erase d (PolarityChange.formula mask g) =
      PolarityChange.formula mask (UniformAutarky.erase d g) := by
  unfold UniformAutarky.erase PolarityChange.formula
  rw [List.filter_map]
  apply congrArg (List.map (PolarityChange.row mask))
  apply List.filter_congr
  intro r _
  simp only [PolarityChange.row, UniformAutarky.touches, List.any_map, Function.comp_def]
  rfl

private theorem trial_sat (f g : CNF Nat) (sub : g ⊆ f) (extra : List Nat) :
    (UniformAutarky.erase (trial f extra) g).Satisfiable ↔ g.Satisfiable := by
  let mask := GuardAlignment.inferred f extra
  have sub' : PolarityChange.formula mask g ⊆ PolarityChange.formula mask f := by
    intro r hr
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    exact List.mem_map_of_mem (sub hq)
  have preserves := certifiedPair_sat sub'
  rw [erase_orient,PolarityChange.formula_sat,PolarityChange.formula_sat] at preserves
  simpa only [trial,orient_eq,mask] using preserves

private theorem trials_sat (f g : CNF Nat) (sub : g ⊆ f) (extras : List (List Nat)) :
    (UniformAutarky.erase (extras.flatMap (trial f)) g).Satisfiable ↔ g.Satisfiable := by
  induction extras generalizing g with
  | nil =>
    have unchanged : UniformAutarky.erase [] g = g := by
      apply List.filter_eq_self.mpr
      intro r _
      simp [UniformAutarky.touches]
    exact iff_of_eq (congrArg CNF.Satisfiable unchanged)
  | cons extra rest ih =>
    rw [List.flatMap_cons,AutarkyProfile.erase_append]
    exact (ih _ (fun _ hr => sub (UniformAutarky.mem_erase.mp hr).1)).trans
      (trial_sat f g sub extra)

theorem step_sat (f : CNF Nat) : (step f).Satisfiable ↔ f.Satisfiable := by
  unfold step selected
  rw [AutarkyProfile.erase_append]
  exact (trials_sat _ _ (UniformAutarky.erase_sublist _ _).subset _).trans
    (certifiedPair_sat (fun _ h => h))

theorem step_sublist (f : CNF Nat) : (step f).Sublist f := UniformAutarky.erase_sublist _ _

theorem step_threeSAT (f : CNF Nat) (width : ∀ r ∈ f, r.length ≤ 3) :
    step f ∈ ThreeSAT ↔ f ∈ ThreeSAT :=
  (and_iff_right (fun r hr => width r ((step_sublist f).subset hr))).trans
    ((step_sat f).trans (and_iff_right width).symm)

theorem step_sublist_aligned (f : CNF Nat) : (step f).Sublist (GuardAlignment.step f) := by
  apply List.sublist_filter_iff.mpr
  refine ⟨step f,step_sublist f,(List.filter_eq_self.mpr ?_).symm⟩
  intro r kept
  have free := (UniformAutarky.mem_erase.mp kept).2
  simp only [Bool.not_eq_true',← Bool.not_eq_true,UniformAutarky.touches_iff]
  rintro ⟨l,hl,marked⟩
  apply free l hl
  apply List.mem_toFinset.mpr
  rcases List.mem_append.mp (List.mem_toFinset.mp marked) with raw | aligned
  · exact List.mem_append_left _ (List.mem_append_left _ raw)
  · obtain ⟨extra,hx,hv⟩ := List.mem_flatMap.mp aligned
    have same : GuardAlignment.trial f extra = GuardAlignment.certified (orient f extra) := by
      rw [GuardAlignment.trial_eq,orient_eq]
    exact List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨extra,hx,List.mem_append_left _ (same ▸ hv)⟩)

attribute [local irreducible] image copy

theorem single_trial_source {f : CNF Nat} (shape : DistinctThree f)
    (two : ∃ x ∈ f.vars, ∃ y ∈ f.vars, x ≠ y) {r : Clause Nat}
    (hr : r ∈ UniformAutarky.erase (certifiedPair (image f)) (image f)) :
    ∃ q ∈ FenceLinks.sourceRows 8 f, r.Perm (FenceLinks.presentedRow (tag 0) AutarkyProfile.parityMask q) := by
  have first : UniformAutarky.erase (GuardAlignment.certified (image f)) (image f) =
      GuardDiscovery.step (image f) := by
    simp only [GuardAlignment.certified,GuardDiscovery.step,ite_eq_left (GuardDiscovery.image_safe shape)]
  have keep : r ∈ FenceLinks.step (GuardDiscovery.step (image f)) := by
    simpa only [certifiedPair,AutarkyProfile.erase_append,first,FenceLinks.step] using hr
  rcases GuardDiscovery.recovery_exact shape with gone | rest
  · have used := (FenceLinks.step_sublist _).subset keep
    rw [gone] at used
    exact (List.not_mem_nil used).elim
  have mainView : FenceLinks.Presents (copy f 0) (ScopePadding.autarkyPad 8 f)
      (tag 0) AutarkyProfile.parityMask := by
    unfold copy
    rw [block_as_parity]
    simpa only [ite_true,AutarkyProfile.parityImage] using FenceLinks.presents_relabel (ScopePadding.autarkyPad 8 f)
      (tag 0) AutarkyProfile.parityMask
  have same (q : Clause Nat) : q ∈ GuardDiscovery.step (image f) ↔ q ∈ copy f 0 :=
    rest.mem_iff.trans List.mem_dedup
  have view : FenceLinks.Presents (GuardDiscovery.step (image f))
      (ScopePadding.autarkyPad 8 f) (tag 0) AutarkyProfile.parityMask := by
    constructor
    · intro q hq
      exact mainView.1 q ((same q).mp hq)
    · intro q hq
      obtain ⟨p,hp,rel⟩ := mainView.2 q hq
      exact ⟨p,(same p).mpr hp,rel⟩
  exact FenceLinks.residual_from_source view (tag_injective 0) two keep

theorem step_recovers_source {f : CNF Nat} (shape : DistinctThree f)
    (two : ∃ x ∈ f.vars, ∃ y ∈ f.vars, x ≠ y) (flip : Nat → Bool) {r : Clause Nat}
    (hr : r ∈ step (PolarityChange.formula flip (image f))) :
    ∃ q ∈ FenceLinks.sourceRows 8 f,
      r.Perm (PolarityChange.row flip (FenceLinks.presentedRow (tag 0) AutarkyProfile.parityMask q)) := by
  let g := PolarityChange.formula flip (image f)
  obtain ⟨extra,offered,restored⟩ := GuardAlignment.reconstruct_orientation f flip
  have oriented : orient g extra = image f := (orient_eq g extra).trans restored
  obtain ⟨hr,nohit⟩ := UniformAutarky.mem_erase.mp hr
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
  have survived : q ∈ UniformAutarky.erase (certifiedPair (image f)) (image f) := by
    refine UniformAutarky.mem_erase.mpr ⟨hq,fun l hl mark => ?_⟩
    have fromTrial : l.1 ∈ trial g extra := by
      simpa only [trial,oriented] using List.mem_toFinset.mp mark
    exact nohit (PolarityChange.lit flip l) (List.mem_map_of_mem hl) (List.mem_toFinset.mpr
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨extra,offered,fromTrial⟩)))
  obtain ⟨p,hp,rel⟩ := single_trial_source shape two survived
  exact ⟨p,hp,rel.map (PolarityChange.lit flip)⟩

end CanonicalResidual.TwoLayerRecovery

#print axioms CanonicalResidual.TwoLayerRecovery.step_sat
#print axioms CanonicalResidual.TwoLayerRecovery.step_recovers_source
