import ResidualScopeMomentConnected
import ResidualFenceRecovery
import ResidualFenceLinksNative
import CslibFrontier.Logics.Propositional.CNF.Compact.Relabel

/-! The same hard image admits a checked polynomial removal of its auxiliary names. -/
namespace CanonicalResidual.PinSummary.MomentBall.Connected

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ScopePadding AutarkyProfile
open SignedPropagationSubstitution (signedValue)

private theorem source_two (f : CNF Nat) :
    ∃ x ∈ (BinaryLookahead.reduce f).vars, ∃ y ∈ (BinaryLookahead.reduce f).vars, x ≠ y := by
  have row : ([(0,true),(1,true),(2,true)] : Clause Nat) ∈ BinaryLookahead.reduce f :=
    List.mem_cons_self
  exact ⟨0,CNF.mem_vars.mpr ⟨_,row,true,by simp⟩,1,CNF.mem_vars.mpr ⟨_,row,true,by simp⟩,by decide⟩

private theorem image_presented (extra : Nat) (f : CNF Nat) :
    FenceLinks.Presents (image extra f) (autarkyPad (2*budget extra f) (BinaryLookahead.reduce f))
      id parityMask := by
  let showImage := PolarityChange.formula parityMask (autarkyPad (2*budget extra f) (BinaryLookahead.reduce f))
  have ren : showImage.relabel id = showImage := by
    change List.map (Clause.relabel id) showImage = showImage
    have each (r : Clause Nat) : r.relabel id = r := by
      change (r.map fun p => (id p.1,p.2)) = r
      calc
        _ = r.map id := List.map_congr_left (by rintro ⟨v,b⟩ _; rfl)
        _ = r := List.map_id _
    calc
      _ = List.map id showImage := List.map_congr_left (fun r _ => each r)
      _ = showImage := List.map_id _
  rw [show image extra f = showImage from rfl,← ren]
  exact FenceLinks.presents_relabel _ _ _

theorem candidate_exact (extra : Nat) (f : CNF Nat) (v : Nat) :
    v ∈ FenceLinks.candidate (image extra f) 0 ↔ v < fenceSize (autarkyCap (2*budget extra f)) := by
  have view := FenceLinks.fence_candidate (image_presented extra f) Function.injective_id (source_two f) v
  constructor
  · intro used
    obtain ⟨w,small,eq⟩ := view.mp used
    exact (show v = w from eq).symm ▸ small
  · intro small
    exact view.mpr ⟨v,small,rfl⟩

def hubPlan (f : CNF Nat) : FenceLinks.Plan := (FenceLinks.candidate f 0,0,false)

theorem hubPlan_on_image (extra : Nat) (f : CNF Nat) :
    FenceLinks.check (image extra f) (hubPlan (image extra f)) = true := by
  apply (FenceLinks.check_iff ..).mpr
  have safe := FenceLinks.fence_plan_safe (image_presented extra f) Function.injective_id (source_two f)
  have sign : signedValue true (parityMask 0) = false := by decide
  simpa only [hubPlan,id_eq,sign] using safe

def recover (f : CNF Nat) : CNF Nat :=
  let plan := hubPlan f
  if FenceLinks.check f plan then UniformAutarky.erase plan.1 f else f

theorem recover_sat (f : CNF Nat) : (recover f).Satisfiable ↔ f.Satisfiable := by
  simp only [recover]
  split
  · rename_i passed
    exact UniformAutarky.erase_prescribed_sat ((FenceLinks.check_iff ..).mp passed)
  · exact Iff.rfl

theorem recovered_image (extra : Nat) (f : CNF Nat) :
    recover (image extra f) = PolarityChange.formula parityMask
      (FenceLinks.sourceRows (2*budget extra f) (BinaryLookahead.reduce f)) := by
  let k := 2*budget extra f
  let cut := fenceSize (autarkyCap k)
  let src := BinaryLookahead.reduce f
  let q := image extra f
  let chosen := FenceLinks.candidate q 0
  have known (v : Nat) : v ∈ chosen.toFinset ↔ v < cut :=
    List.mem_toFinset.trans (candidate_exact extra f v)
  have keep (r : Clause Nat) : (!UniformAutarky.touches chosen (PolarityChange.row parityMask r)) =
      r.all (fun l => decide (cut ≤ l.1)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',← Bool.not_eq_true,UniformAutarky.touches_iff,List.all_eq_true,decide_eq_true_eq]
    constructor
    · intro missing l seen
      apply Nat.le_of_not_gt
      intro small
      exact missing ⟨PolarityChange.lit parityMask l,List.mem_map_of_mem seen,(known _).mpr small⟩
    · rintro large ⟨v,seen,marked⟩
      obtain ⟨l,used,rfl⟩ := List.mem_map.mp seen
      exact (Nat.not_lt_of_ge (large l used)) ((known _).mp marked)
  simp only [recover,hubPlan_on_image,ite_true]
  change UniformAutarky.erase chosen (PolarityChange.formula parityMask (autarkyPad k src)) =
    PolarityChange.formula parityMask (src.relabel (renamed (autarkyCap k)))
  rw [← autarkyPad_filter_source]
  change UniformAutarky.erase chosen (PolarityChange.formula parityMask (autarkyPad k src)) =
    PolarityChange.formula parityMask ((autarkyPad k src).filter (fun r => r.all (fun l => decide (cut ≤ l.1))))
  simp only [UniformAutarky.erase,PolarityChange.formula,List.filter_map,Function.comp_def,keep]

set_option maxHeartbeats 650000 in
theorem recover_poly : ComputableInPolyTime recover encCNF encCNF := by
  let names := encList encNat
  let plan := encPair names (encPair encNat encBool)
  have root : ComputableInPolyTime (fun _ : CNF Nat => (0 : Nat)) encCNF encNat := const 0
  have input : ComputableInPolyTime (fun f : CNF Nat => (f,0)) encCNF (encPair encCNF encNat) :=
    (id' (encIn := encCNF)).prod root
  have members : ComputableInPolyTime (fun f : CNF Nat => FenceLinks.candidate f 0) encCNF names :=
    FenceLinks.candidate_poly.comp input
  have mode : ComputableInPolyTime (fun _ : CNF Nat => ((0 : Nat),false))
      encCNF (encPair encNat encBool) := const (0,false)
  have build : ComputableInPolyTime hubPlan encCNF plan :=
    members.prod mode
  let original := fst encCNF plan
  let selected := (snd encCNF plan).fst'
  let erase := UniformAutarky.erase_poly.comp (original.prod selected)
  exact (FenceLinks.check_poly.ite erase original).comp (id'.prod build)

theorem recovered_image_count (extra : Nat) (f : CNF Nat) :
    (recover (image extra f)).numVars = (BinaryLookahead.reduce f).numVars := by
  rw [recovered_image]
  have unchanged := PolarityChange.vars_formula parityMask
    (FenceLinks.sourceRows (2*budget extra f) (BinaryLookahead.reduce f))
  change (PolarityChange.formula parityMask _).vars.toFinset.card = _
  rw [unchanged]
  exact CNF.numVars_relabel (renamed_injective _) _

theorem proper_at_full_degree (f : CNF Nat) (sat : f.Satisfiable) :
    degreeHull f.numVars f ≠ ⊤ := by
  classical
  obtain ⟨model,yes⟩ := sat
  let n := (frame f).length
  let point : Row n := fun i => model (readName f i)
  let pins : Partial.SmallSupport n f.numVars := ⟨Finset.univ,by
    simp [n,CNF.length_distinctVars]⟩
  have modelDecoded : f.eval (decode f point) = true := by
    rw [← yes]
    apply CNF.eval_congr
    intro v used
    have inFrame := CNF.mem_distinctVars.mpr used
    rw [decode_rank f point inFrame]
    change model (readName f (rank f inFrame)) = model v
    rw [readName_rank]
  intro full
  have inside : monomialFeatures n f.numVars point ∈
      summary (monomialFeatures n f.numVars) (finiteFalsifiers f) := by
    change _ ∈ degreeHull f.numVars f
    rw [full]
    exact AffineSubspace.mem_top Field _ _
  have marked : Partial.pinFunctional pins point (monomialFeatures n f.numVars point) = 1 :=
    (Partial.pinFunctional_values pins point point).1 (fun _ _ => rfl)
  obtain ⟨w,bad,agrees⟩ :=
    (Partial.monomial_decoding (finiteFalsifiers f) pins point).mp ⟨_,inside,marked⟩
  have same : w = point := funext (fun i => agrees i (Finset.mem_univ _))
  have conflict : f.eval (decode f w) = false := bad
  rw [same,modelDecoded] at conflict
  contradiction

set_option maxHeartbeats 650000 in
theorem before_after_hull (f : CNF Nat) (yes : f ∈ ThreeSAT) :
    let n := (BinaryLookahead.reduce f).numVars
    degreeHull n (image n f) = ⊤ ∧ degreeHull n (recover (image n f)) ≠ ⊤ := by
  let n := (BinaryLookahead.reduce f).numVars
  change degreeHull n (image n f) = ⊤ ∧ degreeHull n (recover (image n f)) ≠ ⊤
  refine ⟨image_fixed_full n f,?_⟩
  let residual := recover (image n f)
  have model : residual.Satisfiable := (recover_sat (image n f)).mpr ((image_sat n f).mpr yes)
  have size : residual.numVars = n := recovered_image_count n f
  have proper := proper_at_full_degree residual model
  rwa [size] at proper

end CanonicalResidual.PinSummary.MomentBall.Connected
