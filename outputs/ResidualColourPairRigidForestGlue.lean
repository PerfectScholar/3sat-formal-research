import ResidualColourPairRigidScopeGlue
import ResidualCNFParityEliminationSupportForest

/-! A forest of shared pieces can be aligned for every choice of local witnesses. -/
namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest

open Cslib.Logic.PL
open Erase (Pattern erase)
open CanonicalResidual.ParityElimination.WidthTwo
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit

def shifted (bit : Bool) (d : Nat → Bool) (v : Nat) : Bool := d v ^^ bit

theorem shifted_model {p : Pattern} {ns : List Nat} {a d : Nat → Bool}
    (fit : ProjectedModel (p,ns) a d) (b : Bool) : ProjectedModel (p,ns) a (shifted b d) := by
  cases b
  · have same : shifted false d = d := funext fun v => Bool.xor_false (d v)
    rw [same]
    exact fit
  · have same : shifted true d = fun v => !d v := funext fun v => Bool.xor_true (d v)
    rw [same]
    exact ⟨fit.1,LearnedSign.SharedParity.parity_flip fit.2⟩

private theorem agree_bit {a b x y : Bool} (fits : (x ^^ y) = (a ^^ b)) :
    (a ^^ x) = (b ^^ y) := by cases a <;> cases b <;> cases x <;> cases y <;> simp_all

theorem glue {p : Pattern} (forest : SupportForest.Forest (seams (prepare p)))
    (sat : (frame p).Satisfiable) (each : ∀ ns ∈ board (prepare p), ProjectedFeasible (p,ns)) :
    ∃ z d : Nat → Bool,(frame p).eval z = true ∧ ResidualSigns p z d := by
  classical
  let s := prepare p
  let g := mobileGraph s
  let h := rigidGraph s
  obtain ⟨base,baseFit⟩ := sat
  have witnesses (ns : List Nat) (used : ns ∈ board s) :
      ∃ m : (Nat → Bool) × (Nat → Bool), ProjectedModel (p,ns) m.1 m.2 := by
    obtain ⟨z,d,fit⟩ := each ns used
    exact ⟨(z,d),fit⟩
  let model (ns : List Nat) := if used : ns ∈ board s then Classical.choose (witnesses ns used)
    else (base,fun _ => false)
  have good (ns : List Nat) (used : ns ∈ board s) :
      ProjectedModel (p,ns) (model ns).1 (model ns).2 := by
    simpa [model,used] using Classical.choose_spec (witnesses ns used)
  let label (e : Edge) := (model (patch s e.1)).2 e.2 ^^ (model (zone h e.2)).2 e.2
  obtain ⟨flip,realizes⟩ := SupportForest.forest_realizes forest label
  let soft (r : Nat) := shifted (flip r) (model (patch s r)).2
  let hard (r : Nat) := shifted (flip r) (model (zone h r)).2
  have goodSoft {r : Nat} (used : r ∈ keys g) :
      ProjectedModel (p,patch s r) (model (patch s r)).1 (soft r) :=
    shifted_model (good _ (mobile_on_board used)) _
  have goodHard {r : Nat} (used : r ∈ keys h) :
      ProjectedModel (p,zone h r) (model (zone h r)).1 (hard r) :=
    shifted_model (good _ (rigid_on_board used)) _
  have agrees {r t : Nat} (edge : (r,t) ∈ seams s) {v : Nat} (inZone : v ∈ zone h t) :
      soft r v = hard t v := by
    obtain ⟨left,right⟩ := seam_keys edge
    have top : soft r t = hard t t := agree_bit (realizes (r,t) edge)
    have aligned := orientation_agrees
      (fun u hu => rigid_zone_walk (listed_key_live right) hu) (fixed_zone t)
      (fun _ hu => seam_in_patch edge hu) (goodHard right) (goodSoft left) v inZone
    simpa only [orient,ite_eq_left top] using aligned
  refine glue_scopes_at ⟨base,baseFit⟩ (fun v => hard (key h v) v) ?_
  intro ns used
  rcases List.mem_append.mp used with fixed | moving
  · obtain ⟨r,live,rfl⟩ := List.mem_map.mp fixed
    refine ⟨_,_,goodHard live,fun v inZone _ => ?_⟩
    change hard r v = hard (key h v) v
    rw [show key h v = r from zone_key live inZone]
  · obtain ⟨r,live,rfl⟩ := List.mem_map.mp moving
    refine ⟨_,_,goodSoft live,fun v listed rigidV => ?_⟩
    rcases List.mem_append.mp listed with mobileV | linked
    · exact (mobile_not_rigid (TwoPortProjection.Discovery.mem_component.mp mobileV).1 rigidV).elim
    · obtain ⟨t,near,inZone⟩ := List.mem_flatMap.mp linked
      have edge := incident_iff.mp near
      have identified : key h v = t := zone_key (seam_keys edge).2 inZone
      change soft r v = hard (key h v) v
      rw [identified]
      exact agrees edge inZone

theorem board_exact {p : Pattern} (forest : SupportForest.Forest (seams (prepare p))) :
    (frame p).Satisfiable ∧ (∀ ns ∈ board (prepare p), ProjectedFeasible (p,ns)) ↔
      ∃ z d : Nat → Bool,(frame p).eval z = true ∧ ResidualSigns p z d :=
  ⟨fun ⟨sat,each⟩ => glue forest sat each,
    fun ⟨z,d,fit,signs⟩ => ⟨⟨z,fit⟩,fun ns _ => ⟨z,d,restrict_model fit signs ns⟩⟩⟩

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest
