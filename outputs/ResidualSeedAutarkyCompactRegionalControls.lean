import ResidualSeedAutarkyCompactRegionalBank
import ResidualSeedAutarkyCompactCoverSearchControls

namespace CanonicalResidual.SeedAutarky.Compact.Paired.RegionalProjection.Controls

open Cslib.Logic.PL
open CanonicalResidual.ConditionalHornPairs.Regional (Parts partition)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso
  renaming regions -> sourceRegions
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso (boundary)
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open TwoTerminal (localRows)
open Paired.Controls (joined)
open CoverSearch.Controls (thriceNAE)
open AutarkyWidth (rail)

set_option maxRecDepth 40000
set_option maxHeartbeats 26000000

def profile (f : CNF Nat) : Option (List Nat) :=
  (prepare (partition (frame f))).map (fun q => q.2.map (fun z => z.2.2.length))

/-- The finite replay verifies existence of an exact projection on each small fixture region. -/
private def fixtureCheck (p : Parts) (b : List Nat) : Bool :=
  let f := localRows p.2 b
  let ports := boundary p.1.distinctVars b
  ((CoverSearch.plan 1 f).map List.length == some 3) &&
    ports.all f.distinctVars.contains && BinaryCoreSummary.exactCheck f ports

private theorem fixture_package {p : Parts} {b : List Nat} (ok : fixtureCheck p b = true) :
    ∃ t : RegionalPlan, localPackage p b = some (b,t) ∧ t.2.length = 3 := by
  let f := localRows p.2 b
  let ports := boundary p.1.distinctVars b
  change (((CoverSearch.plan 1 f).map List.length == some 3) &&
    ports.all f.distinctVars.contains && BinaryCoreSummary.exactCheck f ports) = true at ok
  obtain ⟨initial,known⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨count,inside⟩ := Bool.and_eq_true_iff.mp initial
  obtain ⟨bs,cut,size⟩ := Option.map_eq_some_iff.mp (beq_iff_eq.mp count)
  have names : ports ⊆ f.vars := fun v hv =>
    CNF.mem_distinctVars.mp (List.contains_iff_mem.mp (List.all_eq_true.mp inside v hv))
  have exactProjection := (BinaryCoreSummary.exactCheck_iff f ports names).mp known
  have existsPlan := (package_complete (ports := ports) cut).mpr
    ⟨_,BinaryCoreSummary.summary_width _ _,exactProjection⟩
  cases answer : package f ports with
  | none => simp [answer] at existsPlan
  | some t =>
    have raw : package f ports = some t := answer
    obtain ⟨cs,hcs,rest⟩ := Option.bind_eq_some_iff.mp raw
    obtain ⟨h,_,rfl⟩ := Option.map_eq_some_iff.mp rest
    have same : cs = bs := Option.some.inj (hcs.symm.trans cut)
    refine ⟨(h,cs),?_,(congrArg List.length same).trans size⟩
    change (package f ports).map (b,·) = _
    rw [answer,Option.map_some]

private theorem fixture_profile (f : CNF Nat)
    (checks : (sourceRegions (partition (frame f)).2).all (fixtureCheck (partition (frame f))) = true) :
    profile f = some ((sourceRegions (partition (frame f)).2).map fun _ => 3) := by
  let p := partition (frame f)
  have verified (b : List Nat) (used : b ∈ sourceRegions p.2) :=
    fixture_package (p := p) (List.all_eq_true.mp checks b used)
  have good : (reports p).all Option.isSome = true := by
    apply List.all_eq_true.mpr
    intro r hr
    simp only [reports] at hr
    obtain ⟨b,used,rfl⟩ := List.mem_map.mp hr
    obtain ⟨t,hit,_⟩ := verified b used
    rw [hit]
    rfl
  have counts (ls : List (List Nat)) (subset : ls ⊆ sourceRegions p.2) :
      (((ls.map (localPackage p)).filterMap id).map fun z => z.2.2.length) = (ls.map fun _ => 3) := by
    induction ls with
    | nil => rfl
    | cons b rest ih =>
      obtain ⟨t,hit,count⟩ := verified b (subset List.mem_cons_self)
      have tail : rest ⊆ sourceRegions p.2 := fun _ h => subset (List.mem_cons_of_mem _ h)
      rw [List.map_cons,List.filterMap_cons,hit]
      change t.2.length :: (((rest.map (localPackage p)).filterMap id).map fun z => z.2.2.length) =
        3 :: (rest.map fun _ => 3)
      rw [count,ih tail]
  change (prepare p).map (fun q => q.2.map fun z => z.2.2.length) = some ((sourceRegions p.2).map fun _ => 3)
  simp only [prepare,ite_eq_left good,Option.map_some]
  exact congrArg some (counts (sourceRegions p.2) (fun _ h => h))

theorem joined_regional_profile : profile joined = some [3,3] := by
  exact (fixture_profile joined (by decide +kernel)).trans (by decide +kernel)

theorem thrice_regional_profile : profile thriceNAE = some [3,3,3] := by
  exact (fixture_profile thriceNAE (by decide +kernel)).trans (by decide +kernel)

private theorem scan_ready_of_profile {f : CNF Nat} {costs : List Nat}
    (width : CoverSearch.widthThree (frame f) = true) (hit : profile f = some costs) :
    (scan f).isSome = true := by
  obtain ⟨q,ready,_⟩ := Option.map_eq_some_iff.mp hit
  simp [scan,width,ready]

def sourceModel (v : Nat) : Bool := v % 3 == 2

theorem thrice_model : thriceNAE.eval sourceModel = true := by decide +kernel

theorem thrice_cleared : step thriceNAE = [] := by
  have width : CoverSearch.widthThree (frame thriceNAE) = true := by decide +kernel
  have ready := scan_ready_of_profile width thrice_regional_profile
  cases scanHit : scan thriceNAE with
  | none => simp [scanHit] at ready
  | some names =>
    simp only [step,scanHit,Option.elim_some,UniformAutarky.erase]
    apply List.filter_eq_nil_iff.mpr
    intro r used kept
    have source := (SeedAutarky.step_sublist thriceNAE).subset used
    obtain ⟨l,hl,_⟩ := (Clause.eval_eq_true_iff ..).mp
      ((CNF.eval_eq_true_iff ..).mp thrice_model r source)
    have occurs : l.1 ∈ thriceNAE.vars.toFinset := List.mem_toFinset.mpr
      (CNF.mem_vars.mpr ⟨r,source,l.2,hl⟩)
    have name := (scan_exact scanHit l.1).mpr
      ⟨_,sourceModel,occurs,fun _ h => h,AutarkyWidth.model_autarky _ _ thrice_model⟩
    have erased := (UniformAutarky.mem_erase.mp (List.mem_filter.mpr ⟨used,kept⟩)).2 l hl
    exact erased (List.mem_toFinset.mpr name)

/-- Moving the third OR input onto the boundary destroys exact binary representability. -/
def threePort : CNF Nat := [mutex 0,[(rail (0,true),true),(100,true),(101,true)]]

theorem boundary_obstruction :
    (CoverSearch.plan 1 threePort).isSome = true ∧
    (package threePort [100,101]).isSome = true ∧
    package threePort [rail (0,true),100,101] = none := by
  decide +kernel

#print axioms joined_regional_profile
#print axioms thrice_regional_profile
#print axioms thrice_model
#print axioms thrice_cleared
#print axioms boundary_obstruction

end CanonicalResidual.SeedAutarky.Compact.Paired.RegionalProjection.Controls
