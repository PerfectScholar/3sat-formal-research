import ResidualCyclicWindowAffineBinaryCutLinksNative

/-! A site's affine representation may become binary after the current
cross-site constraints are projected onto its ports. This test needs no
enumeration of regional phases. -/
namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.RegionalFeedback

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open TwoTerminal (Names)
open CanonicalResidual.PinSummary.ExteriorScope

namespace Site
export CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank
  (layout piece Extends RegionalModels regional_sat cross_width piece_width)
end Site

namespace BinarySite
export CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.SharedScaffold.BinaryInterface
  (direct direct_exact direct_width direct_poly)
end BinarySite


set_option maxHeartbeats 2100000
set_option maxRecDepth 16500

abbrev Oracle := GuardImplicationTable.Oracle
abbrev Context := CNF Nat × Oracle

def augment (ctx : Context) (s : State) (ports : Names) : State :=
  (s.1,s.2 ++ ProjectedCut.project ctx.1 ctx.2 ports)

def summarize (ctx : Context) (s : State) (ports : Names) : Option (CNF Nat) :=
  BinarySite.direct (augment ctx s ports) ports

theorem projection_width (f : CNF Nat) (o : Oracle) (ports : Names) :
    ∀ c ∈ ProjectedCut.project f o ports,c.length ≤ 2 := by
  intro c used
  exact ((BinaryCoreSummary.catalog_spec _ _).mp (List.mem_filter.mp used).1).1

theorem augment_extends {f : CNF Nat} (width : ∀ c ∈ f,c.length ≤ 2) {s : State} {ports : Names} {a : Nat → Bool}
    (model : f.eval a = true) :
    Site.Extends (augment (f,GuardImplicationTable.build f) s ports) ports a ↔ Site.Extends s ports a := by
  let outer := ProjectedCut.BoundaryCNF.boundaryCNF f ports
  have on : outer.eval a = true :=
    (ProjectedCut.BoundaryCNF.boundary_exact width ports a).mpr ⟨a,model,fun _ _ => rfl⟩
  have transfer {w : Nat → Bool} (reads : ∀ v ∈ ports,w v = a v) : outer.eval w = true := by
    have same : outer.eval w = outer.eval a := CNF.eval_congr fun v hv => by
      obtain ⟨c,hc,b,hb⟩ := CNF.mem_vars.mp hv
      exact reads v (ProjectedCut.BoundaryCNF.boundary_scope f ports hc hb)
    exact same.trans on
  change (∃ w,s.1.Holds w ∧ (s.2 ++ outer).eval w = true ∧ ∀ v ∈ ports,w v = a v) ↔ _
  simp only [CNF.eval_append,Bool.and_eq_true]
  exact ⟨fun ⟨w,aff,⟨clauses,_⟩,reads⟩ => ⟨w,aff,clauses,reads⟩,
    fun ⟨w,aff,clauses,reads⟩ => ⟨w,aff,⟨clauses,transfer reads⟩,reads⟩⟩

theorem summarize_exact {f : CNF Nat} {s : State} {ports : Names} {g : CNF Nat} {a : Nat → Bool}
    (width : ∀ c ∈ f,c.length ≤ 2) (siteWidth : ∀ c ∈ s.2,c.length ≤ 2) (model : f.eval a = true)
    (hit : summarize (f,GuardImplicationTable.build f) s ports = some g) :
    g.eval a = true ↔ Site.Extends s ports a := by
  have thin : ∀ c ∈ (augment (f,GuardImplicationTable.build f) s ports).2,c.length ≤ 2 := by
    intro c hc
    exact (List.mem_append.mp hc).elim (siteWidth c)
      (projection_width f (GuardImplicationTable.build f) ports c)
  exact (BinarySite.direct_exact thin hit a).trans (augment_extends width model)

theorem summarize_shape {ctx : Context} {s : State} {ports : Names} {g : CNF Nat}
    (hit : summarize ctx s ports = some g) {c : Clause Nat} (listed : c ∈ g) :
    c.length ≤ 2 ∧ ∀ l ∈ c,l.1 ∈ ports := by
  have short := BinarySite.direct_width hit c listed
  obtain ⟨rows,_,rfl⟩ := Option.map_eq_some_iff.mp hit
  exact ⟨short,fun _ hl => ProjectedCut.BoundaryCNF.boundary_scope _ _ listed hl⟩

#print axioms augment_extends
#print axioms summarize_exact
#print axioms summarize_shape

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.RegionalFeedback
