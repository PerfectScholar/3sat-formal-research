import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityExpandedSurvival
import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityExpandedOrientation
import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityLinearProbeBoundary
import ResidualHornPairAllDepthMinimal

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage

open SignedSharing (Form Triple Source)
open NAE (Hypergraph ThreeUniform LargeUnions Coloring)
open Cslib.Logic.PL

structure DepthBoundary (cap : Nat) (f g : Form) (u v : Nat) : Prop where
  apart : u ≠ v
  live : (u ∈ Pivot.names f ∧ v ∈ Pivot.names f) ∧ (u ∈ Pivot.names g ∧ v ∈ Pivot.names g)
  sameSupports : f.map (fun r => (Names r).toFinset) = g.map (fun r => (Names r).toFinset)
  linear : Linear f ∧ Linear g
  equalLeft : ∀ a, Source f a → a u = a v
  modelRight : Pinned (g,u,v)
  anchorsDecline : Anchors.decide (f,u,v) = none ∧ Anchors.decide (g,u,v) = none
  empty : ∀ d ≤ cap, HornPair.evidenceAt d (body f) = [] ∧ HornPair.evidenceAt d (body g) = []
  pinnedProbesDecline : ∀ d ≤ cap, ∀ s t,
    Probe.scan d (((body f).restrict u s).restrict v t) = false ∧
      Probe.scan d (((body g).restrict u s).restrict v t) = false

theorem DepthBoundary.left_unsat {cap : Nat} {f g : Form} {u v : Nat}
    (certificate : DepthBoundary cap f g u v) : ¬ Pinned (f,u,v) := by
  rintro ⟨a,model,yes,no⟩
  exact Bool.noConfusion (yes.symm.trans ((certificate.equalLeft a model).trans no))

theorem DepthBoundary.static_fixed {cap : Nat} {f g : Form} {u v : Nat}
    (certificate : DepthBoundary cap f g u v) :
    Static.Ground.run (f,u,v) = (f,u,v) ∧ Static.Ground.run (g,u,v) = (g,u,v) :=
  ⟨static_eq_of_linear certificate.linear.1,static_eq_of_linear certificate.linear.2⟩

theorem DepthBoundary.reciprocal_declines {cap : Nat} {f g : Form} {u v : Nat}
    (certificate : DepthBoundary cap f g u v) :
    Wires.decide (f,u,v) = none ∧ Wires.decide (g,u,v) = none :=
  ⟨joint_wires_declines ⟨certificate.linear.1,certificate.anchorsDecline.1⟩,
    joint_wires_declines ⟨certificate.linear.2,certificate.anchorsDecline.2⟩⟩

theorem DepthBoundary.saturation_fixed {cap d : Nat} {f g : Form} {u v : Nat}
    (certificate : DepthBoundary cap f g u v) (bounded : d ≤ cap) :
    HornPair.runWith (HornPair.evidenceAt d) (body f) = body f ∧
      HornPair.runWith (HornPair.evidenceAt d) (body g) = body g :=
  ⟨HornPair.runWith_fixed_of_empty (certificate.empty d bounded).1,
    HornPair.runWith_fixed_of_empty (certificate.empty d bounded).2⟩

theorem DepthBoundary.schedule_fixed {cap : Nat} {f g : Form} {u v : Nat}
    (certificate : DepthBoundary cap f g u v) (depths : List Nat)
    (bounded : ∀ d ∈ depths, d ≤ cap) :
    depths.foldl (fun h d => HornPair.runWith (HornPair.evidenceAt d) h) (body f) = body f ∧
      depths.foldl (fun h d => HornPair.runWith (HornPair.evidenceAt d) h) (body g) = body g := by
  induction depths with
  | nil => exact ⟨rfl,rfl⟩
  | cons d rest ih =>
    obtain ⟨left,right⟩ := certificate.saturation_fixed (bounded d List.mem_cons_self)
    simpa only [List.foldl_cons,left,right] using (ih (fun b used => bounded b (List.mem_cons_of_mem _ used)))

private theorem removed_still_live {core : Hypergraph} {removed : Finset Nat}
    (size : ThreeUniform core) (bad : ¬ ∃ a, Coloring core a)
    (minimal : ∀ e ∈ core, ∃ a, Coloring (core.erase e) a)
    (member : removed ∈ core) {n : Nat} (on : n ∈ removed) :
    ∃ e ∈ core.erase removed, n ∈ e := by
  by_contra notLive
  have one : (core.filter fun e => n ∈ e) = {removed} := by
    ext e
    rw [Finset.mem_filter,Finset.mem_singleton]
    constructor
    · rintro ⟨inside,used⟩
      by_contra apart
      exact notLive ⟨e,Finset.mem_erase.mpr ⟨apart,inside⟩,used⟩
    · rintro rfl
      exact ⟨member,on⟩
  have count := NAE.no_leaf_of_minimal_noncolorable core size bad minimal member on
  rw [one,Finset.card_singleton] at count
  exact count rfl

private theorem two_outside_removed {core : Hypergraph} (size : ThreeUniform core)
    (expand : LargeUnions core 2) {removed exterior : Finset Nat} (hr : removed ∈ core)
    (he : exterior ∈ core.erase removed) :
    ∃ u v, u ∈ removed ∧ v ∈ removed ∧ u ∉ exterior ∧ v ∉ exterior ∧ u ≠ v := by
  have extCore := (Finset.mem_erase.mp he).2
  have apart := (Finset.mem_erase.mp he).1
  have small : (removed ∩ exterior).card ≤ 1 := by
    by_contra! big
    obtain ⟨p,hp,t,ht,ne⟩ := Finset.one_lt_card.mp big
    have first := Finset.mem_inter.mp hp
    have last := Finset.mem_inter.mp ht
    exact apart (shared_names_force_same_support size expand hr extCore ne first.1 last.1 first.2 last.2).symm
  have total := Finset.card_sdiff_add_card_inter removed exterior
  rw [size removed hr] at total
  obtain ⟨u,hu,v,hv,different⟩ := Finset.one_lt_card.mp (show 1 < (removed \ exterior).card by omega)
  obtain ⟨uIn,uOff⟩ := Finset.mem_sdiff.mp hu
  obtain ⟨vIn,vOff⟩ := Finset.mem_sdiff.mp hv
  exact ⟨u,v,uIn,vIn,uOff,vOff,different⟩

private theorem name_in_orientation {edges : Hypergraph} {orient : Finset Nat → Triple}
    (shape : Supports edges orient) {n : Nat} (live : ∃ e ∈ edges, n ∈ e) :
    n ∈ Pivot.names (orientedRows edges orient) := by
  obtain ⟨e,he,hn⟩ := live
  apply List.mem_flatMap.mpr
  refine ⟨orient e,List.mem_map_of_mem (Finset.mem_toList.mpr he),List.mem_toFinset.mp ?_⟩
  rwa [shape e he]

theorem hidden_equality {core : Hypergraph} {removed : Finset Nat} {orient : Finset Nat → Triple}
    {c : Nat → Bool} (impossible : ¬ ∃ a, Coloring core a) (color : Coloring (core.erase removed) c)
    (shape : Supports (core.erase removed) orient)
    (centers : ∀ e ∈ core.erase removed, MinorityCenter c (orient e))
    {u v : Nat} (hu : u ∈ removed) (hv : v ∈ removed)
    (a : Nat → Bool) (model : Source (orientedRows (core.erase removed) orient) a) :
    a u = a v := by
  have hasColor : ∃ f, Coloring (core.erase removed) f := ⟨c,color⟩
  have sameOld := (NAE.removed_ports_models impossible hasColor hu hv (c u) (c v)).mp ⟨c,color,rfl,rfl⟩
  let n := PolarityChange.assignment c a
  have valid : Coloring (core.erase removed) n := (oriented_coloring_exact shape centers a).mp model
  have sameNew := (NAE.removed_ports_models impossible hasColor hu hv (n u) (n v)).mp ⟨n,valid,rfl,rfl⟩
  cases fixed : c u <;> cases left : a u <;> cases right : a v <;>
    simp [n,PolarityChange.assignment,SignedPropagationSubstitution.signedValue,← sameOld,fixed,left,right]
      at sameNew ⊢

private theorem anchors_fail_on_erasure {core : Hypergraph} {orient : Finset Nat → Triple}
    (scaled : ThreeUniform core) (expand : LargeUnions core 2)
    {removed exterior : Finset Nat} (hr : removed ∈ core) (he : exterior ∈ core.erase removed)
    (shape : Supports (core.erase removed) orient) {u v : Nat} (aside : u ≠ v)
    (hu : u ∈ removed) (hv : v ∈ removed) (uOff : u ∉ exterior) (vOff : v ∉ exterior) :
    Anchors.decide (orientedRows (core.erase removed) orient,u,v) = none := by
  let rest := core.erase removed
  let f := orientedRows rest orient
  have size : ThreeUniform rest := fun e he' => scaled e (Finset.erase_subset _ _ he')
  have within : LargeUnions rest 2 :=
    fun t sub live count => expand t (sub.trans (Finset.erase_subset _ _)) live count
  have noBoth : ∀ r ∈ f, ¬ (u ∈ Names r ∧ v ∈ Names r) := by
    intro r seen both
    obtain ⟨e,he',rfl⟩ := List.mem_map.mp seen
    have member := Finset.mem_toList.mp he'
    have a : u ∈ e := by rw [← shape e member]; exact List.mem_toFinset.mpr both.1
    have b : v ∈ e := by rw [← shape e member]; exact List.mem_toFinset.mpr both.2
    have eq := shared_names_force_same_support scaled expand
      (Finset.mem_erase.mp member).2 hr aside a b hu hv
    exact (Finset.mem_erase.mp member).1 eq
  have used : orient exterior ∈ f := List.mem_map_of_mem (Finset.mem_toList.mpr he)
  have untouched : ∀ n ∈ Names (orient exterior), n ≠ u ∧ n ≠ v := by
    intro n hn
    have usedName : n ∈ exterior := by rw [← shape exterior he]; exact List.mem_toFinset.mpr hn
    exact ⟨fun same => uOff (same ▸ usedName),fun same => vOff (same ▸ usedName)⟩
  rcases eq : orient exterior with ⟨x,y,z⟩
  rw [eq] at used untouched
  exact anchor_declines_seedless (q := (f,u,v)) (oriented_linear size shape within) aside noBoth used untouched

theorem expansion_depth_boundary (edges : Hypergraph) (cap : Nat) (size : ThreeUniform edges)
    (expand : LargeUnions edges (cap+2)) (bad : ¬ ∃ a, Coloring edges a) :
    ∃ f g u v, DepthBoundary cap f g u v := by
  obtain ⟨core,sub,impossible,minimal⟩ := NAE.minimal_noncolorable_subgraph edges bad
  have coreSize : ThreeUniform core := fun r hr => size r (sub hr)
  have coreExpand : LargeUnions core 2 :=
    fun t inside live count => expand t (inside.trans sub) live (by omega)
  have nonempty : core.Nonempty := by
    by_contra no
    have empty := Finset.not_nonempty_iff_eq_empty.mp no
    exact impossible ⟨fun _ => false,by simp [Coloring,empty]⟩
  obtain ⟨e,he⟩ := nonempty
  have edgeLive : e.Nonempty := Finset.card_pos.mp (by rw [coreSize e he]; decide)
  obtain ⟨n,hn⟩ := edgeLive
  obtain ⟨q,hq,_⟩ := removed_still_live coreSize impossible minimal he hn
  obtain ⟨u,v,hu,hv,uOff,vOff,aside⟩ := two_outside_removed coreSize coreExpand he hq
  let rest := core.erase e
  have restSub : rest ⊆ edges := (Finset.erase_subset _ _).trans sub
  have restSize : ThreeUniform rest := fun r hr => size r (restSub hr)
  have restExpand (d : Nat) (covered : d ≤ cap) : LargeUnions rest (d+2) :=
    fun t inside live count => expand t (inside.trans restSub) live (by omega)
  obtain ⟨c,color⟩ := minimal e he
  obtain ⟨f,fShape,centers⟩ := find_minority_orientation restSize color
  obtain ⟨g,gShape,away⟩ := find_orientation_away rest restSize u
  have uLive := removed_still_live coreSize impossible minimal he hu
  have vLive := removed_still_live coreSize impossible minimal he hv
  have rightModel : Pinned (orientedRows rest g,u,v) := by
    refine ⟨fun n => n == u,orientation_away_model restSize gShape away,?_,?_⟩
    · change (u == u) = true
      simp
    · change (v == u) = false
      simp [aside.symm]
  refine ⟨orientedRows rest f,orientedRows rest g,u,v,?_⟩
  exact {
    apart := aside
    live := ⟨⟨name_in_orientation fShape uLive,name_in_orientation fShape vLive⟩,
      ⟨name_in_orientation gShape uLive,name_in_orientation gShape vLive⟩⟩
    sameSupports := (oriented_support_list fShape).trans (oriented_support_list gShape).symm
    linear := ⟨oriented_linear restSize fShape (restExpand 0 (by simp)),
      oriented_linear restSize gShape (restExpand 0 (by simp))⟩
    equalLeft := hidden_equality impossible color fShape centers hu hv
    modelRight := rightModel
    anchorsDecline := ⟨anchors_fail_on_erasure coreSize coreExpand he hq fShape aside hu hv uOff vOff,
      anchors_fail_on_erasure coreSize coreExpand he hq gShape aside hu hv uOff vOff⟩
    empty := fun d bound => ⟨oriented_evidence_empty restSize fShape (restExpand d bound),
      oriented_evidence_empty restSize gShape (restExpand d bound)⟩
    pinnedProbesDecline := fun d bound s t =>
      ⟨oriented_two_pin_probe restSize fShape (restExpand d bound) aside s t,
        oriented_two_pin_probe restSize gShape (restExpand d bound) aside s t⟩
  }

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage
