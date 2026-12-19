import ResidualBorrowedCoverHornSolver
import ResidualChainResourceMatching
import ResidualOrientedLinkMatching

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity
open CanonicalResidual.ProjectionWidth
open CanonicalResidual.SemanticSupport
open CanonicalResidual.OrientedLinkBatch
open scoped List

set_option maxRecDepth 19000
set_option maxHeartbeats 2000000

def positiveRow (r : Clause') : Bool := r.all Prod.snd

def legalRow (r : Clause') : Bool := positiveRow r || ChainMatching.Resources.negativePair r

def groups (f : Rows) : Rows := f.filter positiveRow

def domains (f : Rows) : List ChoicePair.Domain := (groups f).zipIdx

def pool (f : Rows) : List ChoicePair.Choice := ChoicePair.options (domains f)

abbrev collisions := ChainMatching.Resources.collisionTable

def tags (f : Rows) : List ChoiceMatching.Tag := ChoiceMatching.tags (collisions f) (pool f)

def rowKey (i : Nat) : Clause' := [(i,true)]

def colorKey (c : ChoicePair.Choice) : Clause' := [(c.1,true),c.2]

def job (t : ChoiceMatching.Tag) : Job := (t.1.2.1,rowKey t.1.1,colorKey t.2)

def jobs (f : Rows) : List Job := (tags f).map job

def ready (f : Rows) : Bool := f.all legalRow && ChoiceMatching.verified (collisions f) (tags f)

def matching (f : Rows) : List Job := Matching.pick (Matching.board (jobs f))

theorem scheme_recognized {f : Rows} {color : ChoicePair.Choice → ChoicePair.Choice}
    (legal : f.all legalRow = true) (shape : ChoiceMatching.Scheme (collisions f) (pool f) color) :
    ready f = true := by
  simp [ready,legal,tags,ChoiceMatching.discovers_scheme shape]

private theorem row_key_inj : Function.Injective rowKey := by
  intro i j h
  simpa [rowKey] using h

private theorem color_key_inj : Function.Injective colorKey := by
  intro a b h
  rcases a with ⟨i,l⟩
  rcases b with ⟨j,r⟩
  simp [colorKey] at h
  exact Prod.ext h.1 h.2

private theorem matching_job {f : Rows} {j : Job} (hit : j ∈ matching f) :
    ∃ t ∈ tags f, job t = j := by
  obtain ⟨e,_,read⟩ := List.mem_filterMap.mp hit
  exact List.mem_map.mp (Matching.read_fields read).1

private theorem tagged {f : Rows} {t : ChoiceMatching.Tag} (used : t ∈ tags f) :
    t.1 ∈ pool f ∧ t.2 = ChoiceMatching.label (collisions f) (pool f) t.1 := by
  obtain ⟨c,h,rfl⟩ := List.mem_map.mp used
  exact ⟨h,rfl⟩

private theorem in_domain {f : Rows} {v : ChoicePair.Choice} (hv : v ∈ pool f) :
    ∃ d ∈ domains f, v.1 = d.2 ∧ v.2 ∈ d.1 := by
  obtain ⟨d,hd,fromD⟩ := List.mem_flatMap.mp hv
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp fromD
  exact ⟨d,hd,rfl,hl⟩

private theorem same_domain {f : Rows} {d e : ChoicePair.Domain} (hd : d ∈ domains f)
    (he : e ∈ domains f) (same : d.2 = e.2) : d = e := by
  exact ChoicePair.eq_of_id (by simp [domains,List.zipIdx_map_snd,List.nodup_range']) hd he same

private theorem keys_nodup (f : Rows) : ((domains f).map fun d => rowKey d.2).Nodup := by
  have basic : ((domains f).map Prod.snd).Nodup := by simp [domains,List.zipIdx_map_snd,List.nodup_range']
  simpa only [List.map_map,Function.comp_def] using basic.map row_key_inj

private theorem picked_keys_nodup (f : Rows) :
    ((matching f).map fun j => j.2.1).Nodup :=
  (List.nodup_map_iff_inj_on (Matching.pick_nodup (jobs f))).mpr
    (fun _ hj _ hk same => Matching.separated hj hk (Or.inl same))

private theorem picked_keys_subset (f : Rows) :
    ((matching f).map fun j => j.2.1) ⊆ (domains f).map (fun d => rowKey d.2) := by
  intro l hl
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
  obtain ⟨t,ht,rfl⟩ := matching_job hj
  obtain ⟨d,hd,same,_⟩ := in_domain (tagged ht).1
  exact List.mem_map.mpr ⟨d,hd,(congrArg rowKey same).symm⟩

private theorem positive_groups (f : Rows) :
    ChainMatching.Resources.positiveRows ((groups f).map (List.map Prod.fst)) = groups f := by
  unfold ChainMatching.Resources.positiveRows
  rw [List.map_map]
  conv => rhs; rw [← List.map_id (groups f)]
  apply List.map_congr_left
  intro r hr
  simp only [Function.comp_apply,List.map_map]
  conv => rhs; rw [← List.map_id r]
  apply List.map_congr_left
  intro l hl
  exact Prod.ext rfl (List.all_eq_true.mp (List.mem_filter.mp hr).2 l hl).symm

private theorem projected_sat {f : Rows} (permitted : f.all legalRow = true) :
    f.Satisfiable ↔ (ChainMatching.Resources.project f ((groups f).map (List.map Prod.fst))).Satisfiable := by
  have exactness (a : Nat → Bool) : f.eval a = true ↔
      (ChainMatching.Resources.project f ((groups f).map (List.map Prod.fst))).eval a = true := by
    rw [ChainMatching.Resources.project,positive_groups,CNF.eval_append,Bool.and_eq_true_iff]
    constructor
    · intro y
      have yes := (CNF.eval_eq_true_iff ..).mp y
      exact ⟨(CNF.eval_eq_true_iff ..).mpr (fun r hr => yes r (List.mem_filter.mp hr).1),
        (CNF.eval_eq_true_iff ..).mpr (fun r hr => yes r (List.mem_filter.mp hr).1)⟩
    · rintro ⟨safe,hit⟩
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r hr
      rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp permitted r hr) with positive | negative
      · exact (CNF.eval_eq_true_iff ..).mp hit _ (List.mem_filter.mpr ⟨hr,positive⟩)
      · exact (CNF.eval_eq_true_iff ..).mp safe _ (List.mem_filter.mpr ⟨hr,negative⟩)
  exact exists_congr exactness

private theorem model_for_domains {f : Rows} (permitted : f.all legalRow = true) (sat : f.Satisfiable) :
    ChoicePair.Model (domains f,ChoicePair.initialRelation (collisions f) (pool f)) := by
  have model := (ChainMatching.Resources.project_exact f ((groups f).map (List.map Prod.fst))).mp
    ((projected_sat permitted).mp sat)
  simpa only [positive_groups,domains,pool] using model

private theorem enough_picked {f : Rows} (good : ready f = true) (sat : f.Satisfiable) :
    (domains f).length ≤ (matching f).length := by
  obtain ⟨legal,ok⟩ := Bool.and_eq_true_iff.mp good
  obtain ⟨pick,allowed,compatible⟩ := model_for_domains legal sat
  let color := ChoiceMatching.label (collisions f) (pool f)
  let edge (d : ChoicePair.Domain) := (ChoicePair.offer d (pick d.2),color (ChoicePair.offer d (pick d.2)))
  let alt := (domains f).map (job ∘ edge)
  have shape := (ChoiceMatching.verified_iff ..).mp ok
  have live (d : ChoicePair.Domain) (hd : d ∈ domains f) : (edge d).1 ∈ pool f :=
    ChoicePair.offer_mem hd (allowed d hd)
  have avail : alt ⊆ jobs f := by
    intro j hj
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hj
    exact List.mem_map_of_mem (List.mem_map_of_mem (live d hd))
  have first : (alt.map fun j => j.2.1).Nodup := by
    simpa only [alt,List.map_map,Function.comp_def,job,edge,ChoicePair.offer] using keys_nodup f
  have other : (alt.map fun j => j.2.2).Nodup := by
    simp only [alt,List.map_map]
    apply (List.nodup_map_iff_inj_on (List.Nodup.of_map Prod.snd (List.nodup_zipIdx_map_snd (groups f)))).mpr
    intro d hd e he same
    by_contra apart
    have ids : d.2 ≠ e.2 := fun eq => apart (same_domain hd he eq)
    have pass := ((ChoicePair.allowed_initialized ..).mp (compatible d hd e he ids)).2.2
    have scheme := shape _ (live d hd) _ (live e he) ids
    change ChoicePath.compatible (collisions f) (pick d.2) (pick e.2) = decide ((edge d).2 ≠ (edge e).2) at scheme
    have pass' : ChoicePath.compatible (collisions f) (pick d.2) (pick e.2) = true := pass
    rw [pass'] at scheme
    exact (of_decide_eq_true scheme.symm) (color_key_inj same)
  simpa only [alt,List.length_map,matching] using Matching.pick_maximum avail first other

private theorem picked_count (f : Rows) : (matching f).length ≤ (domains f).length := by
  simpa only [List.length_map] using
    List.Nodup.length_le_of_subset (picked_keys_nodup f) (picked_keys_subset f)

theorem matching_size_exact_of_sat {f : Rows} (good : ready f = true) (sat : f.Satisfiable) :
    (matching f).length = (domains f).length :=
  Nat.le_antisymm (picked_count f) (enough_picked good sat)

theorem matching_model {f : Rows} (good : ready f = true)
    (full : (matching f).length = (domains f).length) :
    f.eval ((matching f).map Prod.fst).contains = true := by
  obtain ⟨legal,ok⟩ := Bool.and_eq_true_iff.mp good
  have scheme := (ChoiceMatching.verified_iff ..).mp ok
  have leftCovers : (domains f).map (fun d => rowKey d.2) ⊆ ((matching f).map fun j => j.2.1) := by
    have small := Finset.card_le_card (fun _ h => List.mem_toFinset.mpr (picked_keys_subset f (List.mem_toFinset.mp h)))
    have counts : (((matching f).map fun j => j.2.1).toFinset).card =
        (((domains f).map (fun d => rowKey d.2)).toFinset).card := by
      simpa only [List.toFinset_card_of_nodup (picked_keys_nodup f),
        List.toFinset_card_of_nodup (keys_nodup f),List.length_map] using full
    have eq := Finset.eq_of_subset_of_card_le
      (fun _ h => List.mem_toFinset.mpr (picked_keys_subset f (List.mem_toFinset.mp h))) counts.ge
    intro k hk
    exact List.mem_toFinset.mp (eq.symm ▸ List.mem_toFinset.mpr hk)
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp legal r hr) with pos | neg
  · have group : r ∈ groups f := List.mem_filter.mpr ⟨hr,pos⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp group
    let d := ((groups f)[i],i)
    have hd : d ∈ domains f := ChoiceMatching.at_zip _ ⟨i,hi⟩
    obtain ⟨j,hj,key⟩ := List.mem_map.mp (leftCovers (List.mem_map_of_mem hd))
    obtain ⟨t,ht,rfl⟩ := matching_job hj
    obtain ⟨e,he,id,lit⟩ := in_domain (tagged ht).1
    have same : e = d := same_domain he hd (id.symm.trans (row_key_inj key))
    have inside : t.1.2 ∈ (groups f)[i] := by
      rw [same] at lit
      exact lit
    have sign := List.all_eq_true.mp pos _ inside
    exact (Clause.eval_eq_true_iff ..).mpr ⟨_,inside,
      sign.symm ▸ List.contains_iff_mem.mpr (List.mem_map_of_mem hj)⟩
  · obtain ⟨x,y,apart,rfl⟩ := ChainMatching.Resources.table_row (List.mem_filter.mpr ⟨hr,neg⟩)
    have pairRow : [(x,false),(y,false)] ∈ collisions f := List.mem_filter.mpr ⟨hr,neg⟩
    apply Bool.eq_true_of_not_eq_false
    intro no
    have xx := (Clause.eval_eq_false_iff ..).mp no (x,false) (by simp)
    have yy := (Clause.eval_eq_false_iff ..).mp no (y,false) (by simp)
    obtain ⟨j,hj,jx⟩ := List.mem_map.mp (List.contains_iff_mem.mp xx)
    obtain ⟨k,hk,ky⟩ := List.mem_map.mp (List.contains_iff_mem.mp yy)
    obtain ⟨a,ha,rfl⟩ := matching_job hj
    obtain ⟨b,hb,rfl⟩ := matching_job hk
    have clash : job a ≠ job b := fun eq => apart (jx.symm.trans ((congrArg Prod.fst eq).trans ky))
    have ids : a.1.1 ≠ b.1.1 := fun eq =>
      clash (Matching.separated hj hk (Or.inl (congrArg rowKey eq)))
    have compat := scheme _ (tagged ha).1 _ (tagged hb).1 ids
    have sigA : a.1.2.2 = true := by
      obtain ⟨g,hg,_,inG⟩ := in_domain (tagged ha).1
      obtain ⟨hi,eq⟩ := ChoiceMatching.read_zip hg
      exact List.all_eq_true.mp (List.mem_filter.mp (List.getElem_mem hi)).2 _ (eq.symm ▸ inG)
    have sigB : b.1.2.2 = true := by
      obtain ⟨g,hg,_,inG⟩ := in_domain (tagged hb).1
      obtain ⟨hi,eq⟩ := ChoiceMatching.read_zip hg
      exact List.all_eq_true.mp (List.mem_filter.mp (List.getElem_mem hi)).2 _ (eq.symm ▸ inG)
    have xlit : a.1.2 = (x,true) := Prod.ext jx sigA
    have ylit : b.1.2 = (y,true) := Prod.ext ky sigB
    have blocked : ChainMatching.clash (collisions f) x y = true :=
      Bool.or_eq_true_iff.mpr (Or.inl (List.contains_iff_mem.mpr pairRow))
    change ChoicePath.compatible (collisions f) a.1.2 b.1.2 = _ at compat
    rw [xlit,ylit,ChainMatching.Resources.table_compatible,blocked] at compat
    have equal := of_decide_eq_false compat.symm
    exact clash (Matching.separated hj hk (Or.inr
      (congrArg colorKey ((tagged ha).2.trans ((not_ne_iff.mp equal).trans (tagged hb).2.symm)))))

def matchable (f : Rows) : Bool :=
  decide ((matching f).length = (domains f).length)

theorem matchable_exact {f : Rows} (good : ready f = true) :
    matchable f = true ↔ f.Satisfiable := by
  rw [matchable,decide_eq_true_eq]
  exact ⟨fun hit => ⟨_,matching_model good hit⟩,matching_size_exact_of_sat good⟩

#print axioms scheme_recognized
#print axioms matching_size_exact_of_sat
#print axioms matching_model
#print axioms matchable_exact

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources
