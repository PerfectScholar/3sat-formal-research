import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankTables
import ResidualProbeSharedSeedPairCoverEliminateInterfaceOrderNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables

open Cslib.Logic.PL Cslib.Complexity
open SourceBackdoor (Names)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CoverEliminate (Network Within)

set_option maxHeartbeats 1500000

def key (pins : Pins) : Names := (pins.filter Prod.snd).map Prod.fst

def negative (r : Report) : Phases := r.2.1.filter fun pins => !r.2.2.contains pins

def penalty (r : Report) : CoverEliminate.Table :=
  (r.1,(negative r).map fun pins => (key pins,1))

def clauseScope (r : Clause Nat) : Names := (r.map Prod.fst).dedup

def clauseCost (r : Clause Nat) (picked : Names) : Nat :=
  if r.eval picked.contains then 0 else 1

def clauseTable (r : Clause Nat) : CoverEliminate.Table := CoverEliminate.tableOf 2 (clauseScope r) (clauseCost r)

def prices (batch : Batch) : Network := batch.1.map clauseTable ++ batch.2.map penalty

theorem stamp_key (ports : Names) (a : Nat → Bool) :
    key (stamp ports a) = ports.filter a := by
  simp [key,stamp,List.filter_map,List.map_map,Function.comp_def]

theorem stamp_eq_of_key {ports : Names} {a b : Nat → Bool}
    (same : key (stamp ports a) = key (stamp ports b)) : stamp ports a = stamp ports b := by
  rw [stamp_key,stamp_key] at same
  apply List.map_congr_left
  intro v hv
  have eq : a v = b v := Bool.eq_iff_iff.mpr ⟨fun yes => by
    have seen : v ∈ ports.filter a := List.mem_filter.mpr ⟨hv,yes⟩
    exact (List.mem_filter.mp (same ▸ seen)).2,fun yes => by
    have seen : v ∈ ports.filter b := List.mem_filter.mpr ⟨hv,yes⟩
    exact (List.mem_filter.mp (same.symm ▸ seen)).2⟩
  exact congrArg (v,·) eq

private theorem lookup_unit_zero (keys : List Names) (wanted : Names) :
    CoverEliminate.lookup (keys.map fun xs => (xs,1)) wanted = 0 ↔ wanted ∉ keys := by
  unfold CoverEliminate.lookup
  cases hit : (keys.map fun xs => (xs,1)).find? (fun r => r.1 == wanted) with
  | none =>
    have no : wanted ∉ keys := by
      intro used
      exact (List.find?_eq_none.mp hit (wanted,1) (List.mem_map_of_mem used)) (by simp)
    simp [no]
  | some r =>
    obtain ⟨row,listed,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hit)
    have found : row = wanted := beq_iff_eq.mp (List.find?_some (p := fun r : Names × Nat => r.1 == wanted) hit)
    subst row
    simp [listed]

theorem penalty_zero {batch : Batch} (ready : Ready batch) {r : Report} (used : r ∈ batch.2)
    (picked : Names) (base : batch.1.eval picked.contains = true) :
    CoverEliminate.read picked (penalty r) = 0 ↔ stamp r.1 picked.contains ∈ r.2.2 := by
  obtain ⟨projection,_⟩ := ready.2 r used
  let pins := stamp r.1 picked.contains
  have live : pins ∈ r.2.1 := (projection pins).mpr
    ((ProjectedPins.projection_exact ready.1 r.1 pins).mpr ⟨picked.contains,base,rfl⟩)
  have same : CoverEliminate.project r.1 picked = key pins := (stamp_key _ _).symm
  have keys : key pins ∈ (negative r).map key ↔ pins ∈ negative r := by
    constructor
    · intro hp
      obtain ⟨other,ho,keyEq⟩ := List.mem_map.mp hp
      have inReport : other ∈ r.2.1 := (List.mem_filter.mp ho).1
      obtain ⟨a,_,formed⟩ := (ProjectedPins.projection_exact ready.1 r.1 other).mp ((projection other).mp inReport)
      change other = stamp r.1 a at formed
      rw [formed] at keyEq
      have eq : other = pins := formed.trans (stamp_eq_of_key keyEq)
      exact eq ▸ ho
    · exact List.mem_map_of_mem
  change CoverEliminate.lookup ((negative r).map fun p => (key p,1)) (CoverEliminate.project r.1 picked) = 0 ↔ _
  rw [same,show (negative r).map (fun p => (key p,1)) =
    ((negative r).map key).map (fun xs => (xs,1)) by simp only [List.map_map,Function.comp_def],
    lookup_unit_zero,keys]
  simp [negative,live,pins]

theorem clause_table_zero {r : Clause Nat} (width : r.length ≤ 2) (picked : Names) :
    CoverEliminate.read picked (clauseTable r) = 0 ↔ r.eval picked.contains = true := by
  have size : (clauseScope r).length ≤ 2 :=
    (List.dedup_sublist _).length_le.trans (by simpa only [List.length_map] using width)
  rw [clauseTable,CoverEliminate.tableOf_read size,clauseCost]
  have same : r.eval (CoverEliminate.project (clauseScope r) picked).contains = r.eval picked.contains := by
    apply Bool.eq_iff_iff.mpr
    simp only [Clause.eval_eq_true_iff]
    refine exists_congr fun l => and_congr_right fun hl => ?_
    have scope : l.1 ∈ clauseScope r := by
      simp only [clauseScope,List.mem_dedup]
      exact List.mem_map_of_mem hl
    have value : (CoverEliminate.project (clauseScope r) picked).contains l.1 = picked.contains l.1 := by
      apply Bool.eq_iff_iff.mpr
      simp [CoverEliminate.project,scope]
    rw [value]
  simp [same]

private theorem energy_zero_iff (network : Network) (picked : Names) :
    CoverEliminate.energy network picked = 0 ↔ ∀ t ∈ network, CoverEliminate.read picked t = 0 := by
  induction network with
  | nil => simp [CoverEliminate.energy]
  | cons t more ih =>
    change CoverEliminate.read picked t + CoverEliminate.energy more picked = 0 ↔ _
    simp only [Nat.add_eq_zero_iff,ih,List.forall_mem_cons]

theorem prices_exact (batch : Batch) (ready : Ready batch) :
    Within 0 (prices batch) ↔ ∃ a, Model batch a := by
  constructor
  · rintro ⟨picked,budget⟩
    have each := (energy_zero_iff _ _).mp (Nat.le_zero.mp budget)
    have base : batch.1.eval picked.contains = true := (CNF.eval_eq_true_iff _ _).mpr fun r hr =>
      (clause_table_zero (ready.1 r hr) picked).mp (each _ (List.mem_append_left _ (List.mem_map_of_mem hr)))
    refine ⟨picked.contains,base,?_⟩
    intro t used
    exact (penalty_zero ready used picked base).mp (each _ (List.mem_append_right _
      (List.mem_map_of_mem used)))
  · rintro ⟨a,base,all⟩
    let picked := (CoverEliminate.names (prices batch)).filter a
    have agrees (v : Nat) (live : v ∈ CoverEliminate.names (prices batch)) : picked.contains v = a v := by
      apply Bool.eq_iff_iff.mpr
      simp [picked,live]
    have onBase : batch.1.eval picked.contains = true := (CNF.eval_congr (fun v hv => agrees v (by
      obtain ⟨r,used,b,hl⟩ := CNF.mem_vars.mp hv
      apply CoverEliminate.mem_names.mpr
      refine ⟨clauseTable r,List.mem_append_left _ (List.mem_map_of_mem used),?_⟩
      change v ∈ clauseScope r
      simp only [clauseScope,List.mem_dedup]
      exact List.mem_map_of_mem hl))).trans base
    refine ⟨picked,Nat.le_of_eq ((energy_zero_iff _ _).mpr ?_)⟩
    intro row used
    rcases List.mem_append.mp used with left | right
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp left
      exact (clause_table_zero (ready.1 r hr) picked).mpr ((CNF.eval_eq_true_iff _ _).mp onBase r hr)
    · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp right
      have same : stamp t.1 picked.contains = stamp t.1 a := by
        apply List.map_congr_left
        intro v hv
        exact congrArg (v,·) (agrees v (CoverEliminate.mem_names.mpr
          ⟨penalty t,List.mem_append_right _ (List.mem_map_of_mem ht),hv⟩))
      exact (penalty_zero ready ht picked onBase).mpr (same.symm ▸ all t ht)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables
