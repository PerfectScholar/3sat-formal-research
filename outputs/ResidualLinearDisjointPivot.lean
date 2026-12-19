import ResidualDisjointPhaseProjection
import ResidualHornPairLinearBarrier
import ResidualPureSweep

/-! A row-distinct linear signed instance has disjoint two-literal tails
at every incident variable. With both signs present every pivot is blocked. -/
namespace CanonicalResidual.SemanticPivotFactor.DisjointPhases

open Cslib.Logic.PL Finset DistinctSupports
open BoundedPivot (localRows phase)

set_option maxHeartbeats 4400000
set_option maxRecDepth 20700

private def erase (v : Nat) (r : Clause Nat) : Clause Nat := r.filter (fun l => decide (l.1 ≠ v))

private theorem row_names_nd {r : Clause Nat} (fit : r.length = 3 ∧ (support r).card = 3) :
    (r.map Prod.fst).Nodup := by
  have size : (r.map Prod.fst).dedup.length = (r.map Prod.fst).length := by
    rw [← List.card_toFinset,List.length_map]
    exact fit.2.trans fit.1.symm
  have eq := (List.dedup_sublist _).eq_of_length size
  rw [← eq]
  exact List.nodup_dedup _

private theorem incident_iff {f : CNF Nat} {v : Nat} {r : Clause Nat} :
    r ∈ localRows (f,v) ↔ r ∈ f ∧ v ∈ support r := by
  simp only [localRows,BoundedPivot.endpoints,PairProjection.localRows,List.mem_filter,
    PairProjection.touches,Bool.or_self,List.any_eq_true,beq_iff_eq,support_mem]

private theorem not_both {v : Nat} {b : Bool} {r : Clause Nat} (nd : (r.map Prod.fst).Nodup)
    (taken : (v,b) ∈ r) : (v,!b) ∉ r := by
  intro clash
  have eq : (v,b) = (v,!b) := (List.nodup_map_iff_inj_on nd.of_map).mp nd _ taken _ clash rfl
  have signs := congrArg Prod.snd eq
  cases b <;> contradiction

private theorem other_sign {v : Nat} {b : Bool} {r : Clause Nat} (live : v ∈ support r)
    (absent : (v,b) ∉ r) : (v,!b) ∈ r := by
  obtain ⟨⟨w,s⟩,used,same⟩ := support_mem.mp live
  change w = v at same
  subst w
  cases b <;> cases s <;> simp_all

private theorem erase_width {v : Nat} {r : Clause Nat} (fit : r.length = 3 ∧ (support r).card = 3)
    (live : v ∈ support r) : (erase v r).length = 2 := by
  have nd := row_names_nd fit
  have used : v ∈ r.map Prod.fst := List.mem_toFinset.mp live
  have one : (r.filter (fun l => l.1 == v)).length = 1 := by
    have count := nd.count_of_mem used
    rw [List.count_eq_length_filter,List.filter_map,List.length_map] at count
    exact count
  have split := (List.filter_append_perm (fun l : Literal Nat => l.1 == v) r).length_eq
  have apart : (r.filter (fun l => !(l.1 == v))) = erase v r := by
    apply List.filter_congr
    intro l _
    by_cases eq : l.1 = v <;> simp [eq]
  rw [List.length_append,one,apart,fit.1] at split
  omega

private theorem erase_names_nd (v : Nat) {r : Clause Nat} (fit : r.length = 3 ∧ (support r).card = 3) :
    ((erase v r).map Prod.fst).Nodup := (row_names_nd fit).sublist (List.filter_sublist.map _)

private theorem keep_and_erase {f : CNF Nat} {v : Nat} (b : Bool) :
    phase (f,v) b = ((localRows (f,v)).filter (fun r => decide ((v,b) ∉ r))).map (erase v) := by
  unfold phase CNF.restrict
  apply List.map_congr_left
  intro r kept
  have inc := incident_iff.mp (List.mem_filter.mp kept).1
  have notSelected := of_decide_eq_true (List.mem_filter.mp kept).2
  apply List.filter_congr
  rintro ⟨w,s⟩ listed
  by_cases eq : w = v
  · subst w
    have different : s ≠ b := fun same => notSelected (same ▸ listed)
    cases s <;> cases b <;> simp_all
  · have rest : (w,s) ≠ (v,!b) := fun same => eq (congrArg Prod.fst same)
    simp [eq,rest]

private theorem phase_width {f : CNF Nat} {v : Nat} (linear : HornPair.LinearThree f)
    {b : Bool} {r : Clause Nat} (used : r ∈ phase (f,v) b) : r.length = 2 := by
  rw [keep_and_erase] at used
  obtain ⟨s,seen,rfl⟩ := List.mem_map.mp used
  have inc := incident_iff.mp (List.mem_filter.mp seen).1
  exact erase_width (linear.1 s inc.1) inc.2

private theorem incident_tail_disjoint {f : CNF Nat} {v : Nat} (linear : HornPair.LinearThree f)
    {r s : Clause Nat} (hr : r ∈ localRows (f,v)) (hs : s ∈ localRows (f,v)) (ne : r ≠ s) :
    List.Disjoint ((erase v r).map Prod.fst) ((erase v s).map Prod.fst) := by
  apply List.disjoint_left.mpr
  intro w left right
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp left
  obtain ⟨m,hm,same⟩ := List.mem_map.mp right
  obtain ⟨lBefore,off⟩ := List.mem_filter.mp hl
  have apart : l.1 ≠ v := of_decide_eq_true off
  have vr := incident_iff.mp hr
  have vs := incident_iff.mp hs
  have both : ({l.1,v} : Finset Nat) ⊆ support r ∩ support s := by
    intro j key
    rcases Finset.mem_insert.mp key with rfl | hv
    · exact Finset.mem_inter.mpr ⟨support_mem.mpr ⟨l,lBefore,rfl⟩,
        support_mem.mpr ⟨m,(List.mem_filter.mp hm).1,same⟩⟩
    · obtain rfl := Finset.mem_singleton.mp hv
      exact Finset.mem_inter.mpr ⟨vr.2,vs.2⟩
  have impossible := (Finset.card_le_card both).trans (linear.2 r vr.1 s vs.1 ne)
  simp [apart] at impossible

private theorem phase_perm {f : CNF Nat} {v : Nat} (linear : HornPair.LinearThree f) :
    List.Perm (phase (f,v) false ++ phase (f,v) true) ((localRows (f,v)).map (erase v)) := by
  rw [keep_and_erase,keep_and_erase,← List.map_append]
  apply List.Perm.map
  have complement : (localRows (f,v)).filter (fun r => decide ((v,true) ∉ r)) =
      (localRows (f,v)).filter (fun r => !decide ((v,false) ∉ r)) := by
    apply List.filter_congr
    intro r used
    have inc := incident_iff.mp used
    have nd := row_names_nd (linear.1 r inc.1)
    by_cases no : (v,false) ∈ r
    · have notPositive : (v,true) ∉ r := not_both (b := false) nd no
      simp [no,notPositive]
    · have positive : (v,true) ∈ r := other_sign (b := false) inc.2 no
      simp [no,positive]
  rw [complement]
  exact List.filter_append_perm _ _

theorem of_linear {f : CNF Nat} (linear : HornPair.LinearThree f) (nd : f.Nodup) (v : Nat) :
    Separated (phases (f,v)) := by
  refine ⟨fun r used => (List.mem_append.mp used).elim (phase_width linear) (phase_width linear),?_⟩
  have named := ((phase_perm (v := v) linear).flatten).map (Prod.fst : Literal Nat → Nat)
  apply named.nodup_iff.mpr
  rw [List.map_flatten,List.flatten_eq_flatMap,List.flatMap_map,List.flatMap_map]
  let inc := localRows (f,v)
  change (inc.flatMap (fun r => (erase v r).map Prod.fst)).Nodup
  have localNd : inc.Nodup := nd.sublist List.filter_sublist
  refine List.nodup_flatMap.mpr ⟨?_,?_⟩
  · intro r used
    exact erase_names_nd v (linear.1 r (incident_iff.mp used).1)
  · exact (List.nodup_iff_pairwise_ne.mp localNd).imp_of_mem (incident_tail_disjoint linear)

theorem both_sides {f : CNF Nat} (linear : HornPair.LinearThree f) (both : PureSweep.BothSigns f)
    {v : Nat} (live : v ∈ f.vars) : Nonempty (PairIndex (phases (f,v))) := by
  have populated (b : Bool) : 0 < (phase (f,v) b).length := by
    obtain ⟨r,hr,pivot⟩ := both v live (!b)
    have inc : r ∈ localRows (f,v) := incident_iff.mpr ⟨hr,support_mem.mpr ⟨(v,!b),pivot,rfl⟩⟩
    have nd := row_names_nd (linear.1 r hr)
    have absent : (v,b) ∉ r := by simpa using not_both (b := !b) nd pivot
    have tail : erase v r ∈ phase (f,v) b := by
      rw [keep_and_erase]
      exact List.mem_map_of_mem (List.mem_filter.mpr ⟨inc,decide_eq_true absent⟩)
    exact List.length_pos_of_mem tail
  exact ⟨⟨⟨0,populated false⟩,⟨0,populated true⟩⟩⟩

theorem linear_pick_none {f : CNF Nat} (linear : HornPair.LinearThree f) (nd : f.Nodup)
    (both : PureSweep.BothSigns f) : pick f = none := by
  apply List.findSome?_eq_none_iff.mpr
  intro v live
  exact tryPivot_refuses (of_linear linear nd v) (both_sides linear both (CNF.mem_distinctVars.mp live))

end CanonicalResidual.SemanticPivotFactor.DisjointPhases
