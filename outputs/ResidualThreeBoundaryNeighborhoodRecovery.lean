import ResidualThreeBoundaryNeutralPaddingNative
import ResidualNeighborhoodFreeBatchNative

namespace CanonicalResidual.TwoTerminal.ThreeBoundaryPadding

open Cslib.Logic.PL
open DistinctSupports (support support_mem)
open OneTerminalBatch (Free)

set_option maxHeartbeats 1000000

private theorem private_row {cap : Nat} {f : CNF Nat} {t : Tag} (used : t ∈ tags cap f)
    {k : Nat} (hk : k < 9) (hp : ¬ exposed k) {r : Row} (hr : r ∈ pad cap f)
    {b : Bool} (hit : (place t k,b) ∈ r) : r ∈ gadget t := by
  rcases List.mem_append.mp hr with base | added
  · obtain ⟨q,_,rfl⟩ := List.mem_map.mp base
    obtain ⟨l,_,eq⟩ := List.mem_map.mp hit
    have same : source l.1 = place t k := congrArg Prod.fst eq
    have out := private_residue (tag_legal used) hp
    rw [← same,source_residue] at out
    omega
  · obtain ⟨s,hs,inside⟩ := List.mem_flatMap.mp added
    have eq := private_owner (tag_legal hs) (tag_legal used) hk hp
      (row_scope inside (support_mem.mpr ⟨(place t k,b),hit,rfl⟩))
    exact eq ▸ inside

theorem footprint_exact {cap : Nat} {f : CNF Nat} {t : Tag} (used : t ∈ tags cap f)
    {k : Nat} (hk : k < 9) (hp : ¬ exposed k) :
    (NeighborhoodBatch.footprint (pad cap f) (place t k)).toFinset = scope t := by
  ext x
  rw [List.mem_toFinset,NeighborhoodBatch.footprint,CNF.mem_distinctVars,CNF.mem_vars]
  constructor
  · rintro ⟨r,hr,b,hx⟩
    obtain ⟨row,hit,hl,atK⟩ := mem_local.mp hr
    have eq : hit.1 = place t k := by simpa using atK
    have hk : (place t k,hit.2) ∈ r := by simpa [← eq] using hl
    exact row_scope (private_row used ‹k < 9› hp row hk) (support_mem.mpr ⟨(x,b),hx,rfl⟩)
  · intro present
    have atK : place t k ∈ scope t := Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr hk,rfl⟩
    obtain ⟨r,hr,⟨b,hb⟩,⟨c,hc⟩⟩ := cooccur used atK present
    exact ⟨r,mem_local.mpr ⟨hr,(place t k,b),hb,by simp⟩,c,hc⟩

private abbrev localNames (cap : Nat) (f : CNF Nat) (t : Tag) : Names :=
  NeighborhoodBatch.footprint (pad cap f) (place t 1)

private abbrev cellZone (cap : Nat) (f : CNF Nat) (t : Tag) : NeighborhoodBatch.Zone :=
  NeighborhoodBatch.region (pad cap f) (localNames cap f t)

private theorem cell_names {cap : Nat} {f : CNF Nat} {t : Tag} (ht : t ∈ tags cap f) :
    (localNames cap f t).toFinset = scope t :=
  footprint_exact ht (by decide) (by decide)

private theorem private_inside {cap : Nat} {f : CNF Nat} {t : Tag} (ht : t ∈ tags cap f)
    {k : Nat} (hk : k < 9) (hp : ¬ exposed k) : place t k ∈ (cellZone cap f t).2 := by
  have hx : place t k ∈ scope t := Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr hk,rfl⟩
  have seen : place t k ∈ localNames cap f t := List.mem_toFinset.mp (by rw [cell_names ht]; exact hx)
  have stays : place t k ∉ NeighborhoodBatch.leaving (pad cap f) (localNames cap f t) := by
    intro leaves
    obtain ⟨r,hr,⟨b,hit⟩,l,hl,no⟩ := NeighborhoodBatch.mem_leaving.mp leaves
    have bound := row_scope (private_row ht hk hp hr hit) (support_mem.mpr ⟨l,hl,rfl⟩)
    apply no
    exact List.mem_toFinset.mp (by rw [cell_names ht]; exact bound)
  simp [NeighborhoodBatch.region,seen,stays]

private theorem closes_to_cell {cap : Nat} {f : CNF Nat} {t : Tag} (ht : t ∈ tags cap f)
    (shape : HornPair.LinearThree f) :
    localRows (pad cap f) (cellZone cap f t).2 ⊆ gadget t := by
  intro r used
  have hr := (mem_local.mp used).1
  have fits : support r ⊆ scope t := by
    intro x hx
    obtain ⟨l,hl,rfl⟩ := support_mem.mp hx
    have hit := NeighborhoodBatch.region_closed (pad cap f) (localNames cap f t) r used l hl
    have mem : l.1 ∈ localNames cap f t := hit.elim (fun h => (List.mem_filter.mp h).1)
      (fun h => (List.mem_filter.mp h).1)
    simpa only [cell_names ht] using List.mem_toFinset.mpr mem
  have geom := ((pad_linear cap shape).1 r hr).2
  have eq : support r ∩ scope t = support r := Finset.inter_eq_left.mpr fits
  rcases List.mem_append.mp hr with old | new
  · have clash := body_overlap (tag_legal ht) old
    rw [eq] at clash
    omega
  · obtain ⟨s,hs,grow⟩ := List.mem_flatMap.mp new
    by_cases same : s = t
    · exact same ▸ grow
    · have card := Finset.card_le_card (Finset.inter_subset_inter_right (row_scope grow) :
        support r ∩ scope t ⊆ scope s ∩ scope t)
      rw [eq] at card
      have capOne := scope_overlap (tag_legal hs) (tag_legal ht) same
      omega

private theorem cell_sizes {cap : Nat} {f : CNF Nat} {t : Tag} (ht : t ∈ tags cap f) :
    (cellZone cap f t).1.length ≤ 3 ∧ (cellZone cap f t).2.length ≤ 9 := by
  have unique : (localNames cap f t).Nodup := CNF.nodup_distinctVars _
  have insideSubset : (cellZone cap f t).2.toFinset ⊆ scope t := by
    intro x hx
    rw [← cell_names ht]
    exact List.mem_toFinset.mpr ((List.mem_filter.mp (List.mem_toFinset.mp hx)).1)
  have borderSubset : (cellZone cap f t).1.toFinset ⊆ ports t := by
    intro x hx
    have onList := List.mem_toFinset.mp hx
    have within : x ∈ scope t := by
      rw [← cell_names ht]
      exact List.mem_toFinset.mpr ((List.mem_filter.mp onList).1)
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp within
    by_cases root : exposed k
    · exact exposed_port root
    · exact (NeighborhoodBatch.region_disjoint _ _ _ onList (private_inside ht (Finset.mem_range.mp hk) root)).elim
  have portsBound : (ports t).card ≤ 3 := by
    have h : ∀ j : Fin 3, (slots j.val).card ≤ 3 := by decide +kernel
    exact Finset.card_image_le.trans (h ⟨t.2,tag_legal ht⟩)
  have scopeBound : (scope t).card ≤ 9 := Finset.card_image_le.trans (by simp)
  have a := (Finset.card_le_card borderSubset).trans portsBound
  have b := (Finset.card_le_card insideSubset).trans scopeBound
  have ndBorder : (cellZone cap f t).1.Nodup := unique.filter _
  have ndInside : (cellZone cap f t).2.Nodup := unique.filter _
  rw [List.toFinset_card_of_nodup ndBorder] at a
  rw [List.toFinset_card_of_nodup ndInside] at b
  exact ⟨a,b⟩

private theorem cell_free {cap : Nat} {f : CNF Nat} {t : Tag} (ht : t ∈ tags cap f)
    (shape : HornPair.LinearThree f) : Free (pad cap f) (cellZone cap f t).2 := by
  intro a
  let b (v : Nat) :=
    if v ∈ (cellZone cap f t).2 ∧ v ∉ ports t then (v == place t 1) || (v == place t 6) else a v
  refine ⟨b,fun v hv => by simp [b,hv],?_⟩
  have model : (gadget t).eval b = true := by
    rw [gadget,CNF.eval_relabel]
    let cellModel (k : Nat) := if k = 0 then a (place t 0) else if k = 2 then a (place t 2) else
      if k = 8 then a (place t 8) else (k == 1) || (k == 6)
    have good : ThreeBoundaryNeutral.table.eval cellModel = true := ThreeBoundaryNeutral.three_extends _ _ _
    apply (CNF.eval_congr (τ := cellModel) ?_).trans good
    intro k hk
    have bound : k < 9 := by
      obtain ⟨r,hr,bit,hb⟩ := CNF.mem_vars.mp hk
      exact ThreeBoundaryNeutral.range hr hb
    by_cases root : exposed k
    · have hx := exposed_port (t := t) root
      rcases root with rfl | rfl | rfl <;> simp [Function.comp_apply,b,cellModel,hx]
    · have hx : place t k ∉ ports t := by
        intro onPort
        have a := private_residue (tag_legal ht) root
        have b := ports_residue (tag_legal ht) onPort
        omega
      have inside := private_inside ht bound root
      have h : k ≠ 0 ∧ k ≠ 2 ∧ k ≠ 8 := by simpa [exposed] using root
      have mark (j : Nat) : (place t k == place t j) = (k == j) := by
        apply Bool.eq_iff_iff.mpr
        simp only [beq_iff_eq,(place_inj (tag_legal ht)).eq_iff]
      simp [Function.comp_apply,b,cellModel,inside,hx,h.1,h.2.1,h.2.2,mark]
  exact (CNF.eval_eq_true_iff ..).mpr (fun r hr => (CNF.eval_eq_true_iff ..).mp model r (closes_to_cell ht shape hr))

theorem cell_selected {cap : Nat} {f : CNF Nat} {t : Tag} (ht : t ∈ tags cap f)
    (shape : HornPair.LinearThree f) :
    cellZone cap f t ∈ NeighborhoodBatch.selected 3 9 (pad cap f) := by
  have one : place t 1 ∈ scope t := Finset.mem_image.mpr ⟨1,by decide,rfl⟩
  have active := scope_active ht one
  have unique : (localNames cap f t).Nodup := CNF.nodup_distinctVars _
  exact List.mem_filter.mpr ⟨List.mem_dedup.mpr (List.mem_map.mpr ⟨place t 1,active,rfl⟩),
    NeighborhoodBatch.check_of_free (NeighborhoodBatch.region_closed _ _) (cell_sizes ht).1 (cell_sizes ht).2
      (NeighborhoodBatch.border_nodup _ unique) (NeighborhoodBatch.region_disjoint _ _) (cell_free ht shape)⟩

theorem erases_gadget {cap : Nat} {f : CNF Nat} {t : Tag} (ht : t ∈ tags cap f)
    (shape : HornPair.LinearThree f) (r : Row) (hr : r ∈ gadget t) :
    touches (((NeighborhoodBatch.selected 3 9 (pad cap f)).map Prod.snd).flatten) r = true := by
  have localCheck : ThreeBoundaryNeutral.table.all (fun row => row.any (fun l => decide (¬ exposed l.1))) = true := by
    decide +kernel
  obtain ⟨row,used,rfl⟩ := List.mem_map.mp hr
  obtain ⟨l,hl,privateName⟩ := List.any_eq_true.mp (List.all_eq_true.mp localCheck row used)
  have inside := private_inside ht (ThreeBoundaryNeutral.range used hl) (of_decide_eq_true privateName)
  have touchesZone : place t l.1 ∈ (((NeighborhoodBatch.selected 3 9 (pad cap f)).map Prod.snd).flatten) :=
    List.mem_flatten.mpr ⟨_,List.mem_map_of_mem (cell_selected ht shape),inside⟩
  exact (touches_iff ..).mpr ⟨(place t l.1,l.2),List.mem_map_of_mem (f := Prod.map (place t) id) hl,touchesZone⟩

theorem recovered_sublist (cap : Nat) {f : CNF Nat} (shape : HornPair.LinearThree f) :
    (NeighborhoodBatch.run 3 9 (pad cap f)).Sublist (f.relabel source) := by
  unfold NeighborhoodBatch.run
  let erased := ((NeighborhoodBatch.selected 3 9 (pad cap f)).map Prod.snd).flatten
  change ((f.relabel source ++ (tags cap f).flatMap gadget).filter (fun r => !touches erased r)).Sublist _
  rw [List.filter_append]
  have gone : ((tags cap f).flatMap gadget).filter (fun r => !touches erased r) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    obtain ⟨t,ht,row⟩ := List.mem_flatMap.mp hr
    rw [erases_gadget ht shape r row]
    decide
  rw [gone,List.append_nil]
  exact List.filter_sublist

theorem removed_rows_at_least (cap : Nat) {f : CNF Nat} (shape : HornPair.LinearThree f) :
    (NeighborhoodBatch.run 3 9 (pad cap f)).length + 36*(f.numVars+(cap+3)) ≤ (pad cap f).length := by
  have blocks : (tags cap f).length = 3*(f.numVars+(cap+3)) := by
    have count : (tags cap f).length = (connectors cap f).length*3 := by
      simp [tags,List.length_flatMap,List.map_const']
    rw [count]
    simp [connectors,CNF.length_distinctVars,Nat.mul_comm]
  have rows (t : Tag) : (gadget t).length = 12 := by simp [gadget,CNF.relabel]; rfl
  have size : (pad cap f).length = f.length + 36*(f.numVars+(cap+3)) := by
    simp [pad,CNF.relabel,List.length_flatMap,rows,List.map_const',blocks]
    omega
  have short := (recovered_sublist cap shape).length_le
  rw [size]
  apply Nat.add_le_add_right
  simpa [CNF.relabel] using short

theorem same_capacity_comparison {f : CNF Nat} (shape : HornPair.LinearThree f) :
    FreeBatch.run 9 (pad 9 f) = pad 9 f ∧
    (NeighborhoodBatch.run 3 9 (pad 9 f)).Sublist (f.relabel source) ∧
    ((NeighborhoodBatch.run 3 9 (pad 9 f)).Satisfiable ↔ f.Satisfiable) :=
  ⟨two_boundary_fixed 9 f,recovered_sublist 9 shape,(NeighborhoodBatch.run_sat 3 9 _).trans (pad_sat 9 _)⟩

end CanonicalResidual.TwoTerminal.ThreeBoundaryPadding
