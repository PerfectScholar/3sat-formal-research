import ResidualTwoBoundaryNeutralGeometry
import ResidualTwoTerminalFreeBatch

/-! Two-boundary discoveries remove all neutral blocks from the connected reduction image. -/
namespace CanonicalResidual.OneTerminalBatch.TwoBoundaryPadding

open Cslib.Logic.PL
open CanonicalResidual.FourLiteralCollapse
open TwoTerminal (Allowed Closed Names localRows outsideRows touches)
open DistinctSupports (support_mem)

set_option maxHeartbeats 1200000

private def indices : List Nat := [1,2,3,4,5,6,8]

def interior (t : Tag) : Names := indices.map (place t)

private theorem mem_indices {k : Nat} : k ∈ indices ↔ k < 9 ∧ k ≠ 0 ∧ k ≠ 7 := by
  simp only [indices,List.mem_cons,List.not_mem_nil,or_false]
  omega

theorem interior_mem {t : Tag} {v : Nat} : v ∈ interior t ↔ ∃ k ∈ indices,place t k = v :=
  List.mem_map

private theorem private_subset {t : Tag} : interior t ⊆ (scope t).toList := by
  intro v hv
  obtain ⟨k,hk,rfl⟩ := interior_mem.mp hv
  exact Finset.mem_toList.mpr (Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr (mem_indices.mp hk).1,rfl⟩)

private theorem interior_avoids {t : Tag} (legal : Legal t) : (ends t).1 ∉ interior t ∧ (ends t).2 ∉ interior t := by
  constructor
  · intro h
    obtain ⟨k,hk,eq⟩ := interior_mem.mp h
    exact (mem_indices.mp hk).2.1 (place_inj legal (eq.trans (show (ends t).1 = place t 0 by simp [place])))
  · intro h
    obtain ⟨k,hk,eq⟩ := interior_mem.mp h
    exact (mem_indices.mp hk).2.2 (place_inj legal (eq.trans (show (ends t).2 = place t 7 by simp [place])))

private theorem touches_gadget {cap : Nat} {f : CNF Nat} {t : Tag} {seen : Names}
    (inside : seen ⊆ interior t) : localRows (pad cap f) seen ⊆ gadget t := by
  intro r hr
  obtain ⟨used,l,hl,there⟩ := TwoTerminal.mem_local.mp hr
  obtain ⟨k,hk,eq⟩ := interior_mem.mp (inside there)
  obtain ⟨small,free0,free7⟩ := mem_indices.mp hk
  rcases List.mem_append.mp used with body | blocks
  · obtain ⟨old,_,rfl⟩ := List.mem_map.mp body
    obtain ⟨p,hp,placed⟩ := List.mem_map.mp hl
    have clash : place t k = source p.1 := eq.trans (congrArg Prod.fst placed).symm
    have modSource : source p.1 % 16 = 1 := by unfold source; omega
    have modPrivate := private_residue (t := t) free0 free7
    rw [clash] at modPrivate
    omega
  · obtain ⟨s,hs,row⟩ := List.mem_flatMap.mp blocks
    have insideS := row_scope row (support_mem.mpr ⟨l,hl,rfl⟩)
    have owner := private_owner (tag_legal hs) small free0 free7 (eq.symm ▸ insideS)
    exact owner ▸ row

private theorem whole_closed (cap : Nat) (f : CNF Nat) (t : Tag) :
    Closed (pad cap f) (ends t) (interior t) := by
  intro r hr l hl
  have inside := touches_gadget (t := t) (fun _ h => h) hr
  obtain ⟨k,hk,eq⟩ := Finset.mem_image.mp (row_scope inside (support_mem.mpr ⟨l,hl,rfl⟩))
  by_cases zero : k = 0
  · exact .inr (.inl (by simpa [zero,place] using eq.symm))
  by_cases seven : k = 7
  · exact .inr (.inr (by simpa [seven,place] using eq.symm))
  exact .inl (interior_mem.mpr ⟨k,mem_indices.mpr ⟨Finset.mem_range.mp hk,zero,seven⟩,eq⟩)

private theorem whole_allowed {cap : Nat} {f : CNF Nat} {t : Tag} (ht : t ∈ tags cap f) :
    Allowed (pad cap f) 7 (ends t) (interior t) := by
  have legal := tag_legal ht
  obtain ⟨awayL,awayR⟩ := interior_avoids legal
  have subset : interior t ⊆ (pad cap f).distinctVars :=
    fun _ h => scope_active ht (Finset.mem_toList.mp (private_subset h))
  exact ⟨ends_ne legal,awayL,awayR,by simp [interior,indices],subset,by simp [interior,indices],whole_closed cap f t⟩

private def patch (t : Tag) (a : Nat → Bool) (v : Nat) : Bool :=
  if v ∈ ports t then a v else (v % 16 == 8) || (v % 16 == 12)

private theorem patch_eval {t : Tag} (legal : Legal t) (a : Nat → Bool) : (gadget t).eval (patch t a) = true := by
  rw [gadget,CNF.eval_relabel]
  let witness (k : Nat) := if k = 0 then a (ends t).1 else if k = 7 then a (ends t).2 else k == 4 || k == 8
  have yes : BalancedTable.table.eval witness = true := TwoBoundaryNeutral.pair_extends _ _
  have agree (k : Nat) (used : k ∈ BalancedTable.table.vars) : (patch t a ∘ place t) k = witness k := by
    obtain ⟨r,hr,b,seen⟩ := CNF.mem_vars.mp used
    have within := BalancedTable.range hr seen
    by_cases zero : k = 0
    · simp [witness,place,patch,ports,zero]
    by_cases seven : k = 7
    · simp [witness,place,patch,ports,seven]
    have free : place t k ∉ ports t := by
      simp only [ports,Finset.mem_insert,Finset.mem_singleton]
      rintro (left | right)
      · exact zero (place_inj legal (left.trans (show (ends t).1 = place t 0 by simp [place])))
      · exact seven (place_inj legal (right.trans (show (ends t).2 = place t 7 by simp [place])))
    have slot : place t k % 16 = k+4 := by simp [place,zero,seven,within]; omega
    simp [witness,patch,free,slot,zero,seven]
  exact (CNF.eval_congr agree).trans yes

private theorem free_inside {cap : Nat} {f : CNF Nat} {t : Tag} (ht : t ∈ tags cap f) {seen : Names}
    (subset : seen ⊆ interior t) (closed : Closed (pad cap f) (ends t) seen) : OneTerminalBatch.Free (pad cap f) seen := by
  intro a
  let b (v : Nat) := if v ∈ seen then patch t a v else a v
  refine ⟨b,fun v off => by simp [b,off],?_⟩
  have matchAt (v : Nat) (used : v ∈ (localRows (pad cap f) seen).vars) : b v = patch t a v := by
    obtain ⟨r,hr,bit,lit⟩ := CNF.mem_vars.mp used
    rcases closed r hr (v,bit) lit with on | atL | atR
    · simp [b,on]
    · change v = (ends t).1 at atL
      subst v
      simp [b,patch,ports]
    · change v = (ends t).2 at atR
      subst v
      simp [b,patch,ports]
  apply (CNF.eval_congr matchAt).trans
  exact (CNF.eval_eq_true_iff ..).mpr fun r hr => (CNF.eval_eq_true_iff ..).mp (patch_eval (tag_legal ht) a) r
    (touches_gadget subset hr)

theorem region_found {cap : Nat} {f : CNF Nat} {t : Tag} (ht : t ∈ tags cap f) {x : Nat}
    (hx : x ∈ interior t) : x ∈ ((TwoTerminal.FreeBatch.selected 7 (pad cap f)).map Prod.snd).flatten := by
  let found := TwoTerminal.flood 7 (pad cap f) (ends t) x
  let q : TwoTerminal.Region := (ends t,found)
  have left := scope_active ht (ports_subset t (show (ends t).1 ∈ ports t by simp [ports]))
  have right := scope_active ht (ports_subset t (show (ends t).2 ∈ ports t by simp [ports]))
  have allowed := whole_allowed ht
  obtain ⟨listed,valid,subset⟩ := TwoTerminal.candidate_of_allowed left right allowed hx
  have start : x ∈ found := (TwoTerminal.flood_spec (k := 7) (allowed.2.2.2.2.1 hx)
    ⟨fun eq => allowed.2.1 (eq ▸ hx),fun eq => allowed.2.2.1 (eq ▸ hx)⟩).1
  have accepted : q ∈ TwoTerminal.FreeBatch.selected 7 (pad cap f) := List.mem_filter.mpr
    ⟨List.mem_dedup.mpr listed,TwoTerminal.FreeBatch.check_of_free valid (free_inside ht subset valid.2.2.2.2.2.2)⟩
  exact List.mem_flatten.mpr ⟨found,List.mem_map_of_mem accepted,start⟩

theorem two_boundary_removes {cap : Nat} (f : CNF Nat) :
    (TwoTerminal.FreeBatch.run 7 (pad cap f)).Sublist (f.relabel source) := by
  let erased := ((TwoTerminal.FreeBatch.selected 7 (pad cap f)).map Prod.snd).flatten
  have extras : ((tags cap f).flatMap gadget).filter (fun r => !touches erased r) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r used
    obtain ⟨t,ht,inBlock⟩ := List.mem_flatMap.mp used
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp inBlock
    have localName : ∃ l ∈ q,l.1 ∈ indices := by
      have every : BalancedTable.table.all (fun r => r.any (fun l => indices.contains l.1)) = true := by
        decide +kernel
      obtain ⟨l,hl,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp every q hq)
      exact ⟨l,hl,List.contains_iff_mem.mp h⟩
    obtain ⟨l,hl,hk⟩ := localName
    have seen := region_found ht (interior_mem.mpr ⟨l.1,hk,rfl⟩)
    have hit := (TwoTerminal.touches_iff erased (q.relabel (place t))).mpr
      ⟨(place t l.1,l.2),List.mem_map_of_mem (f := Prod.map (place t) id) hl,seen⟩
    simp [hit]
  change (outsideRows (f.relabel source ++ (tags cap f).flatMap gadget) erased).Sublist (f.relabel source)
  rw [outsideRows,List.filter_append,extras,List.append_nil]
  exact List.filter_sublist

theorem pad_count (cap : Nat) (f : CNF Nat) : (pad cap f).length = f.length + 12*(1+2*(f.numVars+(cap+2))) := by
  have n : (spokes cap f).length = f.numVars+(cap+2) := by simp [spokes,CNF.length_distinctVars]
  have labels : (tags cap f).length = 1+2*(f.numVars+(cap+2)) := by
    simp [tags,List.length_flatMap,List.map_const',n,Nat.mul_comm,Nat.add_comm]
  have width (t : Tag) : (gadget t).length = 12 := by simp [gadget,CNF.relabel,BalancedTable.table]
  simp [pad,CNF.relabel,List.length_flatMap,List.map_const',width,labels,Nat.mul_comm]

theorem removed_count {cap : Nat} (f : CNF Nat) :
    (TwoTerminal.FreeBatch.run 7 (pad cap f)).length + 12*(1+2*(f.numVars+(cap+2))) ≤ (pad cap f).length := by
  rw [pad_count]
  simpa [CNF.relabel] using Nat.add_le_add_right (two_boundary_removes (cap := cap) f).length_le
    (12*(1+2*(f.numVars+(cap+2))))

theorem same_capacity_comparison (f : CNF Nat) :
    OneTerminalBatch.run 7 (pad 7 f) = pad 7 f ∧
      (TwoTerminal.FreeBatch.run 7 (pad 7 f)).Sublist (f.relabel source) :=
  ⟨one_boundary_fixed 7 f,two_boundary_removes f⟩

end CanonicalResidual.OneTerminalBatch.TwoBoundaryPadding
