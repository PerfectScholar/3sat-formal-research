import ResidualFanoOverlapEqualPairControls

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Phase.EqualPair.Recovery

open Cslib.Logic.PL
open CanonicalResidual.ProjectionWidth
open EqualPair.Controls (siteAt outside source)

set_option maxHeartbeats 1750000

def rows (n : Nat) : Rows := (Controls.sites n).flatMap rowsAt

private theorem packetBank_encode (ss : List Site) :
    Overlap.packetBank ss = encodeRows (ss.flatMap rowsAt) := by
  unfold Overlap.packetBank Projection.packet encodeRows
  exact List.flatMap_assoc.symm

theorem recover_encoded (base : CNF Nat) (data : Rows)
    (binary : ∀ r ∈ base,r.length ≤ 2) (wide : ∀ r ∈ data,r.length = 3) :
    GlobalCut.recover (base ++ encodeRows data) = data := by
  let f := base ++ encodeRows data
  have noOuter : base.filter (GlobalCut.usable f) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r found
    obtain ⟨used,passes⟩ := List.mem_filter.mp found
    have count : r.length = 3 := of_decide_eq_true ((Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp passes).1).1)
    have small := binary r used
    omega
  have payload (r : List Nat) (used : r ∈ data) :
      ((signs r).filter (GlobalCut.usable f)).map (List.map Prod.fst) = [r] := by
    let positive : Clause Nat := r.map (·,true)
    let negative : Clause Nat := r.map (·,false)
    have width : r.length = 3 := wide r used
    have negMem : negative ∈ f :=
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨r,used,by simp [signs,negative]⟩)
    have reverse : GlobalCut.opposite positive = negative := by
      simp [positive,negative,GlobalCut.opposite,List.map_map,Function.comp_def,Unate.flip]
    have permitted : GlobalCut.usable f positive = true := by
      unfold GlobalCut.usable
      rw [reverse,AffineCertificate.covers_of_mem negMem]
      simp [positive,width,List.all_map,Function.comp_def]
    have rejected : GlobalCut.usable f negative = false := by
      obtain ⟨a,b,c,rfl⟩ := List.length_eq_three.mp width
      simp [GlobalCut.usable,negative]
    change ([positive,negative].filter (GlobalCut.usable f)).map (List.map Prod.fst) = [r]
    simp [permitted,rejected,positive,List.map_map,Function.comp_def]
  change ((base ++ encodeRows data).filter (GlobalCut.usable f)).map (List.map Prod.fst) = data
  rw [List.filter_append,noOuter,List.nil_append,encodeRows,List.filter_flatMap,List.map_flatMap]
  have idRows : data.flatMap (fun r => [r]) = data := by simp
  refine (List.flatMap_congr ?_).trans idRows
  intro r used
  exact payload r used

private theorem site_row_width (s : Site) : ∀ r ∈ rowsAt s,r.length = 3 := by
  rw [Projection.ordered_rows]
  intro r found
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp found
  rfl

theorem bank_row_width (n : Nat) : ∀ r ∈ rows n,r.length = 3 := by
  intro r hr
  obtain ⟨s,_,mem⟩ := List.mem_flatMap.mp hr
  exact site_row_width s r mem

private theorem link_width {a b : Nat} {r : Clause Nat} (used : r ∈ Overlap.link a b) : r.length ≤ 2 := by
  let p : Located := (((0,0,0),0,b,b,b),a)
  have tied : r ∈ tie p := List.mem_append_left _ used
  exact tie_width tied

theorem outside_width {n : Nat} {extra : CNF Nat} (binary : LocalBinary.Binary extra) :
    LocalBinary.Binary (outside n extra) := by
  intro r seen
  rcases List.mem_append.mp seen with old | link
  · exact binary _ old
  · obtain ⟨i,_,used⟩ := List.mem_flatMap.mp link
    exact link_width (a := 8*i+1) (b := 8*i+2) used

theorem recover_source {n : Nat} {extra : CNF Nat} (binary : LocalBinary.Binary extra) :
    GlobalCut.recover (source n extra) = rows n := by
  rw [source,packetBank_encode]
  exact recover_encoded _ _ (outside_width binary) (bank_row_width n)

def lift (i k : Nat) : Nat := if k = 0 then 0 else 8*i+k
def lower (i k : Nat) : Nat := if k = 0 then 0 else k-8*i

def slot (i v : Nat) : Prop := v = 0 ∨ 8*i < v ∧ v ≤ 8*i+6

def mapSite (f : Nat → Nat) (s : Site) : Site :=
  ((f s.1.1,f s.1.2.1,f s.1.2.2),f s.2.1,f s.2.2.1,f s.2.2.2.1,f s.2.2.2.2)

def mapEntry (f : Nat → Nat) (e : Entry) : Entry := ((f e.1.1,f e.1.2),f e.2)

theorem lower_lift (i k : Nat) : lower i (lift i k) = k := by
  unfold lower lift
  by_cases zero : k = 0
  · simp [zero]
  · rw [ite_eq_right zero,ite_eq_right (show 8*i+k ≠ 0 by omega)]
    omega

theorem lift_lower {i k : Nat} (live : slot i k) : lift i (lower i k) = k := by
  rcases live with rfl | ⟨low,high⟩
  · simp [lift,lower]
  · unfold lift lower
    rw [ite_eq_right (show k ≠ 0 by omega),ite_eq_right (show k-8*i ≠ 0 by omega)]
    omega

theorem lower_lt {i x y : Nat} (first : slot i x) (second : slot i y) (less : x < y) :
    lower i x < lower i y := by
  rcases first with rfl | ⟨low,high⟩
  · rcases second with rfl | ⟨ly,hy⟩
    · omega
    · unfold lower
      rw [ite_eq_left (show (0 : Nat) = 0 from rfl),ite_eq_right (show y ≠ 0 by omega)]
      omega
  · rcases second with rfl | ⟨ly,hy⟩
    · omega
    · unfold lower
      rw [ite_eq_right (show x ≠ 0 by omega),ite_eq_right (show y ≠ 0 by omega)]
      omega

theorem slot_unique {i j v : Nat} (one : slot i v) (two : slot j v) (nonzero : v ≠ 0) : i = j := by
  have ⟨fromI,toI⟩ := one.resolve_left nonzero
  have ⟨fromJ,toJ⟩ := two.resolve_left nonzero
  omega

theorem slot_lift (i k : Nat) (small : k ≤ 6) : slot i (lift i k) := by
  unfold slot lift
  by_cases zero : k = 0
  · simp [zero]
  · rw [ite_eq_right zero]
    exact Or.inr ⟨by omega,by omega⟩

theorem site_renaming (i : Nat) : siteAt i = mapSite (lift i) (siteAt 0) := by
  simp [siteAt,mapSite,lift]

theorem row_renaming (f : Nat → Nat) (s : Site) :
    rowsAt (mapSite f s) = (rowsAt s).map (List.map f) := by
  obtain ⟨⟨a,b,c⟩,d,u,v,w⟩ := s
  simp [Projection.ordered_rows,Projection.triangles,mapSite,Projection.row]

private theorem emit_renaming (f : Nat → Nat) (r : List Nat) :
    emit (r.map f) = (emit r).map (mapEntry f) := by
  rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,rest⟩⟩⟩⟩ <;> rfl

private theorem index_renaming (f : Nat → Nat) (rs : Rows) :
    index (rs.map (List.map f)) = (index rs).map (mapEntry f) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [index,List.map_cons,List.flatMap_cons,List.map_append] at ih ⊢
    rw [emit_renaming,ih]

theorem index_block_renaming (i : Nat) :
    index (rowsAt (siteAt i)) = (index (rowsAt (siteAt 0))).map (mapEntry (lift i)) := by
  rw [site_renaming i,row_renaming,index_renaming]

theorem requirements_renaming (f : Nat → Nat) (s : Site) :
    requirements (mapSite f s) = (requirements s).map (mapEntry f) := by
  rfl

private theorem base_entries :
    ∀ e ∈ index (rowsAt (siteAt 0)), e.1.1 ≤ 6 ∧ e.1.2 ≤ 6 ∧ e.2 ≤ 6 := by decide +kernel

theorem entry_slots {i : Nat} {e : Entry} (inBlock : e ∈ index (rowsAt (siteAt i))) :
    slot i e.1.1 ∧ slot i e.1.2 ∧ slot i e.2 := by
  rw [index_block_renaming] at inBlock
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp inBlock
  obtain ⟨x,y,z⟩ := base_entries w hw
  exact ⟨slot_lift i _ x,slot_lift i _ y,slot_lift i _ z⟩

theorem lower_entry (i : Nat) {e : Entry} (inBlock : e ∈ index (rowsAt (siteAt i))) :
    mapEntry (lower i) e ∈ index (rowsAt (siteAt 0)) := by
  rw [index_block_renaming] at inBlock
  obtain ⟨⟨⟨a,b⟩,c⟩,used,rfl⟩ := List.mem_map.mp inBlock
  simpa only [mapEntry,lower_lift] using used

theorem recover_index_mem {n : Nat} {extra : CNF Nat} (binary : LocalBinary.Binary extra)
    {e : Entry} : e ∈ index (GlobalCut.recover (source n extra)) ↔
      ∃ i < n,e ∈ index (rowsAt (siteAt i)) := by
  rw [recover_source binary]
  unfold rows Controls.sites index
  simp only [List.flatMap_map,List.flatMap_assoc,List.mem_flatMap,List.mem_range]

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Phase.EqualPair.Recovery
