import ResidualPhaseChoiceHellyProductDistinctQuery

namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.Barrier.DistinctEntry

open Cslib.Logic.PL Cslib.Complexity
open ChoicePair (Choice)
open BinaryAffine (Lit)
open Anchored (Data supports)
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.SelectorConflicts (legalize legalize_exact legalize_valid)

set_option maxHeartbeats 900000
set_option maxRecDepth 5000

private theorem Expansion.signature_subset {src dst : Data} (h : Expansion src dst)
    {w v : Lit} (hw : w ∈ src.1.2.1) (hv : v ∈ src.1.2.1) {i j : Nat} (hi : i < 3) (hj : j < 3) :
    MaximalSupports.signature dst (aliasValue w i) ⊆ MaximalSupports.signature dst (aliasValue v j) ↔
      MaximalSupports.signature src w ⊆ MaximalSupports.signature src v := by
  constructor
  · intro inc a ha
    obtain ⟨live,yes⟩ := MaximalSupports.mem_signature.mp ha
    have found := (h.pool _).mpr ⟨a,live,0,by decide,rfl⟩
    have support := (h.permits w hw a live i hi 0 (by decide)).trans yes
    have larger := (MaximalSupports.mem_signature.mp (inc (MaximalSupports.mem_signature.mpr ⟨found,support⟩))).2
    exact MaximalSupports.mem_signature.mpr ⟨live,(h.permits v hv a live j hj 0 (by decide)).symm.trans larger⟩
  · intro inc x hx
    obtain ⟨found,yes⟩ := MaximalSupports.mem_signature.mp hx
    obtain ⟨a,live,k,hk,rfl⟩ := (h.pool x).mp found
    have support := (h.permits w hw a live i hi k hk).symm.trans yes
    have larger := (MaximalSupports.mem_signature.mp (inc (MaximalSupports.mem_signature.mpr ⟨live,support⟩))).2
    exact MaximalSupports.mem_signature.mpr ⟨found,(h.permits v hv a live j hj k hk).trans larger⟩

private theorem retained_incomparable {d : Data} {w v : Lit} (hw : w ∈ MaximalSupports.retained d)
    (hv : v ∈ MaximalSupports.retained d) (sub : MaximalSupports.signature d w ⊆ MaximalSupports.signature d v) : w = v := by
  by_contra different
  let survivors := (MaximalSupports.retained d).filter (· != w)
  have uses : survivors ⊆ d.1.2.1 := fun _ seen => MaximalSupports.retained_subset d (List.mem_filter.mp seen).1
  have covers (u : Lit) (hu : u ∈ d.1.2.1) : ∃ t ∈ survivors, MaximalSupports.signature d u ⊆ MaximalSupports.signature d t := by
    obtain ⟨t,ht,inc⟩ := MaximalSupports.some_retained_extends hu
    by_cases eq : t = w
    · subst t
      exact ⟨v,List.mem_filter.mpr ⟨hv,bne_iff_ne.mpr (Ne.symm different)⟩,List.Subset.trans inc sub⟩
    · exact ⟨t,List.mem_filter.mpr ⟨ht,bne_iff_ne.mpr eq⟩,inc⟩
  have impossible := MaximalSupports.retained_minimal d survivors uses covers
  have shorter : survivors.length < (MaximalSupports.retained d).length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨w,hw,by simp⟩
  omega

theorem Expansion.retained_count {src dst : Data} (h : Expansion src dst) :
    (MaximalSupports.retained dst).length = (MaximalSupports.retained src).length := by
  classical
  let outbound : Lit → Lit := fun w => aliasValue w 0
  let inbound : Lit → Lit := fun w => if fact : ∃ v ∈ src.1.2.1, ∃ i < 3, aliasValue v i = w
    then Classical.choose fact else (0,false)
  have found (w : Lit) (hw : w ∈ dst.1.2.1) : inbound w ∈ src.1.2.1 ∧ ∃ i < 3, aliasValue (inbound w) i = w := by
    have hit := (h.menu w).mp hw
    simpa only [inbound,dite_eq_left hit] using Classical.choose_spec hit
  apply le_antisymm
  · have size : ((MaximalSupports.retained src).map outbound).length = (MaximalSupports.retained src).length := List.length_map _
    apply (MaximalSupports.retained_minimal dst ((MaximalSupports.retained src).map outbound) ?_ ?_).trans size.le
    · intro x hx
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
      exact (h.menu _).mpr ⟨w,MaximalSupports.retained_subset src hw,0,by decide,rfl⟩
    · intro x hx
      obtain ⟨w,hw,i,hi,rfl⟩ := (h.menu x).mp hx
      obtain ⟨v,hv,inc⟩ := MaximalSupports.some_retained_extends hw
      exact ⟨outbound v,List.mem_map_of_mem hv,
        (h.signature_subset hw (MaximalSupports.retained_subset src hv) hi (by decide : 0 < 3)).mpr inc⟩
  · have size : ((MaximalSupports.retained dst).map inbound).length = (MaximalSupports.retained dst).length := List.length_map _
    apply (MaximalSupports.retained_minimal src ((MaximalSupports.retained dst).map inbound) ?_ ?_).trans size.le
    · intro w hw
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
      exact (found x (MaximalSupports.retained_subset dst hx)).1
    · intro w hw
      have xLive : aliasValue w 0 ∈ dst.1.2.1 := (h.menu _).mpr ⟨w,hw,0,by decide,rfl⟩
      obtain ⟨y,hy,inc⟩ := MaximalSupports.some_retained_extends xLive
      obtain ⟨hv,j,hj,eq⟩ := found y (MaximalSupports.retained_subset dst hy)
      exact ⟨inbound y,List.mem_map_of_mem hy,(h.signature_subset hw hv (by decide : 0 < 3) hj).mp (eq.symm ▸ inc)⟩

private theorem row_part {d : Data} (shapeD : shape d (tagged d) = true)
    (complete : ∀ a ∈ d.2.2, ∀ b ∈ d.2.2, a.1 ≠ b.1 → coherent d.2.1 a b = true)
    {a b : Choice} (ha : a ∈ d.2.2) (hb : b ∈ d.2.2) : classOf d a = classOf d b ↔ a.1 = b.1 := by
  constructor
  · intro same
    by_contra different
    exact ((shape_spec shapeD ha hb).mp (complete a ha b hb different)).elim
      (fun eq => different (congrArg Prod.fst eq)) (fun ne => ne same)
  · intro id
    by_cases eq : a = b
    · rw [eq]
    · by_contra different
      have coherentPair := (shape_spec shapeD ha hb).mpr (Or.inr different)
      have lit : a.2 = b.2 := by simpa [coherent,id] using coherentPair
      exact eq (Prod.ext id lit)

private theorem chosen_block {d : Data} {a : Choice} (ha : a ∈ d.2.2) :
    block (tagged d) (classOf d a) ∈ cells (tagged d) := by
  apply List.mem_map_of_mem
  apply List.mem_dedup.mpr
  exact List.mem_map_of_mem (tagged_spec.mpr ⟨ha,rfl⟩)

theorem Expansion.overlap_after_compress {src dst : Data} (h : Expansion src dst)
    (source : shape src (tagged src) = true) (destination : shape dst (tagged dst) = true)
    (cSrc : ∀ a ∈ src.2.2, ∀ b ∈ src.2.2, a.1 ≠ b.1 → coherent src.2.1 a b = true)
    (cDst : ∀ a ∈ dst.2.2, ∀ b ∈ dst.2.2, a.1 ≠ b.1 → coherent dst.2.1 a b = true)
    (overlap : disjoint (MaximalSupports.compress src) (cells (tagged src)) = false) :
    disjoint (MaximalSupports.compress dst) (cells (tagged dst)) = false := by
  apply Bool.eq_false_iff.mpr
  intro disjointDst
  have logical : disjoint (MaximalSupports.compress src) (cells (tagged src)) = true := by
    apply List.all_eq_true.mpr
    intro w hw
    apply List.all_eq_true.mpr
    intro v hv
    have wr := List.mem_dedup.mp hw
    have vr := List.mem_dedup.mp hv
    have wo := MaximalSupports.retained_subset src wr
    have vo := MaximalSupports.retained_subset src vr
    by_cases equal : w = v
    · simp [equal]
    have wa := (h.menu (aliasValue w 0)).mpr ⟨w,wo,0,by decide,rfl⟩
    have va := (h.menu (aliasValue v 0)).mpr ⟨v,vo,0,by decide,rfl⟩
    obtain ⟨y,hy,wi⟩ := MaximalSupports.some_retained_extends wa
    obtain ⟨z,hz,vi⟩ := MaximalSupports.some_retained_extends va
    have different : y ≠ z := by
      intro same
      subst z
      obtain ⟨e,he,j,hj,eq⟩ := (h.menu y).mp (MaximalSupports.retained_subset dst hy)
      obtain ⟨r,hr,ei⟩ := MaximalSupports.some_retained_extends he
      have wInc := (h.signature_subset wo he (by decide : 0 < 3) hj).mp (eq.symm ▸ wi)
      have vInc := (h.signature_subset vo he (by decide : 0 < 3) hj).mp (eq.symm ▸ vi)
      exact equal ((retained_incomparable wr hr (fun _ seen => ei (wInc seen))).trans
        (retained_incomparable vr hr (fun _ seen => ei (vInc seen))).symm)
    have dest := List.all_eq_true.mp (List.all_eq_true.mp disjointDst y (List.mem_dedup.mpr hy)) z (List.mem_dedup.mpr hz)
    have cut : separated (MaximalSupports.compress dst) (cells (tagged dst)) y z = true := by
      simpa [different] using dest
    have sep : separated (MaximalSupports.compress src) (cells (tagged src)) w v = true := by
      obtain ⟨cs,csLive,empty⟩ := List.any_eq_true.mp cut
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp csLive
      obtain ⟨⟨_,x⟩,hx,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hk)
      obtain ⟨xl,rfl⟩ := tagged_spec.mp hx
      obtain ⟨a,ha,i,hi,rfl⟩ := (h.pool x).mp xl
      refine List.any_eq_true.mpr ⟨block (tagged src) (classOf src a),chosen_block ha,?_⟩
      apply Bool.eq_true_of_not_eq_false
      intro conflict
      have accept : (block (tagged src) (classOf src a)).any
          (fun b => supports src.1 w b && supports src.1 v b) = true := by
        apply Bool.eq_true_of_not_eq_false
        intro no
        change (!(block (tagged src) (classOf src a)).any (fun b => supports src.1 w b && supports src.1 v b)) = false at conflict
        rw [no] at conflict
        contradiction
      obtain ⟨b,hb,yes⟩ := List.any_eq_true.mp accept
      obtain ⟨bl,same⟩ := block_spec.mp hb
      have row := (row_part source cSrc bl ha).mp same
      have lift : aliasOffer b 0 ∈ dst.2.2 := (h.pool _).mpr ⟨b,bl,0,by decide,rfl⟩
      have part : classOf dst (aliasOffer b 0) = classOf dst (aliasOffer a i) := (row_part destination cDst lift xl).mpr row
      obtain ⟨ow,ov⟩ := Bool.and_eq_true_iff.mp yes
      have ba := (h.permits w wo b bl 0 (by decide) 0 (by decide)).trans ow
      have bb := (h.permits v vo b bl 0 (by decide) 0 (by decide)).trans ov
      have ya := (MaximalSupports.mem_signature.mp (wi (MaximalSupports.mem_signature.mpr ⟨lift,ba⟩))).2
      have zb := (MaximalSupports.mem_signature.mp (vi (MaximalSupports.mem_signature.mpr ⟨lift,bb⟩))).2
      have present : (block (tagged dst) (classOf dst (aliasOffer a i))).any
          (fun x => supports dst.1 y x && supports dst.1 z x) = true := List.any_eq_true.mpr
          ⟨aliasOffer b 0,block_spec.mpr ⟨lift,part⟩,Bool.and_eq_true_iff.mpr ⟨ya,zb⟩⟩
      change (!(block (tagged dst) (classOf dst (aliasOffer a i))).any (fun x => supports dst.1 y x && supports dst.1 z x)) = true at empty
      rw [present] at empty
      contradiction
    simp [sep]
  exact Bool.false_ne_true (overlap.symm.trans logical)

theorem initial_query_shape (f : CNF Nat) : shape (initialQuery f) (tagged (initialQuery f)) = true := by
  apply Controls.shape_of_multipartite (fun a => a.1)
  intro a ha b hb
  by_cases id : a.1 = b.1
  · simp [coherent,id]
    exact ⟨fun lit => Prod.ext id lit,fun eq => congrArg Prod.snd eq⟩
  · simp [id,physical_cross ha hb id]

def reduceDistinct (f : CNF Nat) : Data := MaximalSupports.compress (initialQuery (padded (legalize f)))

theorem reduce_distinct_exact (f : CNF Nat) : ¬ AllCoherent (reduceDistinct f) ↔ f ∈ ThreeSAT :=
  (not_congr (MaximalSupports.compress_all_coherent _)).trans
    ((initial_query_exact _).trans ((padded_satisfiable _).trans (legalize_exact f)))

attribute [local irreducible] initialQuery localQuery MaximalSupports.retained in
theorem reduce_distinct_bounds (f : CNF Nat) : shape (reduceDistinct f) (tagged (reduceDistinct f)) = true ∧
    3 < (reduceDistinct f).1.2.1.length ∧ disjoint (reduceDistinct f) (cells (tagged (reduceDistinct f))) = false := by
  let g := padded (legalize f)
  have source := query_shape g
  have destination := initial_query_shape g
  have h := query_expansion g
  have wide : 3 < (MaximalSupports.retained (initialQuery g)).length := by
    rw [h.retained_count]
    simpa only [reduceWide,MaximalSupports.compress] using (reduce_wide_bounds f).1
  have overlap := h.overlap_after_compress source destination (fun _ ha _ hb => logical_cross ha hb)
    (fun _ hx _ hy => physical_cross hx hy) (reduce_wide_bounds f).2
  exact ⟨destination,wide,overlap⟩

end CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.ProductCoverage.Barrier.DistinctEntry
