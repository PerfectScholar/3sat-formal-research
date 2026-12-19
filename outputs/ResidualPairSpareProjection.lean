import ResidualPairSpare
import ResidualPhaseGrids

/-! The phase read from the spare-pair incidence clears every private tile. -/
namespace CanonicalResidual.Paired

open Finset Cslib.Logic.PL Phase Phase.Spares GridBarrier

private def spareExtra : Row := {(2,true),(11,true),(3,true),(12,true),(4,true),(13,true)}

private theorem names_extra {v : Nat} (seen : v ∈ Obligation.names spareExtra) : v < 18 := by
  simp [spareExtra,Obligation.names] at seen
  omega

theorem restrict_twice (f : Key) (p q : Row)
    (apart : Disjoint (Obligation.names p) (Obligation.names q)) :
    restrictPlan (restrictPlan f p) q = restrictPlan f (p ∪ q) := by
  have names : Obligation.names (p ∪ q) = Obligation.names p ∪ Obligation.names q := by
    simp [Obligation.names,Finset.image_union]
  have filtered (c : Row) :
      (c.filter (fun l => l.1 ∉ Obligation.names p)).filter (fun l => l.1 ∉ Obligation.names q) =
        c.filter (fun l => l.1 ∉ Obligation.names (p ∪ q)) := by
    ext l
    simp only [Finset.mem_filter,names,Finset.mem_union,not_or]
    exact and_assoc
  have preserves (c : Row) :
      Disjoint (c.filter (fun l => l.1 ∉ Obligation.names p)) q ↔ Disjoint c q := by
    simp only [Finset.disjoint_left,Finset.mem_filter]
    exact ⟨fun h l hc hq => h ⟨hc,fun hp => Finset.disjoint_left.mp apart hp
      (Obligation.mem_names.mpr ⟨l.2,hq⟩)⟩ hq,fun h _ hc => h hc.1⟩
  ext r
  constructor
  · intro hd
    obtain ⟨mid,hm,remaining,rfl⟩ := mem_restrictPlan.mp hd
    obtain ⟨old,ho,first,rfl⟩ := mem_restrictPlan.mp hm
    exact mem_restrictPlan.mpr ⟨old,ho,disjoint_union_right.mpr
      ⟨first,(preserves old).mp remaining⟩,(filtered old).symm⟩
  · intro hd
    obtain ⟨old,ho,valid,rfl⟩ := mem_restrictPlan.mp hd
    obtain ⟨first,last⟩ := disjoint_union_right.mp valid
    exact mem_restrictPlan.mpr ⟨_,mem_restrictPlan.mpr ⟨old,ho,first,rfl⟩,
      (preserves old).mpr last,filtered old⟩

private def post (f : Key) (extra : Row) : Key := restrictPlan (Grids.rest f) extra

private theorem post_exact (f : Key) : restrictPlan (sparePairs f) sparePlan = post f spareExtra := by
  have both : sparePlan = Grids.chooseAnchors ∪ spareExtra := by decide
  have apart : Disjoint (Obligation.names Grids.chooseAnchors) (Obligation.names spareExtra) := by decide
  have restricted : restrictPlan (sparePairs f) sparePlan =
      restrictPlan (Obligation.reinforced f) sparePlan := by
    ext r
    constructor
    · intro seen
      obtain ⟨orig,old,disj,rfl⟩ := mem_restrictPlan.mp seen
      rcases Finset.mem_union.mp old with existing | added
      · exact mem_restrictPlan.mpr ⟨orig,existing,disj,rfl⟩
      · obtain ⟨i,_,perPair⟩ := Finset.mem_biUnion.mp added
        obtain ⟨v,_,lst⟩ := Finset.mem_biUnion.mp perPair
        have lit : (lo i,true) ∈ orig := by
          rcases Finset.mem_insert.mp lst with eq | last
          · simp [eq,busRow]
          · simp [Finset.mem_singleton.mp last,busRow]
        have marked : ∀ i : Fin 3, (lo i,true) ∈ sparePlan := by decide
        exact (Finset.disjoint_left.mp disj lit (marked i)).elim
    · intro seen
      obtain ⟨orig,old,disj,rfl⟩ := mem_restrictPlan.mp seen
      exact mem_restrictPlan.mpr ⟨orig,Finset.mem_union_left _ old,disj,rfl⟩
  rw [restricted,both,← restrict_twice _ _ _ apart]
  rfl

private def adjustedTile (extra : Row) (r : Nat) : Key := restrictPlan (Grids.tile r) extra

private theorem classify {f : Key} {row extra : Row}
    (bounded : ∀ v ∈ Obligation.names extra, v < 18) (member : row ∈ post f extra) :
    row ∈ Grids.sourceRows f ∨ ∃ r, row ∈ adjustedTile extra r := by
  obtain ⟨old,used,good,rfl⟩ := mem_restrictPlan.mp member
  rcases Grids.classifies used with source | ⟨r,tile⟩
  · have retained : old.filter (fun l => l.1 ∉ Obligation.names extra) = old := by
      apply Finset.filter_true_of_mem
      intro l hl overlap
      obtain ⟨v,eq⟩ := Grids.source_literal source hl
      have lt := bounded _ overlap
      omega
    exact Or.inl (retained.symm ▸ source)
  · exact Or.inr ⟨r,mem_restrictPlan.mpr ⟨old,tile,good,rfl⟩⟩

private theorem tile_band {r : Nat} {row extra : Row} (member : row ∈ adjustedTile extra r)
    (l : Literal Nat) (hl : l ∈ row) : 9*r ≤ l.1 ∧ l.1 < 9*r+9 := by
  obtain ⟨old,used,_,rfl⟩ := mem_restrictPlan.mp member
  exact Grids.band used l (Finset.mem_filter.mp hl).1

private theorem adjustedTile_far {r : Nat} {extra : Row}
    (bounded : ∀ v ∈ Obligation.names extra, v < 18) (far : 2 ≤ r) :
    adjustedTile extra r = Grids.tile r := by
  have away (row : Row) (used : row ∈ Grids.tile r) (l : Literal Nat) (hl : l ∈ row) :
      l.1 ∉ Obligation.names extra := by
    intro bad
    have bound := (Grids.band used l hl).1
    have limit := bounded _ bad
    omega
  ext row
  constructor
  · intro h
    obtain ⟨old,used,_,rfl⟩ := mem_restrictPlan.mp h
    rwa [Finset.filter_true_of_mem (away old used)]
  · intro h
    exact mem_restrictPlan.mpr ⟨row,h,Finset.disjoint_left.mpr
      (fun l hl overlap => away row h l hl (Obligation.mem_names.mpr ⟨l.2,overlap⟩)),
      Finset.filter_true_of_mem (away row h)⟩

private def tileModel (r : Nat) (b : Bool) (v : Nat) : Bool :=
  if r < 2 then !(gridAssignment false (v % 9)) else extended (Grids.extendRoot r b) v

private theorem tile_model {extra : Row} (bounded : ∀ v ∈ Obligation.names extra, v < 18)
    (first : Holds Spares.anchorModel (adjustedTile extra 0))
    (last : Holds Spares.anchorModel (adjustedTile extra 1))
    (r : Nat) (b : Bool) : Holds (tileModel r b) (adjustedTile extra r) := by
  by_cases localGrid : r < 2
  · have index : r = 0 ∨ r = 1 := by omega
    rw [show tileModel r b = (fun v => !(gridAssignment false (v % 9))) by
      funext v; simp [tileModel,localGrid]]
    rcases index with rfl | rfl
    · exact first
    · exact last
  · rw [adjustedTile_far bounded (by omega)]
    have same : tileModel r b = extended (Grids.extendRoot r b) := by
      funext v
      rw [tileModel,ite_eq_right localGrid]
    rw [same]
    exact Grids.local_model r b

private theorem root_absence {f : Key} {extra : Row} {r : Nat} (localGrid : r < 2) :
    9*r ∉ vars (post f extra) := by
  intro live
  have old := (Finset.mem_sdiff.mp (vars_restrictPlan _ _ live)).1
  have forbidden := (Finset.mem_sdiff.mp (vars_restrictPlan _ _ old)).2
  have index : r = 0 ∨ r = 1 := by omega
  rcases index with rfl | rfl
  · exact forbidden (by decide)
  · exact forbidden (by decide)

private def inside (f : Key) (extra : Row) (r : Nat) : Finset Nat :=
  vars (post f extra) ∩ Finset.Ioo (9*r) (9*r+9)
private def boundary (f : Key) (extra : Row) (r : Nat) : Finset Nat := vars (post f extra) ∩ {9*r}

private theorem touches_tile {f : Key} {r : Nat} {row extra : Row}
    (bounded : ∀ v ∈ Obligation.names extra, v < 18)
    (member : row ∈ touched (post f extra) (inside f extra r)) : row ∈ adjustedTile extra r := by
  obtain ⟨inPost,l,hl,inBand⟩ := mem_touched.mp member
  obtain ⟨low,high⟩ := Finset.mem_Ioo.mp (Finset.mem_inter.mp inBand).2
  rcases classify bounded inPost with source | ⟨s,tile⟩
  · obtain ⟨v,whereAt⟩ := Grids.source_literal source hl
    omega
  · obtain ⟨lo,hi⟩ := tile_band tile l hl
    have eq : s = r := by omega
    exact eq ▸ tile

private theorem valid_tile (f : Key) (extra : Row)
    (bounded : ∀ v ∈ Obligation.names extra, v < 18)
    (first : Holds Spares.anchorModel (adjustedTile extra 0))
    (last : Holds Spares.anchorModel (adjustedTile extra 1))
    (r : Nat) (use : (inside f extra r).Nonempty) :
    Separator.cutCheck 8 (post f extra) (boundary f extra r) (inside f extra r) = true := by
  have apart : Disjoint (inside f extra r) (boundary f extra r) := by
    apply Finset.disjoint_left.mpr
    intro v interior frontier
    have lo := (Finset.mem_Ioo.mp (Finset.mem_inter.mp interior).2).1
    have eq := Finset.mem_singleton.mp (Finset.mem_inter.mp frontier).2
    omega
  have cap : (inside f extra r).card ≤ 8 := by
    have h : (inside f extra r).card ≤ (Finset.Ioo (9*r) (9*r+9)).card :=
      Finset.card_le_card (Finset.inter_subset_right : inside f extra r ⊆ Finset.Ioo (9*r) (9*r+9))
    rw [Nat.card_Ioo] at h
    omega
  have closed : Separator.IsBoundary (post f extra) (boundary f extra r) (inside f extra r) := by
    intro v seen
    obtain ⟨row,hr,s,hs⟩ := mem_vars.mp seen
    have bound := tile_band (touches_tile bounded hr) (v,s) hs
    have live := mem_vars.mpr ⟨row,(mem_touched.mp hr).1,s,hs⟩
    by_cases edge : v = 9*r
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨live,Finset.mem_singleton.mpr edge⟩)
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨live,Finset.mem_Ioo.mpr ⟨by omega,bound.2⟩⟩)
  apply Separator.cutCheck_iff.mpr ⟨use,Finset.inter_subset_left,apart,cap,closed,?_⟩
  intro bits permitted
  let b := decide (9*r ∈ bits)
  let values := tileModel r b
  let set := (inside f extra r).filter fun v => values v = true
  refine ⟨set,Finset.mem_powerset.mpr (Finset.filter_subset _ _),?_⟩
  intro row present
  obtain ⟨l,hl,hit⟩ := tile_model bounded first last r b row (touches_tile bounded present)
  refine ⟨l,hl,?_⟩
  by_cases chosen : l.1 ∈ inside f extra r
  · have away : l.1 ∉ bits := fun h => Finset.disjoint_left.mp apart chosen (Finset.mem_powerset.mp permitted h)
    simpa only [set,Finset.mem_union,Finset.mem_filter,chosen,away,true_and,or_false,Bool.decide_eq_true] using hit
  · have live := mem_vars.mpr ⟨row,(mem_touched.mp present).1,l.2,hl⟩
    have edge := (Finset.mem_union.mp (closed (mem_vars.mpr ⟨row,present,l.2,hl⟩))).resolve_left chosen
    have name : l.1 = 9*r := Finset.mem_singleton.mp (Finset.mem_inter.mp edge).2
    have far : ¬ r < 2 := fun h => root_absence h (name ▸ live)
    have correct : values l.1 = b := by
      rw [name]
      dsimp only [values,tileModel]
      rw [ite_eq_right far]
      change extended (Grids.extendRoot r b) (scale r) = b
      exact (extended_scale (Grids.extendRoot r b) r).trans
        (by simp [Grids.extendRoot,show 2 ≤ r by omega])
    have noInterior : 9*r ∉ inside f extra r := fun h => chosen (name.symm ▸ h)
    simpa only [set,Finset.mem_union,Finset.mem_filter,name,noInterior,false_and,false_or,b]
      using correct.symm.trans hit

theorem compact_anchored_rows (f : Key) (extra : Row)
    (bounded : ∀ v ∈ Obligation.names extra, v < 18)
    (first : Holds Spares.anchorModel (restrictPlan (Grids.tile 0) extra))
    (last : Holds Spares.anchorModel (restrictPlan (Grids.tile 1) extra)) :
    Separator.compact 8 (restrictPlan (Grids.rest f) extra) ⊆ Grids.sourceRows f := by
  intro row retained
  have original : row ∈ post f extra := (Finset.mem_sdiff.mp retained).1
  rcases classify bounded original with source | ⟨r,part⟩
  · exact source
  · have privateLit : ∃ l ∈ row, 9*r < l.1 ∧ l.1 < 9*r+9 := by
      by_cases far : 2 ≤ r
      · rw [adjustedTile_far bounded far] at part
        exact Grids.has_private part
      · obtain ⟨l,hl,_⟩ := tile_model bounded first last r false row part
        have live := mem_vars.mpr ⟨row,original,l.2,hl⟩
        have ne : l.1 ≠ 9*r := fun eq => root_absence (by omega) (eq ▸ live)
        obtain ⟨lo,hi⟩ := tile_band part l hl
        exact ⟨l,hl,by omega,hi⟩
    obtain ⟨l,hl,lo,hi⟩ := privateLit
    have live := mem_vars.mpr ⟨row,original,l.2,hl⟩
    have included : l.1 ∈ inside f extra r := Finset.mem_inter.mpr ⟨live,Finset.mem_Ioo.mpr ⟨lo,hi⟩⟩
    have small : (boundary f extra r).card ≤ 1 := (Finset.card_le_card (Finset.inter_subset_right :
      boundary f extra r ⊆ {9*r})).trans (by simp)
    have projected := Separator.valid_cut_included
      (Finset.inter_subset_left : boundary f extra r ⊆ vars (post f extra))
      small (valid_tile f extra bounded first last r ⟨l.1,included⟩) included
    exact ((Finset.mem_sdiff.mp retained).2 (mem_touched.mpr ⟨original,l,hl,projected⟩)).elim

theorem spare_candidate_subset_source (f : Key) :
    candidate 8 (sparePairs f) sparePlan ⊆ Grids.sourceRows f := by
  unfold candidate
  rw [post_exact]
  exact compact_anchored_rows f spareExtra (fun _ => names_extra)
    (by unfold Holds; decide) (by unfold Holds; decide)

theorem spare_pair_offer (f : Key) :
    offer 8 (sparePairs f) = some (candidate 8 (sparePairs f) sparePlan) := by
  have covers : Covers (candidate 8 (sparePairs f) sparePlan) (sparePairs f) := by
    intro row h
    exact ⟨row,Finset.mem_union_left _ (Grids.sourceRows_included f (spare_candidate_subset_source f h)),
      Finset.Subset.refl _⟩
  have active : 0 ∈ vars (sparePairs f) := by
    apply plan_active (f := sparePairs f)
    rw [plan_sparePairs]
    decide
  have used : vars (candidate 8 (sparePairs f) sparePlan) ⊆ (vars (sparePairs f)).erase 0 := by
    intro v present
    have live := Separator.vars_mono (Separator.compact_subset 8 (restrictPlan (sparePairs f) sparePlan)) present
    obtain ⟨old,away⟩ := Finset.mem_sdiff.mp (vars_restrictPlan _ _ live)
    exact Finset.mem_erase.mpr ⟨fun eq => away (eq.symm ▸ (by decide : 0 ∈ Obligation.names sparePlan)),old⟩
  have desc := (Finset.card_le_card used).trans_lt (Finset.card_erase_lt_of_mem active)
  have consistent : ¬ Tautological sparePlan := by decide
  have nonempty : sparePlan.Nonempty := by decide
  simp [offer,plan_sparePairs,nonempty,check,consistent,covers,desc]

theorem native_spare_pair_offer (f : CNF Nat) :
    ∃ out, offer 8 (encode (spareQuery f)) = some out ∧
      out ⊆ Grids.sourceRows (encode (SupportBlindReduction.reduceThreeSAT f)) ∧
      (Sat out ↔ f ∈ Cslib.Complexity.ThreeSAT) := by
  have shape := SupportBlindReduction.reduceThreeSAT_shape f
  have key :
      encode (spareQuery f) = sparePairs (encode (SupportBlindReduction.reduceThreeSAT f)) :=
    nativeSpare_encoding _ (fun c hc => (source_row (shape.1 c hc).1 (shape.1 c hc).2).2)
  let source := encode (SupportBlindReduction.reduceThreeSAT f)
  let out := candidate 8 (sparePairs source) sparePlan
  have accepted : offer 8 (encode (spareQuery f)) = some out :=
    key.symm ▸ spare_pair_offer source
  exact ⟨out,accepted,spare_candidate_subset_source source,
    (offer_sound accepted).1.trans ((sat_encode _).trans (spareQuery_sat f))⟩

end CanonicalResidual.Paired

#print axioms CanonicalResidual.Paired.spare_candidate_subset_source
#print axioms CanonicalResidual.Paired.spare_pair_offer
#print axioms CanonicalResidual.Paired.native_spare_pair_offer
