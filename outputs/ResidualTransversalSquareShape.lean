import ResidualTransversalSquareCompletion

/-! The completed cells are disjoint squares and all offered vertices have one block. -/
namespace CanonicalResidual.ConflictTransversal.Squares

open Cslib.Logic.PL
open CanonicalResidual.ConflictTransversal

private def offerKey (v : Offer) : Sign := v.elim Prod.fst Prod.fst

private theorem sideKey {f : CNF Nat} {key : Sign} {v : Offer} (used : v ∈ side f key) :
    offerKey v = key := by
  obtain ⟨pos,rfl⟩ := side_owner used
  rfl

private theorem auxKey {key : Sign} {v : Offer} (used : v ∈ auxBlock key) : offerKey v = key := by
  simp only [auxBlock,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl <;> rfl

private theorem original_positions (f : CNF Nat) : (sites f).map Prod.fst = (blocks f).flatten := by
  have row (p : Clause Nat × Nat) : (rowSites p).map Prod.fst = block p := by
    unfold block rowSites
    rw [List.map_map,List.range_eq_range',← List.zipIdx_map_snd 0 p.1,List.map_map]
    rfl
  rw [sites,List.map_flatMap,blocks,List.flatMap_def]
  exact congrArg List.flatten (List.map_congr_left (fun _ _ => row _))

private theorem side_nodup (f : CNF Nat) (key : Sign) : (side f key).Nodup := by
  have locs : ((sites f).map Prod.fst).Nodup := by rw [original_positions]; exact blocks_partition f
  have recorded : List.Sublist (signedSites f key) (sites f) :=
    (List.filter_sublist ..).trans (List.filter_sublist ..)
  have onlySide := (recorded.map Prod.fst).nodup locs
  have vertices : ((signedSites f key).map (fun s => atSlot key (some s.1))).Nodup := by
    have injective : Function.Injective (fun p : Vertex => atSlot key (some p)) :=
      fun _ _ eq => Option.some.inj (congrArg Prod.snd (Sum.inl.inj eq))
    simpa only [List.map_map,Function.comp_def] using onlySide.map injective
  unfold side
  by_cases needed : needsSpare f key = true
  · rw [ite_eq_left needed]
    refine List.nodup_append.mpr ⟨vertices,by simp,?_⟩
    intro v real u spare equal
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp real
    have isSpare := List.mem_singleton.mp spare
    rw [isSpare] at equal
    cases (congrArg Prod.snd (Sum.inl.inj equal) : some s.1 = (none : Option Vertex))
  · simpa only [ite_eq_right needed,List.append_nil] using vertices

private theorem side_length (f : CNF Nat) (x : Nat) (chosen : x ∈ active f)
    (cap : f.vars.count x ≤ 3) (s : Bool) : (side f (x,s)).length = 2 := by
  have seen := active_exact.mp chosen
  have existsHere : signedSites f (x,s) ≠ [] := by
    cases s
    · exact seen.2
    · exact seen.1
  have existsOther : signedSites f (x,!s) ≠ [] := by
    cases s
    · exact seen.1
    · exact seen.2
  obtain ⟨l,present⟩ := List.exists_mem_of_ne_nil _ existsHere
  obtain ⟨m,opposite⟩ := List.exists_mem_of_ne_nil _ existsOther
  have other := site_signed.mp opposite
  have same : m ∈ sameName f x := List.mem_filter.mpr ⟨other.1,beq_iff_eq.mpr (congrArg Prod.fst other.2)⟩
  have sign : m.2.2 = !s := congrArg Prod.snd other.2
  have less : (signedSites f (x,s)).length < (sameName f x).length := by
    apply List.length_filter_lt_length_iff_exists.mpr
    exact ⟨m,same,by change ¬ (m.2.2 == s) = true; rw [sign]; cases s <;> decide⟩
  have nonempty := List.length_pos_of_mem present
  rw [sameName_length] at less
  have len : (signedSites f (x,s)).length = 1 ∨ (signedSites f (x,s)).length = 2 := by omega
  rcases len with h | h <;> simp [side,needsSpare,h]

theorem complete_squares (f : CNF Nat) (cap : ∀ x, f.vars.count x ≤ 3) : SquareComponents (completeGraph f) := by
  refine ⟨cells f,?_,?_,rfl⟩
  · unfold cells
    rw [List.flatMap_map]
    apply List.nodup_flatMap.mpr
    constructor
    · intro x _
      refine List.nodup_append.mpr ⟨side_nodup f (x,true),side_nodup f (x,false),?_⟩
      intro a left b right same
      subst b
      have eq := (sideKey left).symm.trans (sideKey right)
      cases (congrArg Prod.snd eq : true = false)
    · have unique : (active f).Nodup := (List.nodup_dedup _).filter _
      apply unique.imp
      intro x y different
      change List.Disjoint (side f (x,true) ++ side f (x,false)) (side f (y,true) ++ side f (y,false))
      rw [List.disjoint_left]
      intro v fromX fromY
      have left : (offerKey v).1 = x := (List.mem_append.mp fromX).elim
        (fun h => congrArg Prod.fst (sideKey h)) (fun h => congrArg Prod.fst (sideKey h))
      have right : (offerKey v).1 = y := (List.mem_append.mp fromY).elim
        (fun h => congrArg Prod.fst (sideKey h)) (fun h => congrArg Prod.fst (sideKey h))
      exact different (left.symm.trans right)
  · intro c used
    obtain ⟨x,seen,rfl⟩ := List.mem_map.mp used
    exact ⟨side_length f x seen (cap x) true,side_length f x seen (cap x) false⟩

private theorem distinct_auxKeys (f : CNF Nat) : (auxKeys f).Nodup := by
  apply List.Nodup.filter
  apply List.nodup_flatMap.mpr
  constructor
  · intro x _
    simp
  · have unique : (active f).Nodup := (List.nodup_dedup _).filter _
    apply unique.imp
    intro x y different
    change List.Disjoint ([(x,true),(x,false)] : List Sign) [(y,true),(y,false)]
    rw [List.disjoint_left]
    intro q left right
    have l : q.1 = x := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at left
      rcases left with rfl | rfl <;> rfl
    have r : q.1 = y := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at right
      rcases right with rfl | rfl <;> rfl
    exact different (l.symm.trans r)

theorem complete_partition (f : CNF Nat) : (completeGraph f).1.flatten.Nodup := by
  simp only [completeGraph,filledBlocks,List.flatten_append]
  apply List.nodup_append.mpr
  refine ⟨?_,?_,?_⟩
  · rw [← List.map_flatten]
    exact (blocks_partition f).map (original_injective f)
  · change ((auxKeys f).flatMap auxBlock).Nodup
    apply List.nodup_flatMap.mpr
    constructor
    · intro k _
      simp [auxBlock,atSlot,isolated]
    · apply (distinct_auxKeys f).imp
      intro k l different
      change List.Disjoint (auxBlock k) (auxBlock l)
      rw [List.disjoint_left]
      intro v left right
      exact different ((auxKey left).symm.trans (auxKey right))
  · intro v old w extra same
    subst w
    rw [← List.map_flatten] at old
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp old
    obtain ⟨row,inRows,inBlock⟩ := List.mem_flatten.mp extra
    obtain ⟨key,_,rfl⟩ := List.mem_map.mp inRows
    simp [auxBlock,original,atSlot,isolated] at inBlock

theorem complete_width (f : CNF Nat) (width : ∀ r ∈ f, 0 < r.length ∧ r.length ≤ 3) :
    ∀ B ∈ (completeGraph f).1, 0 < B.length ∧ B.length ≤ 3 := by
  intro B used
  rcases List.mem_append.mp used with originalRow | extra
  · obtain ⟨row,inBlocks,rfl⟩ := List.mem_map.mp originalRow
    obtain ⟨⟨r,i⟩,indexed,rfl⟩ := List.mem_map.mp inBlocks
    exact (by simpa [block] using width r (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp indexed)))
  · obtain ⟨key,_,rfl⟩ := List.mem_map.mp extra
    simp [auxBlock]

private theorem side_in_blocks {f : CNF Nat} {key : Sign} {v : Offer} (mixedKey : key.1 ∈ active f)
    (used : v ∈ side f key) : v ∈ (completeGraph f).1.flatten := by
  change v ∈ (filledBlocks f).flatten
  rw [filledBlocks,List.flatten_append]
  rcases side_member.mp used with ⟨x,actual,rfl⟩ | ⟨needed,rfl⟩
  · apply List.mem_append_left
    rw [← List.map_flatten,← original_at actual]
    exact List.mem_map_of_mem (site_in_blocks (site_iff.mpr actual))
  · exact List.mem_append_right _ (List.mem_flatten.mpr ⟨auxBlock key,
      List.mem_map_of_mem (auxKeys_exact.mpr ⟨mixedKey,needed⟩),by simp [auxBlock]⟩)

theorem complete_endpoints (f : CNF Nat) : ∀ e ∈ (completeGraph f).2,
    e.1 ∈ (completeGraph f).1.flatten ∧ e.2 ∈ (completeGraph f).1.flatten := by
  rintro ⟨u,v⟩ used
  obtain ⟨c,inCells,left,right⟩ := edge_mem.mp used
  obtain ⟨x,mixedKey,rfl⟩ := List.mem_map.mp inCells
  exact ⟨side_in_blocks mixedKey left,side_in_blocks mixedKey right⟩

end CanonicalResidual.ConflictTransversal.Squares

#print axioms CanonicalResidual.ConflictTransversal.Squares.complete_squares
#print axioms CanonicalResidual.ConflictTransversal.Squares.complete_partition
#print axioms CanonicalResidual.ConflictTransversal.Squares.complete_endpoints
