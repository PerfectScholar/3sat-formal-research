import ResidualCNFParityEliminationMatchingHardnessTriangles

/-! A fresh three-clause prefix keeps the cross-row resource relation nontransitive. -/
namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open CanonicalResidual.ProjectionWidth
open CanonicalResidual.SemanticSupport
open CanonicalResidual.BinaryBankHull.Barrier (prepare_shape)
open Fundamental (key)

set_option maxHeartbeats 5100000
set_option maxRecDepth 12900

private def padSign (i : Fin 3) : Bool := i.val != 1
private def padSlot (i : Fin 3) : Slot := (i.val,0)
private def padOption (i : Fin 3) : Literal Nat := (key (physical (padSlot i)),false)

private theorem pad_index (f : CNF Nat) (i : Fin 3) : i.val < (padded f).length := by
  have small := i.isLt
  simp [padded,padding]
  omega

private theorem pad_occurrence (f : CNF Nat) (i : Fin 3) :
    (padSlot i,(0,padSign i)) ∈ occurrences (padded f) := by
  have hi := pad_index f i
  fin_cases i <;>
    apply occurrences_mem.mpr <;>
    refine ⟨hi, ?_, ?_⟩ <;>
    simp [padded,padding,padSlot,padSign]

private theorem occurrence_unique {f : CNF Nat} {u v : Occurrence}
    (hu : u ∈ occurrences f) (hv : v ∈ occurrences f) (same : u.1 = v.1) : u.2 = v.2 := by
  rcases u with ⟨p,a⟩
  rcases v with ⟨q,b⟩
  change p = q at same
  subst q
  obtain ⟨_,_,x⟩ := occurrences_mem.mp hu
  obtain ⟨_,_,y⟩ := occurrences_mem.mp hv
  exact x.symm.trans y

private theorem pad_origin_signs {f : CNF Nat} {i j : Fin 3}
    (apart : i ≠ j) (found : PairOrigin (padded f) (padSlot i) (padSlot j)) : padSign i ≠ padSign j := by
  rcases found with ⟨u,hu,v,hv,p,q,bad⟩ | ⟨t,_,places⟩
  · have signU := occurrence_unique hu (pad_occurrence f i) p
    have signV := occurrence_unique hv (pad_occurrence f j) q
    have sep := ((opposite_exact _ _).mp bad).2.2
    simpa [signU,signV] using sep
  · obtain ⟨e₁,e₂⟩ : (padSlot i).1 = t ∧ (padSlot j).1 = t := by
      rcases places with ⟨p,q⟩ | ⟨p,q⟩ | ⟨p,q⟩ <;>
        exact ⟨congrArg Prod.fst p,congrArg Prod.fst q⟩
    exact (apart (Fin.ext (e₁.trans e₂.symm))).elim

private theorem pad_origin_of_signs {f : CNF Nat} {i j : Fin 3}
    (order : i.val < j.val) (apart : padSign i ≠ padSign j) :
    PairOrigin (padded f) (padSlot i) (padSlot j) := by
  let u : Occurrence := (padSlot i,(0,padSign i))
  let v : Occurrence := (padSlot j,(0,padSign j))
  exact Or.inl ⟨u,pad_occurrence f i,v,pad_occurrence f j,rfl,rfl,
    (opposite_exact _ _).mpr ⟨order,rfl,apart⟩⟩

private theorem compatible_pad {f : CNF Nat} (shape : f.IsExactThreeDistinct)
    {i j : Fin 3} (dist : i ≠ j) :
    ChoicePath.compatible (labelFrame (emit (padded f))) (padOption i) (padOption j) = true ↔
      padSign i = padSign j := by
  let g := padded f
  let tab := labelFrame (emit g)
  have well := width_of_exact (padded_shape shape)
  have blocked : BinaryAffine.blocked tab [padOption i,padOption j] = true ↔ padSign i ≠ padSign j := by
    constructor
    · intro stopped
      obtain ⟨r,used,denied⟩ := List.any_eq_true.mp stopped
      obtain ⟨p,q,origin,rfl⟩ := frame_origin.mp used
      have lc := List.contains_iff_mem.mp (List.all_eq_true.mp denied _
        (show (key (physical p),true) ∈ binaryRow p q by simp [binaryRow]))
      have rc := List.contains_iff_mem.mp (List.all_eq_true.mp denied _
        (show (key (physical q),true) ∈ binaryRow p q by simp [binaryRow]))
      have bounds := origin_bounds well origin
      have readP : p = padSlot i ∨ p = padSlot j := by
        rcases List.mem_pair.mp lc with eq | eq
        · exact Or.inl (physical_injective bounds.2.1 (by decide : 0 < 3)
            (Fundamental.key_injective (congrArg Prod.fst eq)))
        · exact Or.inr (physical_injective bounds.2.1 (by decide : 0 < 3)
            (Fundamental.key_injective (congrArg Prod.fst eq)))
      have readQ : q = padSlot i ∨ q = padSlot j := by
        rcases List.mem_pair.mp rc with eq | eq
        · exact Or.inl (physical_injective bounds.2.2.2.1 (by decide : 0 < 3)
            (Fundamental.key_injective (congrArg Prod.fst eq)))
        · exact Or.inr (physical_injective bounds.2.2.2.1 (by decide : 0 < 3)
            (Fundamental.key_injective (congrArg Prod.fst eq)))
      rcases readP with rfl | rfl <;> rcases readQ with rfl | rfl
      · exact (bounds.2.2.2.2 rfl).elim
      · exact pad_origin_signs dist origin
      · exact Ne.symm (pad_origin_signs (Ne.symm dist) origin)
      · exact (bounds.2.2.2.2 rfl).elim
    · intro signs
      have emitBlock {x y : Fin 3} (origin : PairOrigin g (padSlot x) (padSlot y))
          (usedX : padOption x ∈ [padOption i,padOption j]) (usedY : padOption y ∈ [padOption i,padOption j]) :
          BinaryAffine.blocked tab [padOption i,padOption j] = true := by
        apply List.any_eq_true.mpr
        refine ⟨binaryRow (padSlot x) (padSlot y),frame_origin.mpr ⟨_,_,origin,rfl⟩,?_⟩
        apply List.all_eq_true.mpr
        intro l used
        apply List.contains_iff_mem.mpr
        simp only [binaryRow,List.mem_cons,List.not_mem_nil,or_false] at used
        rcases used with rfl | rfl
        · exact usedX
        · exact usedY
      have noEq : i.val ≠ j.val := fun eq => dist (Fin.ext eq)
      rcases lt_or_gt_of_ne noEq with forward | backward
      · exact emitBlock (pad_origin_of_signs forward signs) (by simp) (by simp)
      · exact emitBlock (pad_origin_of_signs backward (Ne.symm signs)) (by simp) (by simp)
  change (!BinaryAffine.blocked tab [padOption i,padOption j]) = true ↔ _
  rw [Bool.not_eq_true']
  exact Bool.eq_false_iff.trans ((not_congr blocked).trans not_not)

theorem every_option_feasible {f : CNF Nat} (shape : f.IsExactThreeDistinct) (v : Nat) :
    ChoiceLeaf.feasible (labelFrame (emit f)) (v,false) = true := by
  unfold ChoiceLeaf.feasible
  rw [Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro stopped
  obtain ⟨r,seen,test⟩ := List.any_eq_true.mp stopped
  obtain ⟨p,q,origin,rfl⟩ := frame_origin.mp seen
  have bounds := origin_bounds (width_of_exact shape) origin
  have a := List.contains_iff_mem.mp (List.all_eq_true.mp test (key (physical p),true) (by simp [binaryRow]))
  have b := List.contains_iff_mem.mp (List.all_eq_true.mp test (key (physical q),true) (by simp [binaryRow]))
  have names := (congrArg Prod.fst (List.mem_singleton.mp a)).trans
    (congrArg Prod.fst (List.mem_singleton.mp b)).symm
  exact bounds.2.2.2.2 (physical_injective bounds.2.1 bounds.2.2.2.1 (Fundamental.key_injective names))

private theorem pad_menu (f : CNF Nat) (shape : f.IsExactThreeDistinct) (i : Fin 3) :
    let menus := choices (Fundamental.prepare (emit (padded f)))
    ∃ d ∈ menus.zipIdx, padOption i ∈ d.1 ∧
      ∀ l ∈ d.1, ∃ c : Fin 3,l.1 = key (physical (i.val,c.val)) := by
  let g := padded f
  let es := supportEdges (emit g)
  let tree := greedyTree es
  let s := Fundamental.prepare (emit g)
  let menus := choices s
  have well := width_of_exact (padded_shape shape)
  obtain ⟨e,he,whereE⟩ := chord_of_triangle well (pad_index f i)
  let r := Fundamental.row tree e
  have got : r ∈ s.1 := List.mem_map_of_mem he
  have length := row_three well he
  have need : needsZero r = true := by
    change (!(oneParity r.vars == false)) = true
    rw [oneParity,length]
    decide
  have demanded : demand r ∈ demands s.1 :=
    List.mem_map_of_mem (List.mem_filter.mpr ⟨got,need⟩)
  let kept := (demand r).filter (ChoiceLeaf.feasible s.2)
  have inMenus : kept ∈ menus := List.mem_map_of_mem demanded
  obtain ⟨idx,within,atIdx⟩ := List.mem_iff_getElem.mp inMenus
  let d : ChoicePair.Domain := (kept,idx)
  refine ⟨d,List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_some_iff.mpr ⟨within,atIdx⟩),?_,?_⟩
  · have padSeen : key (physical (padSlot i)) ∈ r.vars :=
      (row_vars well he).mpr ⟨0,by simp [padSlot,whereE]⟩
    exact List.mem_filter.mpr ⟨List.mem_map_of_mem padSeen,every_option_feasible (padded_shape shape) _⟩
  · intro l seen
    obtain ⟨v,inside,rfl⟩ := List.mem_map.mp (List.mem_filter.mp seen).1
    obtain ⟨c,read⟩ := (row_vars well he).mp inside
    exact ⟨c,by simpa [whereE] using read⟩

theorem padded_has_no_scheme (f : CNF Nat) (shape : f.IsExactThreeDistinct) :
    let s := Fundamental.prepare (emit (padded f))
    let pool := ChoicePair.options (choices s).zipIdx
    ¬ ∃ color,ChoiceMatching.Scheme s.2 pool color := by
  let s := Fundamental.prepare (emit (padded f))
  let ds := (choices s).zipIdx
  let pool := ChoicePair.options ds
  change ¬ ∃ color : ChoiceMatching.Choice → ChoiceMatching.Choice, ChoiceMatching.Scheme s.2 pool color
  rintro ⟨color,property⟩
  choose d hs picked reads using pad_menu f shape
  let a (i : Fin 3) := ChoicePair.offer (d i) (padOption i)
  have seen (i : Fin 3) : a i ∈ pool := ChoicePair.offer_mem (hs i) (picked i)
  have unequal (i j : Fin 3) (diff : i ≠ j) : (a i).1 ≠ (a j).1 := by
    intro same
    have ids : (ds.map Prod.snd).Nodup := by dsimp [ds]; rw [List.zipIdx_map_snd]; exact List.nodup_range' _
    have rows := ChoicePair.eq_of_id ids (hs i) (hs j) same
    have moved : padOption j ∈ (d i).1 := rows.symm ▸ picked j
    obtain ⟨c,address⟩ := reads i _ moved
    have sameSlot := physical_injective (by decide : 0 < 3) c.isLt (Fundamental.key_injective address)
    exact diff (Fin.ext (congrArg Prod.fst sameSlot).symm)
  have aligns {i j : Fin 3} (different : i ≠ j) (bad : padSign i ≠ padSign j) :
      color (a i) = color (a j) := by
    by_contra apart
    have okay := property (a i) (seen i) (a j) (seen j) (unequal i j different)
    rw [decide_eq_true apart] at okay
    exact bad ((compatible_pad shape different).mp okay)
  have x := aligns (i := 0) (j := 1) (by decide) (by decide)
  have y := aligns (i := 1) (j := 2) (by decide) (by decide)
  have ends := property (a 0) (seen 0) (a 2) (seen 2) (unequal 0 2 (by decide))
  have no : ¬ color (a 0) ≠ color (a 2) := fun apart => apart (x.trans y)
  rw [decide_eq_false no] at ends
  exact (by decide : (true : Bool) ≠ false)
    (((compatible_pad shape (i := 0) (j := 2) (by decide)).mpr (by decide)).symm.trans ends)

theorem image_ready (f : CNF Nat) : ready (Fundamental.prepare (image f)) = true :=
  emitted_ready (width_of_exact (padded_shape (prepare_shape f)))

theorem image_matching_stalls (f : CNF Nat) : specialize (image f) = none := by
  let s := Fundamental.prepare (image f)
  rw [specialize,ite_eq_left ((shapeCheck_exact _).mpr (image_shape f)),
    solve,ite_eq_left (image_ready f)]
  unfold ChoiceMatching.attempt ChoiceMatching.checked
  have fails : ¬ ChoiceMatching.verified s.2
      (ChoiceMatching.tags s.2 (ChoicePair.options (choices s).zipIdx)) = true := by
    intro yes
    exact padded_has_no_scheme _ (prepare_shape f)
      ⟨_,(ChoiceMatching.verified_iff _ _).mp yes⟩
  change (if ChoiceMatching.verified s.2
    (ChoiceMatching.tags s.2 (ChoicePair.options (choices s).zipIdx)) then _ else none).map _ = none
  rw [ite_eq_right fails]
  rfl

def OutsideMatching : Set ParityCNF :=
  { f | Shape f ∧ ready (Fundamental.prepare f) = true ∧ specialize f = none ∧ ∃ a,parityEval f a = true }

theorem outside_matching_npHard : NPHard encParityCNF OutsideMatching :=
  EUThreeSAT_npHard.trans ⟨image,image_poly,fun f =>
    ⟨fun live => ⟨image_shape f,image_ready f,image_matching_stalls f,(image_exact f).mpr live⟩,
      fun yes => (image_exact f).mp yes.2.2.2⟩⟩

theorem P_eq_NP_if_decides_outside_matching (solver : ParityCNF → Bool)
    (time : ComputableInPolyTime solver encParityCNF encBool)
    (correct : ∀ f, Shape f → ready (Fundamental.prepare f) = true → specialize f = none →
      (solver f = true ↔ ∃ a,parityEval f a = true)) {I : Type} (enc : I ↪ List Bool) :
    P enc = NP enc :=
  P_eq_NP_if_decides_images solver time
    (fun f => correct _ (image_shape f) (image_ready f) (image_matching_stalls f)) enc

theorem empty_source_matched_control :
    specialize (image ([] : CNF Nat)) = none ∧ ∃ a,parityEval (image ([] : CNF Nat)) a = true :=
  ⟨image_matching_stalls _,(image_exact _).mpr ⟨by simp [CNF.IsExactThreeDistinct],fun _ => false,rfl⟩⟩

theorem contradictory_source_matched_control :
    specialize (image CanonicalResidual.PairEraseSemantic.emptyCube) = none ∧
      ¬ ∃ a,parityEval (image CanonicalResidual.PairEraseSemantic.emptyCube) a = true :=
  ⟨image_matching_stalls _,fun yes => CanonicalResidual.PairEraseSemantic.emptyCube_unsat ((image_exact _).mp yes).2⟩

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness
