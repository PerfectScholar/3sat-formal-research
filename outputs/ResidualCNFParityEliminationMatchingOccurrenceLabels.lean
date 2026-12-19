import ResidualCNFParityEliminationMatchingOccurrenceRows
import ResidualCNFParityEliminationMatchingOccurrenceSplit

/-! When a variable has both signs and opposite signs lie in different source rows,
the component label is exactly its variable name up to an injective relabeling. -/
namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded.ComponentDeficit

open Cslib.Logic.PL
open CanonicalResidual.ProjectionWidth CanonicalResidual.SemanticSupport
open CanonicalResidual.ConflictTransversal
open Fundamental (key)
open ChoicePair (Choice)

set_option maxHeartbeats 2400000
set_option maxRecDepth 12300

abbrev SlotIndex {f : CNF Nat} (width : WidthThree f) (i : MenuIndex f) :=
  Fin (f[(sourceRow width i).val]).length

def sourceLit {f : CNF Nat} (width : WidthThree f) (i : MenuIndex f) (j : SlotIndex width i) : Literal Nat :=
  f[(sourceRow width i).val][j.val]

def sourceOccurrence {f : CNF Nat} (width : WidthThree f) (i : MenuIndex f) (j : SlotIndex width i) : Occurrence :=
  (((sourceRow width i).val,j.val),sourceLit width i j)

def sourceChoice {f : CNF Nat} (width : WidthThree f) (i : MenuIndex f) (j : SlotIndex width i) : Choice :=
  (i.val,(key (physical (sourceOccurrence width i j).1),false))

theorem sourceOccurrence_mem {f : CNF Nat} (width : WidthThree f)
    (i : MenuIndex f) (j : SlotIndex width i) : sourceOccurrence width i j ∈ occurrences f :=
  occurrences_mem.mpr ⟨(sourceRow width i).isLt,j.isLt,rfl⟩

theorem sourceChoice_mem {f : CNF Nat} (width : WidthThree f)
    (i : MenuIndex f) (j : SlotIndex width i) : sourceChoice width i j ∈ pool (guarded f) :=
  pool_menu_iff.mpr ⟨i,rfl,(menu_option_iff width i _).mpr ⟨j,rfl⟩⟩

theorem literal_lift {f : CNF Nat} (width : WidthThree f) (i : Fin f.length)
    {l : Literal Nat} (used : l ∈ f[i.val]) :
    ∃ e : MenuIndex f, ∃ j : SlotIndex width e,
      sourceRow width e = i ∧ sourceLit width e j = l := by
  obtain ⟨e,read⟩ := (sourceRow_bijective width).2 i
  subst i
  obtain ⟨j,hj,atSlot⟩ := List.mem_iff_getElem.mp used
  exact ⟨e,⟨j,hj⟩,rfl,atSlot⟩

private theorem separated_sign_rows {f : CNF Nat} (width : WidthThree f)
    (distinct : DistinctClauseNames f) {i q : MenuIndex f} {j : SlotIndex width i} {k : SlotIndex width q}
    (same : (sourceLit width i j).1 = (sourceLit width q k).1)
    (sign : (sourceLit width i j).2 ≠ (sourceLit width q k).2) :
    (sourceRow width i).val ≠ (sourceRow width q).val := by
  intro eq
  have idx := (sourceRow_bijective width).1 (Fin.ext eq)
  subst q
  let r := f[(sourceRow width i).val]
  have names : (r.map Prod.fst).Nodup := distinct _ (List.getElem_mem (sourceRow width i).isLt)
  have eqVars : (r.map Prod.fst)[j.val]'(by rw [List.length_map]; exact j.isLt) =
      (r.map Prod.fst)[k.val]'(by rw [List.length_map]; exact k.isLt) := by
    rw [List.getElem_map,List.getElem_map]
    exact same
  have sameSlot := Fin.ext (names.getElem_inj_iff.mp eqVars)
  exact sign (sameSlot ▸ rfl)

theorem opposite_ports_block {f : CNF Nat} (width : WidthThree f)
    {i q : MenuIndex f} {j : SlotIndex width i} {k : SlotIndex width q} (apart : i ≠ q)
    (same : (sourceLit width i j).1 = (sourceLit width q k).1)
    (sign : (sourceLit width i j).2 ≠ (sourceLit width q k).2) :
    ChoiceMatching.conflict (labelFrame (guarded f)) (sourceChoice width i j) (sourceChoice width q k) = true := by
  let a := sourceOccurrence width i j
  let b := sourceOccurrence width q k
  have order : a.1.1 ≠ b.1.1 := fun eq => apart ((sourceRow_bijective width).1 (Fin.ext eq))
  have different : i.val ≠ q.val := fun eq => order (congrArg (fun u => (sourceRow width u).val) (Fin.ext eq))
  let p := (key (physical a.1),false)
  let t := (key (physical b.1),false)
  have blocks_of {x y : Occurrence} (hx : x ∈ occurrences f) (hy : y ∈ occurrences f)
      (bad : opposite x y = true) (usedX : (key (physical x.1),false) ∈ [p,t])
      (usedY : (key (physical y.1),false) ∈ [p,t]) :
      BinaryAffine.blocked (labelFrame (guarded f)) [p,t] = true := by
    have present : binaryRow x.1 y.1 ∈ labelFrame (guarded f) :=
      guarded_frame.mpr (Or.inr (frame_origin.mpr ⟨_,_,Or.inl ⟨x,hx,y,hy,rfl,rfl,bad⟩,rfl⟩))
    apply List.any_eq_true.mpr
    refine ⟨_,present,List.all_eq_true.mpr ?_⟩
    intro l inRow
    apply List.contains_iff_mem.mpr
    simp only [binaryRow,List.mem_cons,List.not_mem_nil,or_false] at inRow
    rcases inRow with rfl | rfl
    · exact usedX
    · exact usedY
  have stopped : BinaryAffine.blocked (labelFrame (guarded f)) [p,t] = true := by
    have pIn : p ∈ [p,t] := List.mem_cons_self
    have tIn : t ∈ [p,t] := List.mem_cons_of_mem _ List.mem_cons_self
    rcases lt_or_gt_of_ne order with forward | backward
    · exact blocks_of (x := a) (y := b) (sourceOccurrence_mem width i j) (sourceOccurrence_mem width q k)
        ((opposite_exact _ _).mpr ⟨forward,same,sign⟩) pIn tIn
    · exact blocks_of (x := b) (y := a) (sourceOccurrence_mem width q k) (sourceOccurrence_mem width i j)
        ((opposite_exact _ _).mpr ⟨backward,same.symm,sign.symm⟩) tIn pIn
  change ((i.val != q.val) && !(!BinaryAffine.blocked (labelFrame (guarded f)) [p,t])) = true
  simp [different,stopped]

theorem source_same_label {f : CNF Nat} (width : WidthThree f)
    (cap : ∀ v, f.vars.count v ≤ 3) (distinct : DistinctClauseNames f) (both : BothSigns f)
    {i q : MenuIndex f} {j : SlotIndex width i} {k : SlotIndex width q}
    (same : (sourceLit width i j).1 = (sourceLit width q k).1) :
    componentLabel (guarded f) (sourceChoice width i j) = componentLabel (guarded f) (sourceChoice width q k) := by
  have merge {s t : MenuIndex f} {u : SlotIndex width s} {v : SlotIndex width t}
      (var : (sourceLit width s u).1 = (sourceLit width t v).1)
      (pol : (sourceLit width s u).2 ≠ (sourceLit width t v).2) :
      componentLabel (guarded f) (sourceChoice width s u) = componentLabel (guarded f) (sourceChoice width t v) :=
    conflict_label_eq (f := guarded f) (guarded_ready width) (guarded_small_components width cap)
      (sourceChoice_mem width s u) (sourceChoice_mem width t v)
      (opposite_ports_block width (i := s) (q := t) (j := u) (k := v)
        (fun eq => separated_sign_rows width distinct var pol (congrArg (fun i => (sourceRow width i).val) eq))
        var pol)
  by_cases diverge : (sourceLit width i j).2 ≠ (sourceLit width q k).2
  · exact merge (s := i) (t := q) (u := j) (v := k) same diverge
  have appears : (sourceLit width i j).1 ∈ f.vars :=
    CNF.mem_vars.mpr ⟨_,List.getElem_mem (sourceRow width i).isLt,_,List.getElem_mem j.isLt⟩
  obtain ⟨r,inR⟩ := both _ appears (!(sourceLit width i j).2)
  obtain ⟨s,u,_,literal⟩ := literal_lift width r inR
  have agree := congrArg Prod.fst literal
  have polarity := congrArg Prod.snd literal
  have first : (sourceLit width i j).2 ≠ (sourceLit width s u).2 := by
    rw [polarity]
    change (sourceLit width i j).2 ≠ !(sourceLit width i j).2
    cases (sourceLit width i j).2 <;> decide
  have second : (sourceLit width q k).2 ≠ (sourceLit width s u).2 := by
    rwa [←not_not.mp diverge]
  exact (merge (s := i) (t := s) (u := j) (v := u) agree.symm first).trans
    ((merge (s := q) (t := s) (u := k) (v := u) (same.symm.trans agree.symm) second).symm)

theorem source_label_decodes {f : CNF Nat} (width : WidthThree f) (i : MenuIndex f) (j : SlotIndex width i) :
    variableAt f (componentLabel (guarded f) (sourceChoice width i j)).2.1 = (sourceLit width i j).1 := by
  have path := label_reachable (guarded_ready width) (sourceChoice_mem width i j)
  have origin := variableAt_eq width (sourceOccurrence_mem width i j) (v := (sourceChoice width i j).2.1) rfl
  exact (reach_variable width path).symm.trans origin

abbrev CompiledIndex (f : CNF Nat) := Fin (compiledInput (guarded f)).1.1.length

def compiledRowEquiv (f : CNF Nat) : MenuIndex f ≃ CompiledIndex f :=
  finCongr (by simp [compiledInput,labeledBoard,blocks])

theorem compiled_color_iff {f : CNF Nat} (width : WidthThree f)
    (ok : ClassRelaxation.Shape (compiledInput (guarded f))) (i : MenuIndex f) (c : ClassRelaxation.Color) :
    c ∈ CanonicalResidual.ChoiceCapacity.Transversal.Deficit.HallProbe.colors
      (compiledInput (guarded f)) (compiledRowEquiv f i) ↔
      ∃ j : SlotIndex width i, Sum.inl (componentLabel (guarded f) (sourceChoice width i j)).2.1 = c := by
  let table := labelFrame (guarded f)
  let menus := liveMenus (guarded f)
  have along : c ∈ CanonicalResidual.ChoiceCapacity.Transversal.Deficit.HallProbe.colors
      (compiledInput (guarded f)) (compiledRowEquiv f i) ↔
      ∃ l ∈ menus[i.val], Sum.inl (ChoiceMatching.label table (siteChoices menus) (i.val,l)).2.1 = c :=
    labeledBoard_colors (table := table) (rows := menus) ok i c
  have equal (l : Literal Nat) :
      ChoiceMatching.label table (siteChoices menus) (i.val,l) =
        componentLabel (guarded f) (i.val,l) :=
    congrArg (fun a => ChoiceMatching.label table a (i.val,l)) (siteChoices_exact menus)
  have colEq (l : Literal Nat) :
      Sum.inl (ChoiceMatching.label table (siteChoices menus) (i.val,l)).2.1 =
        (Sum.inl (componentLabel (guarded f) (i.val,l)).2.1 : ClassRelaxation.Color) :=
    congrArg (fun x : Choice => Sum.inl x.2.1) (equal l)
  constructor
  · intro listed
    obtain ⟨l,used,label⟩ := along.mp listed
    have leads := (colEq l).symm.trans label
    obtain ⟨j,hj⟩ := (menu_option_iff width i l).mp used
    rw [hj] at leads
    exact ⟨j,leads⟩
  · rintro ⟨j,label⟩
    let l := (sourceChoice width i j).2
    exact along.mpr ⟨l,(menu_option_iff width i l).mpr ⟨j,rfl⟩,(colEq l).trans label⟩

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded.ComponentDeficit
