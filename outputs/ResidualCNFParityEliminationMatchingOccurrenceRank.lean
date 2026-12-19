import ResidualCNFParityEliminationMatchingOccurrenceLabels

/-! Compute the matching rank of the actual compiled parity image by transporting
the distinct reserved cycle rows, rather than by evaluating the matching program. -/
namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded.ComponentDeficit

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ConflictTransversal
open CanonicalResidual.ChoiceCapacity CanonicalResidual.ChoiceCapacity.Transversal
open CanonicalResidual.ChoiceCapacity.Transversal.Deficit

set_option maxHeartbeats 3000000
set_option maxRecDepth 12500

theorem guarded_matching_rank {f : CNF Nat} (width : WidthThree f)
    (cap : ∀ v, f.vars.count v ≤ 3) (distinct : DistinctClauseNames f) (both : BothSigns f)
    (reserved : HasRowReservation f) (ok : ClassRelaxation.Shape (compiledInput (guarded f)))
    (m : Matching (system (compiledInput (guarded f)) ok))
    (largest : ∀ other : Matching (system (compiledInput (guarded f)) ok), other.colors.card ≤ m.colors.card) :
    m.colors.card = f.numVars := by
  classical
  let X := f.vars.toFinset
  let q := compiledInput (guarded f)
  obtain ⟨r,resDistinct,reservedLit⟩ := reserved
  have lift (x : X) : ∃ i : MenuIndex f, ∃ j : SlotIndex width i,
      sourceRow width i = r x ∧ sourceLit width i j = (x.val,false) :=
    literal_lift width (r x) (reservedLit x)
  choose i j reads lit using lift
  let col (x : X) : ClassRelaxation.Color :=
    Sum.inl (componentLabel (guarded f) (sourceChoice width (i x) (j x))).2.1
  let row (x : X) : CompiledIndex f := compiledRowEquiv f (i x)
  have injCol : Function.Injective col := by
    intro a b eq
    apply Subtype.ext
    have nameEq := congrArg (variableAt f) (Sum.inl.inj eq)
    have ra := source_label_decodes width (i a) (j a)
    have rb := source_label_decodes width (i b) (j b)
    rw [lit] at ra rb
    exact ra.symm.trans (nameEq.trans rb)
  have injRow : Function.Injective row := by
    intro a b eq
    have eqMenu := (compiledRowEquiv f).injective eq
    exact resDistinct ((reads a).symm.trans ((congrArg (sourceRow width) eqMenu).trans (reads b)))
  have seen (x : X) : col x ∈ HallProbe.colors q (row x) :=
    (compiled_color_iff width ok (i x) (col x)).mpr ⟨j x,rfl⟩
  let palette := Finset.univ.image col
  have paletteSize : palette.card = f.numVars := by
    rw [show palette = Finset.univ.image col from rfl,Finset.card_image_of_injective _ injCol]
    simp [X,CNF.numVars]
  have paletteCovers {c : ClassRelaxation.Color} {idx : At q} (used : c ∈ HallProbe.colors q idx) : c ∈ palette := by
    let here := (compiledRowEquiv f).symm idx
    have read : compiledRowEquiv f here = idx := (compiledRowEquiv f).apply_symm_apply _
    obtain ⟨slot,lab⟩ := (compiled_color_iff width ok here c).mp (read.symm ▸ used)
    let v : Nat := (sourceLit width here slot).1
    have haveVar : v ∈ f.vars :=
      CNF.mem_vars.mpr ⟨_,List.getElem_mem (sourceRow width here).isLt,_,List.getElem_mem slot.isLt⟩
    let picked : X := ⟨v,List.mem_toFinset.mpr haveVar⟩
    have names : (sourceLit width (i picked) (j picked)).1 = (sourceLit width here slot).1 := by
      rw [lit]
    have equal := source_same_label width cap distinct both
      (i := i picked) (q := here) (j := j picked) (k := slot) names
    exact Finset.mem_image.mpr ⟨picked,Finset.mem_univ _,(congrArg (fun c : CanonicalResidual.ProjectionWidth.ChoicePair.Choice =>
      (Sum.inl c.2.1 : ClassRelaxation.Color)) equal).trans lab⟩
  have bound : m.colors ⊆ palette := by
    intro c hc
    let member : {c // c ∈ m.colors} := ⟨c,hc⟩
    have offered := HallProbe.offered_color ok (m.row member) (m.offered member)
    have equal := m.correct member
    change (m.option member).2 = c at equal
    exact paletteCovers (equal ▸ offered)
  have inverse (c : {c // c ∈ palette}) : ∃ x : X, col x = c.val := by
    obtain ⟨x,_,eq⟩ := Finset.mem_image.mp c.property
    exact ⟨x,eq⟩
  let decode (c : {c // c ∈ palette}) := (inverse c).choose
  have decodeSpec (c : {c // c ∈ palette}) : col (decode c) = c.val := (inverse c).choose_spec
  have allowed (c : {c // c ∈ palette}) : c.val ∈ HallProbe.colors q (row (decode c)) :=
    decodeSpec c ▸ seen (decode c)
  have select (c : {c // c ∈ palette}) :
      ∃ x, (system q ok).offers (row (decode c)) x ∧ (system q ok).color x = c.val := by
    obtain ⟨x,listed,label⟩ := List.mem_map.mp (List.mem_toFinset.mp (allowed c))
    exact ⟨x,(menu_exact ok _ x).mp listed,label⟩
  let maximumWitness : Matching (system q ok) :=
    ⟨palette,row ∘ decode,fun c => (select c).choose,
      fun a b eq => Subtype.ext ((decodeSpec a).symm.trans
        ((congrArg col (injRow eq)).trans (decodeSpec b))),
      fun c => (select c).choose_spec.1,fun c => (select c).choose_spec.2⟩
  exact paletteSize ▸ le_antisymm (Finset.card_le_card bound) (largest maximumWitness)

theorem boundedImage_deficit_eq_source_rows {f : CNF Nat} (width : WidthThree f)
    (repeated : RepeatedNames f) (k : Nat) :
    (deficitProbe k (boundedImage f)).isSome = decide (f.length ≤ k) := by
  obtain ⟨ok,m,largest,out⟩ := boundedImage_deficit_complete f k
  have rank := guarded_matching_rank (split_bounds f).1 (split_bounds f).2
    (split_distinct_clause_names width repeated) (split_both_signs width)
    (split_row_reservation width) ok m largest
  have size := guarded_menus_count (split_bounds f).1
  change (liveMenus (boundedImage f)).length = (toThreeSATThree f).length at size
  rw [size,length_toThreeSATThree f width,rank,split_numVars width,Nat.add_sub_cancel] at out
  exact out

theorem repeated_source_cap_exact {f : CNF Nat} (width : WidthThree f)
    (repeated : RepeatedNames f) (k : Nat) :
    (solveThreeSATAtDeficit k f).isSome = decide (f.length ≤ k) :=
  boundedImage_deficit_eq_source_rows width repeated k

theorem repeatRows_deficit_exact {f : CNF Nat} (width : WidthThree f) (k : Nat) :
    (solveThreeSATAtDeficit k (repeatRows f)).isSome = decide (2 * f.length ≤ k) := by
  rw [repeated_source_cap_exact (repeatRows_width width) (repeatRows_repeated f),repeatRows,List.length_append]
  have size : f.length + f.length = 2 * f.length := by omega
  rw [size]

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded.ComponentDeficit
