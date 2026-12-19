import ResidualChoiceCoveragePropagation
import ResidualChoiceSupportCoverageExamples

namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit.Coverage.Propagation

open ConflictTransversal ConflictTransversal.ClassRelaxation MaximumRepair Cslib.Logic.PL

private def survivorCNF : CNF Nat := [[(4,true),(6,true)],[(1,false),(5,true),(3,false)],[(1,false),(5,false)],[(2,true),(7,false)],[(4,true)],[(3,true),(6,false),(8,false)],[(1,true),(2,false),(4,false)],[(2,true),(7,true)],[(3,true),(8,true)]]

def survivorInput : Input := labeled survivorCNF

theorem survivor_shape : Shape survivorInput := by
  apply labeled_shape
  · simp [survivorCNF]
  · intro v
    by_cases range : v < 9
    · interval_cases v <;> decide +kernel
    · have vars : survivorCNF.vars = [4,6,1,5,3,1,5,2,7,4,3,6,8,1,2,4,2,7,3,8] := by decide +kernel
      rw [vars]
      have absent : v ∉ ([4,6,1,5,3,1,5,2,7,4,3,6,8,1,2,4,2,7,3,8] : List Nat) := by
        intro inside
        simp only [List.mem_cons,List.not_mem_nil,or_false] at inside
        omega
      rw [List.count_eq_zero.mpr absent]
      decide

private theorem survivor_separated : SeparateRows.Separated survivorInput := by
  have indexed : ((Coverage.endpoints survivorInput).map Prod.fst).Nodup := by decide +kernel
  intro v w same first second
  exact List.inj_on_of_nodup_map indexed
    ((Coverage.endpoints_exact v).mpr first) ((Coverage.endpoints_exact w).mpr second) same

set_option maxHeartbeats 5500000 in
set_option maxRecDepth 12288 in
private theorem survivor_core : HallProbe.Induced.CoreOnly survivorInput := by
  have all : HallProbe.fullCore survivorInput = List.range 9 := by decide +kernel
  intro i
  rw [all]
  exact List.mem_range.mpr i.isLt

private def mark (i j c : Nat) : Mark := (i,((i,j),Sum.inl c))

private def initial : Board :=
  [(mark 0 0 4,[0,4]),(mark 0 1 6,[0]),(mark 1 0 1,[1,2]),(mark 1 1 5,[1]),(mark 1 2 3,[1]),
   (mark 2 0 1,[2,1]),(mark 2 1 5,[2]),(mark 3 0 2,[3,7]),(mark 3 1 7,[3]),(mark 4 0 4,[4,0]),
   (mark 5 0 3,[5,8]),(mark 5 1 6,[5]),(mark 5 2 8,[5]),(mark 6 0 1,[6]),(mark 6 1 2,[6]),
   (mark 6 2 4,[6]),(mark 7 0 2,[7,3]),(mark 7 1 7,[7]),(mark 8 0 3,[8,5]),(mark 8 1 8,[8])]

def reduced : Board := initial.filter (fun e => e.1 != mark 6 2 4)

set_option maxHeartbeats 2700000 in
set_option maxRecDepth 10000 in
theorem live_survivor : live survivorInput = reduced := by
  have built : table survivorInput (marked survivorInput) = initial := by decide +kernel
  have round : step 9 initial = reduced := by decide +kernel
  have stops : step 9 reduced = reduced := by decide +kernel
  unfold live reduce
  rw [built]
  change (step 9)^[20] initial = reduced
  rw [show 20 = 19 + 1 by decide,Function.iterate_succ_apply,round,Function.iterate_fixed stops]

private theorem must_survivor : mandatory 9 reduced = [6] := by decide +kernel

def high : Targets OptionLabel := [mark 0 1 6,mark 1 0 1,mark 2 1 5,mark 3 1 7,mark 4 0 4,mark 5 0 3,mark 6 1 2,mark 8 1 8]

def full : Targets OptionLabel := [mark 0 0 4,mark 1 2 3,mark 2 1 5,mark 3 0 2,mark 5 1 6,mark 6 0 1,mark 7 1 7,mark 8 1 8]

set_option maxHeartbeats 5500000 in
set_option maxRecDepth 12288 in
theorem measured_survivor : measure survivorInput survivorInput.1.1.length = some 1 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 9000 in
theorem survivor_scores :
    admissible survivorInput high = true ∧ admissible survivorInput full = true ∧
      additive survivorInput high = 11 ∧ coverage survivorInput high = 8 ∧
      additive survivorInput full = 10 ∧ coverage survivorInput full = 9 := by
  simp only [admissible,verifyMaximum,measured_survivor,live_survivor,restricted]
  decide +kernel

private theorem checked_facts {ts : Targets OptionLabel}
    (yes : admissible survivorInput ts = true) :
    verifyTargets survivorInput ts = true ∧ ts.length = 8 ∧ ts ⊆ reduced.map Prod.fst ∧
      6 ∈ ts.map Prod.fst := by
  have pieces : verifyMaximum survivorInput ts = true ∧ restricted 9 reduced ts = true := by
    simp only [admissible,Bool.and_eq_true,live_survivor] at yes
    exact yes
  have rank : 1 = 9 - ts.length := by
    have check : (measure survivorInput survivorInput.1.1.length ==
        some (survivorInput.1.1.length - ts.length)) = true := by
      have pair : verifyTargets survivorInput ts = true ∧
          (measure survivorInput survivorInput.1.1.length ==
            some (survivorInput.1.1.length - ts.length)) = true := by
        simpa only [verifyMaximum,Bool.and_eq_true] using pieces.1
      exact pair.2
    have same := beq_iff_eq.mp check
    rw [measured_survivor] at same
    exact Option.some.inj same
  have rel := pieces.2
  simp only [restricted,must_survivor,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at rel
  exact ⟨verified_targets pieces.1,by omega,fun t ht => rel.1 t ht,rel.2 6 List.mem_cons_self⟩

private theorem sixth_match {ts : Targets OptionLabel}
    (kept : ts ⊆ reduced.map Prod.fst) (forced : 6 ∈ ts.map Prod.fst) :
    mark 6 0 1 ∈ ts ∨ mark 6 1 2 ∈ ts := by
  obtain ⟨t,used,atSix⟩ := List.mem_map.mp forced
  have tests : ((reduced.map Prod.fst).filter (fun t => t.1 == 6)) =
      [mark 6 0 1,mark 6 1 2] := by decide +kernel
  have options : t ∈ ([mark 6 0 1,mark 6 1 2] : List Mark) :=
    tests ▸ List.mem_filter.mpr ⟨kept used,beq_iff_eq.mpr atSix⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at options
  exact options.elim (fun h => Or.inl (h ▸ used)) (fun h => Or.inr (h ▸ used))

private theorem no_color_duplicate {ts : Targets OptionLabel}
    (valid : verifyTargets survivorInput ts = true) {a b : Mark}
    (chosen : a ∈ ts) (same : b.2.2 = a.2.2) (different : b ≠ a) :
    b ∉ ts :=
  fun hb => different (List.inj_on_of_nodup_map (verifyTargets_exact.mp valid).2.1 hb chosen same)

private theorem no_bonus_for_single {ts : Targets OptionLabel}
    (valid : verifyTargets survivorInput ts = true) {a b : Mark}
    (chosen : a ∈ ts) (one : (support survivorInput a).length = 1)
    (used : b ∈ ts) (two : (support survivorInput b).length = 2) : b.2.2 ≠ a.2.2 := by
  intro same
  have equal := List.inj_on_of_nodup_map (verifyTargets_exact.mp valid).2.1 used chosen same
  rw [equal,one] at two
  contradiction

private theorem bonus_colors {t : Mark} (listed : t ∈ marked survivorInput)
    (two : (support survivorInput t).length = 2) :
    t.2.2 ∈ ([Sum.inl 1,Sum.inl 2,Sum.inl 3,Sum.inl 4] : List Color) := by
  have tests : (marked survivorInput).all (fun x => (support survivorInput x).length != 2 ||
      ([Sum.inl 1,Sum.inl 2,Sum.inl 3,Sum.inl 4] : List Color).contains x.2.2) = true := by
    decide +kernel
  have check := List.all_eq_true.mp tests t listed
  simpa only [two,bne_self_eq_false,Bool.false_or,List.contains_iff_mem] using check

theorem survivor_upper {ts : Targets OptionLabel} (yes : admissible survivorInput ts = true) :
    additive survivorInput ts ≤ 11 := by
  obtain ⟨valid,size,kept,forced⟩ := checked_facts yes
  have offered := (verifyTargets_exact.mp valid).2.2
  rcases sixth_match kept forced with first | second
  · have one : (support survivorInput (mark 6 0 1)).length = 1 := by decide +kernel
    have upper := additive_le_base_plus survivor_shape valid [Sum.inl 2,Sum.inl 3,Sum.inl 4] (by
      intro t used two
      have allowed := bonus_colors (offered t used) two
      have off := no_bonus_for_single valid first one used two
      change t.2.2 ≠ Sum.inl 1 at off
      simp only [List.mem_cons,List.not_mem_nil,or_false] at allowed ⊢
      tauto)
    simpa [size] using upper
  · have one : (support survivorInput (mark 6 1 2)).length = 1 := by decide +kernel
    have upper := additive_le_base_plus survivor_shape valid [Sum.inl 1,Sum.inl 3,Sum.inl 4] (by
      intro t used two
      have allowed := bonus_colors (offered t used) two
      have off := no_bonus_for_single valid second one used two
      change t.2.2 ≠ Sum.inl 2 at off
      simp only [List.mem_cons,List.not_mem_nil,or_false] at allowed ⊢
      tauto)
    simpa [size] using upper

private def coverers (r : Nat) : List Mark :=
  (marked survivorInput).filter (fun t => (support survivorInput t).contains r)

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 9000 in
private theorem coverer_data :
    coverers 1 = [mark 1 0 1,mark 1 1 5,mark 1 2 3,mark 2 0 1] ∧
      coverers 2 = [mark 1 0 1,mark 2 0 1,mark 2 1 5] ∧
      coverers 3 = [mark 3 0 2,mark 3 1 7,mark 7 0 2] ∧
      coverers 7 = [mark 3 0 2,mark 7 0 2,mark 7 1 7] := by
  exact ⟨beq_iff_eq.mp (by decide +kernel),beq_iff_eq.mp (by decide +kernel),
    beq_iff_eq.mp (by decide +kernel),beq_iff_eq.mp (by decide +kernel)⟩

private theorem full_contains {ts : Targets OptionLabel}
    (valid : verifyTargets survivorInput ts = true) (all : coverage survivorInput ts = 9)
    (r : Nat) (inside : r < 9) :
    ∃ t ∈ ts, t ∈ coverers r := by
  have rows := (localCheck_iff_range_subset survivorInput ts).mp
    ((coverage_exact survivor_shape valid).mpr all)
  obtain ⟨t,used,hit⟩ := List.mem_flatMap.mp (rows (List.mem_range.mpr inside))
  exact ⟨t,used,List.mem_filter.mpr ⟨(verifyTargets_exact.mp valid).2.2 t used,List.contains_iff_mem.mpr hit⟩⟩

private theorem full_chooses_first {ts : Targets OptionLabel}
    (valid : verifyTargets survivorInput ts = true) (all : coverage survivorInput ts = 9)
    (options : mark 6 0 1 ∈ ts ∨ mark 6 1 2 ∈ ts) : mark 6 0 1 ∈ ts := by
  rcases options with first | second
  · exact first
  · exfalso
    have noA := no_color_duplicate valid second (b := mark 3 0 2) (by decide) (by decide)
    have noB := no_color_duplicate valid second (b := mark 7 0 2) (by decide) (by decide)
    obtain ⟨a,ha,atThree⟩ := full_contains valid all 3 (by decide)
    obtain ⟨b,hb,atSeven⟩ := full_contains valid all 7 (by decide)
    rw [coverer_data.2.2.1] at atThree
    rw [coverer_data.2.2.2] at atSeven
    simp only [List.mem_cons,List.not_mem_nil,or_false] at atThree atSeven
    have firstWire : mark 3 1 7 ∈ ts := by
      rcases atThree with h | h | h
      · exact (noA (h ▸ ha)).elim
      · exact h ▸ ha
      · exact (noB (h ▸ ha)).elim
    have secondWire : mark 7 1 7 ∈ ts := by
      rcases atSeven with h | h | h
      · exact (noA (h ▸ hb)).elim
      · exact (noB (h ▸ hb)).elim
      · exact h ▸ hb
    exact no_color_duplicate valid firstWire (by decide) (by decide) secondWire

private theorem full_third_color {ts : Targets OptionLabel}
    (valid : verifyTargets survivorInput ts = true) (all : coverage survivorInput ts = 9)
    (first : mark 6 0 1 ∈ ts) : mark 1 2 3 ∈ ts := by
  have noA := no_color_duplicate valid first (b := mark 1 0 1) (by decide) (by decide)
  have noB := no_color_duplicate valid first (b := mark 2 0 1) (by decide) (by decide)
  obtain ⟨a,ha,atTwo⟩ := full_contains valid all 2 (by decide)
  rw [coverer_data.2.1] at atTwo
  simp only [List.mem_cons,List.not_mem_nil,or_false] at atTwo
  have fifth : mark 2 1 5 ∈ ts := by
    rcases atTwo with h | h | h
    · exact (noA (h ▸ ha)).elim
    · exact (noB (h ▸ ha)).elim
    · exact h ▸ ha
  have noFive := no_color_duplicate valid fifth (b := mark 1 1 5) (by decide) (by decide)
  obtain ⟨b,hb,atOne⟩ := full_contains valid all 1 (by decide)
  rw [coverer_data.1] at atOne
  simp only [List.mem_cons,List.not_mem_nil,or_false] at atOne
  rcases atOne with h | h | h | h
  · exact (noA (h ▸ hb)).elim
  · exact (noFive (h ▸ hb)).elim
  · exact h ▸ hb
  · exact (noB (h ▸ hb)).elim

theorem full_cover_upper {ts : Targets OptionLabel}
    (yes : admissible survivorInput ts = true) (all : coverage survivorInput ts = 9) :
    additive survivorInput ts ≤ 10 := by
  obtain ⟨valid,size,kept,forced⟩ := checked_facts yes
  have first := full_chooses_first valid all (sixth_match kept forced)
  have third := full_third_color valid all first
  have oneFirst : (support survivorInput (mark 6 0 1)).length = 1 := by decide +kernel
  have oneThird : (support survivorInput (mark 1 2 3)).length = 1 := by decide +kernel
  have offered := (verifyTargets_exact.mp valid).2.2
  have upper := additive_le_base_plus survivor_shape valid [Sum.inl 2,Sum.inl 4] (by
    intro t used two
    have allowed := bonus_colors (offered t used) two
    have offFirst := no_bonus_for_single valid first oneFirst used two
    have offThird := no_bonus_for_single valid third oneThird used two
    change t.2.2 ≠ Sum.inl 1 at offFirst
    change t.2.2 ≠ Sum.inl 3 at offThird
    simp only [List.mem_cons,List.not_mem_nil,or_false] at allowed ⊢
    tauto)
  simpa [size] using upper

theorem all_additive_maximizers_still_fail :
    Shape survivorInput ∧ SeparateRows.Separated survivorInput ∧ HallProbe.Induced.CoreOnly survivorInput ∧
      HasTransversal survivorInput.1 ∧ (∃ t, admissible survivorInput t = true ∧ additive survivorInput t = 11) ∧
      ∀ ts, admissible survivorInput ts = true → additive survivorInput ts = 11 →
        coverage survivorInput ts ≤ 8 := by
  obtain ⟨top,good,score,_,_,covers⟩ := survivor_scores
  have answer : reducedCertificate survivorInput full = true := by
    simp [reducedCertificate,good,covers,show survivorInput.1.1.length = 9 from rfl]
  refine ⟨survivor_shape,survivor_separated,survivor_core,
    (reducedCertificate_iff_exists survivor_shape).mpr ⟨full,answer⟩,⟨high,top,score⟩,?_⟩
  intro ts yes additiveTop
  have le : coverage survivorInput ts ≤ 9 :=
    coverage_le_rows survivor_shape (checked_facts yes).1
  by_contra large
  have all : coverage survivorInput ts = 9 := by omega
  have upper := full_cover_upper yes all
  omega


set_option maxHeartbeats 3500000 in
set_option maxRecDepth 8192 in
theorem earlier_high_score_is_removed :
    admissible Coverage.strictInput Coverage.high = false ∧
      reducedCertificate Coverage.strictInput Coverage.full = true := by
  let initialTable := table Coverage.strictInput (marked Coverage.strictInput)
  have initialSize : initialTable.length = 10 := by decide +kernel
  have retained : List.Sublist (live Coverage.strictInput) (step 5 initialTable) := by
    change List.Sublist ((step 5)^[initialTable.length] initialTable) (step 5 initialTable)
    rw [initialSize,show 10 = 9 + 1 by decide,Function.iterate_succ_apply]
    exact iterate_sublist 5 (step 5 initialTable) 9
  have excluded : mark 0 0 1 ∉ (step 5 initialTable).map Prod.fst := by decide +kernel
  have highUses : mark 0 0 1 ∈ Coverage.high := by decide +kernel
  constructor
  · apply Bool.eq_false_iff.mpr
    intro yes
    have gates : verifyMaximum Coverage.strictInput Coverage.high = true ∧
        restricted 5 (live Coverage.strictInput) Coverage.high = true := by
      simpa only [admissible,Bool.and_eq_true,show Coverage.strictInput.1.1.length = 5 from rfl] using yes
    have remains : Coverage.high.all ((live Coverage.strictInput).map Prod.fst).contains = true := by
      have checks : Coverage.high.all ((live Coverage.strictInput).map Prod.fst).contains = true ∧
          (mandatory 5 (live Coverage.strictInput)).all (Coverage.high.map Prod.fst).contains = true := by
        simpa only [restricted,Bool.and_eq_true] using gates.2
      exact checks.1
    exact excluded ((retained.map Prod.fst).subset
      (List.contains_iff_mem.mp (List.all_eq_true.mp remains _ highUses)))
  · obtain ⟨_,ok,_,_,_,fullScore⟩ := Coverage.strict_control_scores
    rw [reducedCertificate_same Coverage.fixture_shape]
    simp [Coverage.certifies,ok,fullScore,show Coverage.strictInput.1.1.length = 5 from rfl]

end CanonicalResidual.ChoiceCapacity.Transversal.Deficit.Coverage.Propagation
