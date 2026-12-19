import ResidualChoiceConditionalMatching
import ResidualChoiceCoveragePropagationExamples

namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit.Coverage.ConditionalMatching

open ConflictTransversal ConflictTransversal.ClassRelaxation MaximumRepair Cslib.Logic.PL
open Propagation (Board Entry table mandatory)
open SemanticSupport.ChoiceMatching (Choice Lists Matchable decideMatch_exact)

private def mark (i j c : Nat) : Mark := (i,((i,j),Sum.inl c))

private theorem equal_singletons_fail {n d : Nat} {bs : Board} {required : List Nat} {a b : Fin n}
    {y : Choice} (separate : a ≠ b)
    (one : paddedRow d bs required a.val = [y]) (two : paddedRow d bs required b.val = [y]) :
    ¬ Matchable (matrix n d bs required) := by
  intro fits
  obtain ⟨f,inj,allowed⟩ := matrix_matches.mp fits
  have hitA := List.mem_singleton.mp (one ▸ allowed a)
  have hitB := List.mem_singleton.mp (two ▸ allowed b)
  exact separate (inj (hitA.trans hitB.symm))

private def oldBad : Entry := (mark 6 1 2,[6])

theorem nine_single_row_passes_joint_fails :
    Propagation.survives 9 Propagation.reduced oldBad = true ∧
      probe 9 1 Propagation.reduced oldBad = false := by
  constructor
  · decide +kernel
  · apply Bool.eq_false_iff.mpr
    intro yes
    have one : paddedRow 1 (conditioned Propagation.reduced oldBad) (forced 9 Propagation.reduced oldBad) 3 =
        [code (Sum.inl 7)] := by decide +kernel
    have two : paddedRow 1 (conditioned Propagation.reduced oldBad) (forced 9 Propagation.reduced oldBad) 7 =
        [code (Sum.inl 7)] := by decide +kernel
    exact equal_singletons_fail (a := (3 : Fin 9)) (b := (7 : Fin 9))
      (by decide) one two (decideMatch_exact _ |>.mp yes)

set_option maxRecDepth 4096 in
theorem nine_witnesses_separated :
    admissible Propagation.survivorInput Propagation.high = false ∧
      reducedCertificate Propagation.survivorInput Propagation.full = true := by
  have size : Propagation.reduced.length = 19 := by decide +kernel
  have needed : deficit Propagation.survivorInput = 1 := by
    simp [deficit,Propagation.measured_survivor]
  have liveFirst : List.Sublist (live Propagation.survivorInput) (step 9 1 Propagation.reduced) := by
    unfold live reduce
    rw [Propagation.live_survivor,needed,size]
    change List.Sublist ((step 9 1)^[19] Propagation.reduced) (step 9 1 Propagation.reduced)
    rw [show 19 = 18 + 1 by decide,Function.iterate_succ_apply]
    exact iterate_sublist 9 1 (step 9 1 Propagation.reduced) 18
  have exactEntry : ∀ a : Entry, a ∈ Propagation.reduced → a.1 = mark 6 1 2 → a = oldBad := by
    have found : Propagation.reduced.filter (fun e => e.1 == mark 6 1 2) = [oldBad] := by decide +kernel
    intro a seen same
    have member : a ∈ Propagation.reduced.filter (fun e => e.1 == mark 6 1 2) :=
      List.mem_filter.mpr ⟨seen,beq_iff_eq.mpr same⟩
    rw [found] at member
    exact List.mem_singleton.mp member
  constructor
  · apply Bool.eq_false_iff.mpr
    intro yes
    have gate : verifyMaximum Propagation.survivorInput Propagation.high = true ∧
        Propagation.restricted 9 (live Propagation.survivorInput) Propagation.high = true := by
      simpa only [admissible,Bool.and_eq_true,show Propagation.survivorInput.1.1.length = 9 from rfl] using yes
    have present : Propagation.high.all ((live Propagation.survivorInput).map Prod.fst).contains = true := by
      have both := gate.2
      rw [Propagation.restricted,Bool.and_eq_true] at both
      exact both.1
    have usedHigh : mark 6 1 2 ∈ Propagation.high := by decide +kernel
    obtain ⟨a,seen,same⟩ := List.mem_map.mp
      (List.contains_iff_mem.mp (List.all_eq_true.mp present _ usedHigh))
    obtain ⟨within,check⟩ := List.mem_filter.mp (liveFirst.subset seen)
    rw [exactEntry a within same,nine_single_row_passes_joint_fails.2] at check
    contradiction
  · rw [reducedCertificate_same Propagation.survivor_shape]
    have valid : verifyMaximum Propagation.survivorInput Propagation.full = true := by
      have accepted := Propagation.survivor_scores.2.1
      unfold Propagation.admissible at accepted
      rw [Bool.and_eq_true] at accepted
      exact accepted.1
    unfold Coverage.certifies
    rw [valid,Propagation.survivor_scores.2.2.2.2.2,
      show Propagation.survivorInput.1.1.length = 9 from rfl]
    rfl

private def checkWitness (rows : Lists) (labels : List Choice) : Bool :=
  (labels.length == rows.length) && distinctList labels &&
    (rows.zip labels).all (fun p => p.1.contains p.2)

private theorem checkWitness_sound {rows : Lists} {labels : List Choice}
    (yes : checkWitness rows labels = true) : Matchable rows := by
  have both : (labels.length = rows.length ∧ labels.Nodup) ∧
      ∀ p ∈ rows.zip labels, p.2 ∈ p.1 := by
    simpa only [checkWitness,Bool.and_eq_true,beq_iff_eq,distinctList,List.nodup_iff_length_dedup_eq,
      List.all_eq_true,List.contains_iff_mem] using yes
  let pick (i : Fin rows.length) := labels[i.val]'(both.1.1.symm ▸ i.isLt)
  refine ⟨pick,fun i j same => Fin.ext (both.1.2.eq_of_getElem_eq _ _ same),?_⟩
  intro i
  have inside : i.val < (rows.zip labels).length := by simp [List.length_zip,both.1.1,i.isLt]
  have inZip : (rows[i.val],pick i) ∈ rows.zip labels := by
    simpa only [List.getElem_zip] using (List.getElem_mem (l := rows.zip labels) inside)
  exact both.2 _ inZip

private def escapeCNF : CNF Nat := [[(3,false),(1,false),(7,false)],[(4,false),(2,false)],[(1,true),(8,true)],[(2,true),(8,false)],[(1,true),(6,true)],[(4,true),(3,true)],[(9,true),(5,false)],[(2,true),(9,false)],[(4,false),(6,false),(5,true)],[(3,false),(7,true)]]

private def escapeInput : Input := labeled escapeCNF

private theorem escape_shape : Shape escapeInput := by
  apply labeled_shape
  · simp [escapeCNF]
  · intro c
    by_cases finite : c < 10
    · interval_cases c <;> decide +kernel
    · have vars : escapeCNF.vars = [3,1,7,4,2,1,8,2,8,1,6,4,3,9,5,2,9,4,6,5,3,7] := by decide +kernel
      rw [vars]
      have absent : c ∉ ([3,1,7,4,2,1,8,2,8,1,6,4,3,9,5,2,9,4,6,5,3,7] : List Nat) := by
        intro seen
        simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
        omega
      rw [List.count_eq_zero.mpr absent]
      decide

private theorem escape_separated : SeparateRows.Separated escapeInput := by
  have rows : ((Coverage.endpoints escapeInput).map Prod.fst).Nodup := by decide +kernel
  intro v w same first second
  exact List.inj_on_of_nodup_map rows
    ((Coverage.endpoints_exact v).mpr first) ((Coverage.endpoints_exact w).mpr second) same

private def escapeBoard : Board :=
  [(mark 0 0 3,[0,9]),(mark 0 1 1,[0]),(mark 0 2 7,[0]),(mark 1 0 4,[1,8]),(mark 1 1 2,[1]),
   (mark 2 0 1,[2,4]),(mark 2 1 8,[2]),(mark 3 0 2,[3,7]),(mark 3 1 8,[3]),(mark 4 0 1,[4,2]),
   (mark 4 1 6,[4]),(mark 5 0 4,[5]),(mark 5 1 3,[5]),(mark 6 0 9,[6]),(mark 6 1 5,[6]),
   (mark 7 0 2,[7,3]),(mark 7 1 9,[7]),(mark 8 0 4,[8,1]),(mark 8 1 6,[8]),(mark 8 2 5,[8]),
   (mark 9 0 3,[9,0]),(mark 9 1 7,[9])]

private def escapeHigh : Targets OptionLabel := [mark 0 0 3,mark 2 0 1,mark 3 1 8,mark 4 1 6,mark 5 0 4,mark 6 0 9,mark 7 0 2,mark 8 2 5,mark 9 1 7]

private def escapeFull : Targets OptionLabel := [mark 0 0 3,mark 1 1 2,mark 2 0 1,mark 3 1 8,mark 5 0 4,mark 6 1 5,mark 7 1 9,mark 8 1 6,mark 9 1 7]

private theorem full_verified : verifyTargets escapeInput escapeFull = true := by decide +kernel

private theorem measured_escape : measure escapeInput escapeInput.1.1.length = some 1 := by
  obtain ⟨m,_,size⟩ := decoded_matching escape_shape full_verified
  have count : m.colors.card = 9 := size
  let colors := (escapeInput.2.map Prod.snd).toFinset
  have palette : colors.card = 9 := by decide +kernel
  have largest (other : Matching (system escapeInput escape_shape)) : other.colors.card ≤ m.colors.card := by
    have subset : other.colors ⊆ colors := by
      intro c used
      let key : {c // c ∈ other.colors} := ⟨c,used⟩
      exact List.mem_toFinset.mpr (List.mem_map.mpr
        ⟨other.option key,(other.offered key).2.1,other.correct key⟩)
    simpa only [palette,count] using Finset.card_le_card subset
  rw [measure_exact escape_shape m largest _]
  simp [count,show escapeInput.1.1.length = 10 from rfl]

private def token (c : Nat) : Choice := if c = 0 then ticket 0 else code (Sum.inl c)

private def probeWitnesses : List (List Nat) :=
  [[3,0,8,2,1,4,5,9,6,7],[1,2,8,0,6,3,5,9,4,7],[7,0,8,2,1,4,5,9,6,3],[1,4,0,8,6,3,9,2,5,7],
   [7,2,0,8,1,4,5,9,6,3],[7,2,1,8,0,4,5,9,6,3],[7,2,8,0,1,4,5,9,6,3],[7,0,8,2,1,4,5,9,6,3],
   [7,2,0,8,1,4,5,9,6,3],[7,2,0,8,1,4,5,9,6,3],[7,0,1,8,6,4,9,2,5,3],[7,2,8,0,1,4,5,9,6,3],
   [1,4,8,2,0,3,5,9,6,7],[7,2,1,8,6,4,9,0,5,3],[7,2,8,0,1,4,5,9,6,3],[7,0,1,8,6,4,9,2,5,3],
   [7,0,8,2,1,4,5,9,6,3],[1,0,8,2,6,3,5,9,4,7],[7,2,1,8,0,4,5,9,6,3],[7,2,1,8,6,4,9,0,5,3],
   [7,0,8,2,1,4,5,9,6,3],[1,2,8,0,6,3,5,9,4,7]]

private def deletionWitnesses : List (List Nat) :=
  [[0,2,1,8,6,3,5,9,4,7],[7,0,8,2,1,4,5,9,6,3],[7,2,0,8,1,4,5,9,6,3],[7,2,8,0,1,4,5,9,6,3],
   [7,2,1,8,0,4,5,9,6,3],[7,2,1,8,6,0,5,9,4,3],[7,2,1,8,6,4,0,9,5,3],[7,2,1,8,6,4,9,0,5,3],
   [7,2,1,8,6,4,5,9,0,3],[7,2,1,8,6,3,5,9,4,0]]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12288 in
private theorem escape_core : HallProbe.Induced.CoreOnly escapeInput := by
  have checks : ((List.range 10).zip deletionWitnesses).all (fun p =>
      checkWitness (HallProbe.replaced escapeInput 0 p.1) (p.2.map token)) = true := by
    decide +kernel
  have indices : (((List.range 10).zip deletionWitnesses).map Prod.fst) = List.range 10 := by decide +kernel
  intro i
  have member : i.val ∈ List.range 10 := List.mem_range.mpr i.isLt
  have paired : i.val ∈ ((List.range 10).zip deletionWitnesses).map Prod.fst := indices.symm ▸ member
  obtain ⟨p,used,same⟩ := List.mem_map.mp paired
  have check := checkWitness_sound (List.all_eq_true.mp checks p used)
  unfold HallProbe.fullCore
  rw [measured_escape]
  change i.val ∈ HallProbe.core escapeInput 1
  simp only [HallProbe.core,Nat.one_ne_zero,ite_false,List.mem_filter,Nat.sub_self]
  exact ⟨member,(decideMatch_exact _).mpr (same ▸ check)⟩

set_option maxHeartbeats 5500000 in
set_option maxRecDepth 12288 in
private theorem escape_fixed : step 10 1 escapeBoard = escapeBoard := by
  have witnesses : (escapeBoard.zip probeWitnesses).all (fun p =>
      checkWitness (matrix 10 1 (conditioned escapeBoard p.1) (forced 10 escapeBoard p.1))
        (p.2.map token)) = true := by decide +kernel
  have known : (escapeBoard.zip probeWitnesses).map Prod.fst = escapeBoard := by decide +kernel
  apply List.filter_eq_self.mpr
  intro a listed
  obtain ⟨p,used,same⟩ := List.mem_map.mp (known.symm ▸ listed)
  have check := checkWitness_sound (List.all_eq_true.mp witnesses p used)
  rw [probe,decideMatch_exact,← same]
  exact check

private theorem live_escape : live escapeInput = escapeBoard := by
  have honest : ∀ e ∈ escapeBoard, e.1.1 ∈ e.2 := by
    have h : escapeBoard.all (fun e => e.2.contains e.1.1) = true := by decide +kernel
    exact fun e seen => List.contains_iff_mem.mp (List.all_eq_true.mp h e seen)
  have oldFixed : Propagation.step 10 escapeBoard = escapeBoard := by
    apply List.filter_eq_self.mpr
    intro e seen
    have passed := List.filter_eq_self.mp escape_fixed e seen
    exact probe_implies_survives honest passed
  have built : table escapeInput (marked escapeInput) = escapeBoard := by decide +kernel
  have old : Propagation.live escapeInput = escapeBoard := by
    unfold Propagation.live Propagation.reduce
    rw [built]
    change (Propagation.step 10)^[escapeBoard.length] escapeBoard = escapeBoard
    exact Function.iterate_fixed oldFixed _
  have k : deficit escapeInput = 1 := by simp [deficit,measured_escape]
  unfold live reduce
  rw [old,k]
  change (step 10 1)^[escapeBoard.length] escapeBoard = escapeBoard
  exact Function.iterate_fixed escape_fixed _

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 9000 in
theorem ten_scores :
    admissible escapeInput escapeHigh = true ∧ admissible escapeInput escapeFull = true ∧
      additive escapeInput escapeHigh = 12 ∧ coverage escapeInput escapeHigh = 9 ∧
      additive escapeInput escapeFull = 11 ∧ coverage escapeInput escapeFull = 10 := by
  simp only [admissible,verifyMaximum,measured_escape,live_escape,Propagation.restricted]
  decide +kernel

private theorem escape_facts {ts : Targets OptionLabel} (yes : admissible escapeInput ts = true) :
    verifyTargets escapeInput ts = true ∧ ts.length = 9 ∧ (mark 5 0 4 ∈ ts ∨ mark 5 1 3 ∈ ts) := by
  have pair : verifyMaximum escapeInput ts = true ∧ Propagation.restricted 10 escapeBoard ts = true := by
    simp only [admissible,Bool.and_eq_true,live_escape] at yes
    exact yes
  have rank : 1 = 10 - ts.length := by
    have facts : verifyTargets escapeInput ts = true ∧
        (measure escapeInput escapeInput.1.1.length == some (escapeInput.1.1.length - ts.length)) = true := by
      simpa only [verifyMaximum,Bool.and_eq_true] using pair.1
    have eq := beq_iff_eq.mp facts.2
    rw [measured_escape] at eq
    exact Option.some.inj eq
  have required : mandatory 10 escapeBoard = [5,6] := by decide +kernel
  have restrictions := pair.2
  simp only [Propagation.restricted,required,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at restrictions
  obtain ⟨t,stored,row⟩ := List.mem_map.mp (restrictions.2 5 List.mem_cons_self)
  have options : (escapeBoard.map Prod.fst).filter (fun e => e.1 == 5) = [mark 5 0 4,mark 5 1 3] := by
    have h : ((escapeBoard.map Prod.fst).filter (fun e => e.1 == 5) == [mark 5 0 4,mark 5 1 3]) = true := by
      decide +kernel
    exact beq_iff_eq.mp h
  have there : t ∈ [mark 5 0 4,mark 5 1 3] :=
    options ▸ List.mem_filter.mpr ⟨restrictions.1 t stored,beq_iff_eq.mpr row⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at there
  exact ⟨verified_targets pair.1,by omega,there.elim (fun h => Or.inl (h ▸ stored)) (fun h => Or.inr (h ▸ stored))⟩

private theorem bonus_colors {t : Mark} (used : t ∈ marked escapeInput) (two : (support escapeInput t).length = 2) :
    t.2.2 ∈ ([Sum.inl 1,Sum.inl 2,Sum.inl 3,Sum.inl 4] : List Color) := by
  have checks : (marked escapeInput).all (fun x => (support escapeInput x).length != 2 ||
      ([Sum.inl 1,Sum.inl 2,Sum.inl 3,Sum.inl 4] : List Color).contains x.2.2) = true := by decide +kernel
  have facts := List.all_eq_true.mp checks t used
  simpa only [two,bne_self_eq_false,Bool.false_or,List.contains_iff_mem] using facts

private theorem no_other_color {ts : Targets OptionLabel} (valid : verifyTargets escapeInput ts = true)
    {a b : Mark} (picked : a ∈ ts) (same : b.2.2 = a.2.2) (different : b ≠ a) : b ∉ ts :=
  fun hb => different (List.inj_on_of_nodup_map (verifyTargets_exact.mp valid).2.1 hb picked same)

private theorem no_bonus {ts : Targets OptionLabel} (valid : verifyTargets escapeInput ts = true)
    {a b : Mark} (picked : a ∈ ts) (one : (support escapeInput a).length = 1) (used : b ∈ ts)
    (two : (support escapeInput b).length = 2) : b.2.2 ≠ a.2.2 := by
  intro same
  have eq := List.inj_on_of_nodup_map (verifyTargets_exact.mp valid).2.1 used picked same
  rw [eq,one] at two
  contradiction

theorem ten_additive_upper {ts : Targets OptionLabel} (yes : admissible escapeInput ts = true) :
    additive escapeInput ts ≤ 12 := by
  obtain ⟨valid,size,picked | picked⟩ := escape_facts yes
  · have one : (support escapeInput (mark 5 0 4)).length = 1 := by decide +kernel
    have bound := additive_le_base_plus escape_shape valid [Sum.inl 1,Sum.inl 2,Sum.inl 3] (by
      intro b used two
      have available := bonus_colors ((verifyTargets_exact.mp valid).2.2 b used) two
      have clash := no_bonus valid picked one used two
      change b.2.2 ≠ Sum.inl 4 at clash
      simp only [List.mem_cons,List.not_mem_nil,or_false] at available ⊢
      tauto)
    simpa [size] using bound
  · have one : (support escapeInput (mark 5 1 3)).length = 1 := by decide +kernel
    have bound := additive_le_base_plus escape_shape valid [Sum.inl 1,Sum.inl 2,Sum.inl 4] (by
      intro b used two
      have available := bonus_colors ((verifyTargets_exact.mp valid).2.2 b used) two
      have clash := no_bonus valid picked one used two
      change b.2.2 ≠ Sum.inl 3 at clash
      simp only [List.mem_cons,List.not_mem_nil,or_false] at available ⊢
      tauto)
    simpa [size] using bound

private def coverers (r : Nat) : List Mark :=
  (marked escapeInput).filter (fun t => (support escapeInput t).contains r)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 9000 in
private theorem coverer_data :
    coverers 0 = [mark 0 0 3,mark 0 1 1,mark 0 2 7,mark 9 0 3] ∧
      coverers 1 = [mark 1 0 4,mark 1 1 2,mark 8 0 4] ∧
      coverers 9 = [mark 0 0 3,mark 9 0 3,mark 9 1 7] := by
  exact ⟨beq_iff_eq.mp (by decide +kernel),beq_iff_eq.mp (by decide +kernel),beq_iff_eq.mp (by decide +kernel)⟩

private theorem full_contains {ts : Targets OptionLabel} (valid : verifyTargets escapeInput ts = true)
    (all : coverage escapeInput ts = 10) (r : Nat) (inside : r < 10) : ∃ t ∈ ts, t ∈ coverers r := by
  have rows := (localCheck_iff_range_subset escapeInput ts).mp ((coverage_exact escape_shape valid).mpr all)
  obtain ⟨t,used,hit⟩ := List.mem_flatMap.mp (rows (List.mem_range.mpr inside))
  exact ⟨t,used,List.mem_filter.mpr ⟨(verifyTargets_exact.mp valid).2.2 t used,List.contains_iff_mem.mpr hit⟩⟩

private theorem full_forces_two {ts : Targets OptionLabel} (valid : verifyTargets escapeInput ts = true)
    (all : coverage escapeInput ts = 10) (pickFour : mark 5 0 4 ∈ ts) : mark 1 1 2 ∈ ts := by
  have noA := no_other_color valid pickFour (b := mark 1 0 4) (by decide) (by decide)
  have noB := no_other_color valid pickFour (b := mark 8 0 4) (by decide) (by decide)
  obtain ⟨t,used,here⟩ := full_contains valid all 1 (by decide)
  rw [coverer_data.2.1] at here
  simp only [List.mem_cons,List.not_mem_nil,or_false] at here
  rcases here with h | h | h
  · exact (noA (h ▸ used)).elim
  · exact h ▸ used
  · exact (noB (h ▸ used)).elim

private theorem full_forces_one {ts : Targets OptionLabel} (valid : verifyTargets escapeInput ts = true)
    (all : coverage escapeInput ts = 10) (pickThree : mark 5 1 3 ∈ ts) : mark 0 1 1 ∈ ts := by
  have noA := no_other_color valid pickThree (b := mark 0 0 3) (by decide) (by decide)
  have noB := no_other_color valid pickThree (b := mark 9 0 3) (by decide) (by decide)
  obtain ⟨t,used,here⟩ := full_contains valid all 9 (by decide)
  rw [coverer_data.2.2] at here
  simp only [List.mem_cons,List.not_mem_nil,or_false] at here
  have seven : mark 9 1 7 ∈ ts := by
    rcases here with h | h | h
    · exact (noA (h ▸ used)).elim
    · exact (noB (h ▸ used)).elim
    · exact h ▸ used
  have noSeven := no_other_color valid seven (b := mark 0 2 7) (by decide) (by decide)
  obtain ⟨w,keep,there⟩ := full_contains valid all 0 (by decide)
  rw [coverer_data.1] at there
  simp only [List.mem_cons,List.not_mem_nil,or_false] at there
  rcases there with h | h | h | h
  · exact (noA (h ▸ keep)).elim
  · exact h ▸ keep
  · exact (noSeven (h ▸ keep)).elim
  · exact (noB (h ▸ keep)).elim

theorem ten_full_upper {ts : Targets OptionLabel}
    (yes : admissible escapeInput ts = true) (all : coverage escapeInput ts = 10) :
    additive escapeInput ts ≤ 11 := by
  obtain ⟨valid,size,picked | picked⟩ := escape_facts yes
  · have two := full_forces_two valid all picked
    have base : (support escapeInput (mark 5 0 4)).length = 1 := by decide +kernel
    have second : (support escapeInput (mark 1 1 2)).length = 1 := by decide +kernel
    have upper := additive_le_base_plus escape_shape valid [Sum.inl 1,Sum.inl 3] (by
      intro b used twice
      have available := bonus_colors ((verifyTargets_exact.mp valid).2.2 b used) twice
      have clashA := no_bonus valid picked base used twice
      have clashB := no_bonus valid two second used twice
      change b.2.2 ≠ Sum.inl 4 at clashA
      change b.2.2 ≠ Sum.inl 2 at clashB
      simp only [List.mem_cons,List.not_mem_nil,or_false] at available ⊢
      tauto)
    simpa [size] using upper
  · have one := full_forces_one valid all picked
    have base : (support escapeInput (mark 5 1 3)).length = 1 := by decide +kernel
    have first : (support escapeInput (mark 0 1 1)).length = 1 := by decide +kernel
    have upper := additive_le_base_plus escape_shape valid [Sum.inl 2,Sum.inl 4] (by
      intro b used twice
      have available := bonus_colors ((verifyTargets_exact.mp valid).2.2 b used) twice
      have clashA := no_bonus valid picked base used twice
      have clashB := no_bonus valid one first used twice
      change b.2.2 ≠ Sum.inl 3 at clashA
      change b.2.2 ≠ Sum.inl 1 at clashB
      simp only [List.mem_cons,List.not_mem_nil,or_false] at available ⊢
      tauto)
    simpa [size] using upper

theorem ten_all_additive_maximizers_fail :
    Shape escapeInput ∧ SeparateRows.Separated escapeInput ∧ HallProbe.Induced.CoreOnly escapeInput ∧
      HasTransversal escapeInput.1 ∧ live escapeInput = table escapeInput (marked escapeInput) ∧
      (∃ ts, admissible escapeInput ts = true ∧ additive escapeInput ts = 12) ∧
      ∀ ts, admissible escapeInput ts = true → additive escapeInput ts = 12 → coverage escapeInput ts ≤ 9 := by
  obtain ⟨high,good,score,_,_,full⟩ := ten_scores
  have cert : reducedCertificate escapeInput escapeFull = true := by
    simp [reducedCertificate,good,full,show escapeInput.1.1.length = 10 from rfl]
  have initial : table escapeInput (marked escapeInput) = escapeBoard := by decide +kernel
  refine ⟨escape_shape,escape_separated,escape_core,
    (reducedCertificate_iff_exists escape_shape).mpr ⟨escapeFull,cert⟩,
    live_escape.trans initial.symm,⟨escapeHigh,high,score⟩,?_⟩
  intro ts yes top
  have le : coverage escapeInput ts ≤ 10 := coverage_le_rows escape_shape (escape_facts yes).1
  by_contra missing
  have all : coverage escapeInput ts = 10 := by omega
  have fewer := ten_full_upper yes all
  omega

end CanonicalResidual.ChoiceCapacity.Transversal.Deficit.Coverage.ConditionalMatching
