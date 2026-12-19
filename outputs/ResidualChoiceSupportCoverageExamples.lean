import ResidualChoiceSupportCoverage
import ResidualChoiceHallInducedExact
import ResidualTransversalSeparateRows

namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit.Coverage

open ConflictTransversal ConflictTransversal.ClassRelaxation MaximumRepair Cslib.Logic.PL

private def strictCNF : CNF Nat := [[(1,true),(4,true)],[(1,true),(2,true),(3,false)],[(2,false),(3,true)],[(1,false)],[(2,false),(4,false)]]

def strictInput : Input := labeled strictCNF

theorem fixture_shape : Shape strictInput := by
  apply labeled_shape
  · simp [strictCNF]
  · intro v
    by_cases range : v < 5
    · interval_cases v <;> decide +kernel
    · have vars : strictCNF.vars = [1,4,1,2,3,2,3,1,2,4] := by decide +kernel
      rw [vars]
      have absent : v ∉ ([1,4,1,2,3,2,3,1,2,4] : List Nat) := by
        intro inside
        simp only [List.mem_cons,List.not_mem_nil,or_false] at inside
        omega
      rw [List.count_eq_zero.mpr absent]
      decide

def endpoints (q : Input) : List Vertex :=
  (q.2.filter (fun x => q.2.any (fun y => (x.1 != y.1) && (x.2 == y.2) && !blocked q x.1 y.1))).map Prod.fst

theorem endpoints_exact {q : Input} (v : Vertex) :
    v ∈ endpoints q ↔ SeparateRows.Endpoint q v := by
  constructor
  · intro listed
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp listed
    obtain ⟨here,somePartner⟩ := List.mem_filter.mp hx
    obtain ⟨y,there,tests⟩ := List.any_eq_true.mp somePartner
    have flags : (x.1 ≠ y.1 ∧ x.2 = y.2) ∧ blocked q x.1 y.1 = false := by
      simpa only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq,Bool.not_eq_true'] using tests
    exact ⟨x.2,y.1,flags.1.1,here,flags.1.2.symm ▸ there,
      fun h => Bool.false_ne_true (flags.2.symm.trans (blocked_exact.mpr h))⟩
  · rintro ⟨c,w,distinct,here,there,allowed⟩
    have off := Bool.eq_false_iff.mpr (fun h => allowed (blocked_exact.mp h))
    refine List.mem_map.mpr ⟨(v,c),List.mem_filter.mpr ⟨here,?_⟩,rfl⟩
    exact List.any_eq_true.mpr ⟨(w,c),there,by simp [distinct,off]⟩

private theorem fixture_separated : SeparateRows.Separated strictInput := by
  have indexed : ((endpoints strictInput).map Prod.fst).Nodup := by decide +kernel
  intro v w same first second
  exact List.inj_on_of_nodup_map indexed ((endpoints_exact v).mpr first) ((endpoints_exact w).mpr second) same

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 8192 in
private theorem fixture_core : HallProbe.Induced.CoreOnly strictInput := by
  have all : HallProbe.fullCore strictInput = List.range 5 := by decide +kernel
  intro i
  rw [all]
  exact List.mem_range.mpr i.isLt

private def mark (i j c : Nat) : Mark := (i,((i,j),Sum.inl c))

def high : Targets OptionLabel := [mark 0 0 1,mark 1 2 3,mark 2 0 2,mark 4 1 4]

def full : Targets OptionLabel := [mark 0 1 4,mark 1 2 3,mark 2 0 2,mark 3 0 1]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem strict_control_scores :
    verifyMaximum strictInput high = true ∧ verifyMaximum strictInput full = true ∧
      additive strictInput high = 6 ∧ coverage strictInput high = 4 ∧
      additive strictInput full = 5 ∧ coverage strictInput full = 5 := by
  decide +kernel

private theorem maximum_length {ts : Targets OptionLabel} (maximum : verifyMaximum strictInput ts = true) :
    ts.length = 4 := by
  have measured : measure strictInput strictInput.1.1.length = some 1 := by decide +kernel
  have size : strictInput.1.1.length = 5 := rfl
  have said : (measure strictInput strictInput.1.1.length ==
      some (strictInput.1.1.length - ts.length)) = true := by
    have pair : verifyTargets strictInput ts = true ∧
        (measure strictInput strictInput.1.1.length == some (strictInput.1.1.length - ts.length)) = true := by
      simpa only [verifyMaximum,Bool.and_eq_true] using maximum
    exact pair.2
  have numbers : 1 = 5 - ts.length := by
    have same := beq_iff_eq.mp said
    rw [measured,size] at same
    exact Option.some.inj same
  omega

private theorem allowed_bonus (t : Mark) (listed : t ∈ marked strictInput)
    (two : (support strictInput t).length = 2) : t.2.2 ∈ ([Sum.inl 1,Sum.inl 2] : List Color) := by
  have tested : (marked strictInput).all (fun x => (support strictInput x).length != 2 ||
    ([Sum.inl 1,Sum.inl 2] : List Color).contains x.2.2) = true := by decide +kernel
  have result := List.all_eq_true.mp tested t listed
  simpa only [two,bne_self_eq_false,Bool.false_or,List.contains_iff_mem] using result

private theorem unit_forces_color (t : Mark) (listed : t ∈ marked strictInput)
    (used : 3 ∈ support strictInput t) : t.2.2 = Sum.inl 1 ∧ (support strictInput t).length = 1 := by
  have tested : (marked strictInput).all (fun x => !(support strictInput x).contains 3 ||
    (x.2.2 == Sum.inl 1 && (support strictInput x).length == 1)) = true := by decide +kernel
  have result := List.all_eq_true.mp tested t listed
  have yes := List.contains_iff_mem.mpr used
  simpa only [yes,Bool.not_true,Bool.false_or,Bool.and_eq_true,beq_iff_eq] using result

theorem strict_additive_upper {ts : Targets OptionLabel} (maximum : verifyMaximum strictInput ts = true) :
    additive strictInput ts ≤ 6 := by
  have valid := verified_targets maximum
  have offered := (verifyTargets_exact.mp valid).2.2
  have bound := additive_le_base_plus fixture_shape valid [Sum.inl 1,Sum.inl 2]
    (fun t seen => allowed_bonus t (offered t seen))
  rw [maximum_length maximum] at bound
  exact bound

theorem full_coverage_additive_upper {ts : Targets OptionLabel}
    (maximum : verifyMaximum strictInput ts = true) (covers : coverage strictInput ts = 5) :
    additive strictInput ts ≤ 5 := by
  have valid := verified_targets maximum
  obtain ⟨_,differentColors,offered⟩ := verifyTargets_exact.mp valid
  have containsAll := (localCheck_iff_range_subset strictInput ts).mp
    ((coverage_exact fixture_shape valid).mpr covers)
  have unit : 3 ∈ occurrences strictInput ts :=
    containsAll (List.mem_range.mpr (by decide))
  obtain ⟨t,listed,used⟩ := List.mem_flatMap.mp unit
  obtain ⟨label,one⟩ := unit_forces_color t (offered t listed) used
  have singleBonus (u : Mark) (seen : u ∈ ts) (two : (support strictInput u).length = 2) :
      u.2.2 ∈ ([Sum.inl 2] : List Color) := by
    have allowed := allowed_bonus u (offered u seen) two
    simp only [List.mem_cons,List.not_mem_nil,or_false] at allowed
    rcases allowed with atOne | atTwo
    · have same := List.inj_on_of_nodup_map differentColors seen listed (atOne.trans label.symm)
      rw [same,one] at two
      contradiction
    · exact List.mem_singleton.mpr atTwo
  have bound := additive_le_base_plus fixture_shape valid [Sum.inl 2] singleBonus
  rw [maximum_length maximum] at bound
  exact bound

theorem strict_additive_maximizers_fail :
    Shape strictInput ∧ SeparateRows.Separated strictInput ∧ HallProbe.Induced.CoreOnly strictInput ∧
      HasTransversal strictInput.1 ∧
      (∃ ts, verifyMaximum strictInput ts = true ∧ additive strictInput ts = 6) ∧
      ∀ ts, verifyMaximum strictInput ts = true → additive strictInput ts = 6 →
        coverage strictInput ts ≤ 4 := by
  obtain ⟨highOK,fullOK,highScore,_,_,covers⟩ := strict_control_scores
  have fullCert : certifies strictInput full = true := by simp [certifies,fullOK,covers,show strictInput.1.1.length = 5 from rfl]
  refine ⟨fixture_shape,fixture_separated,fixture_core,
    (certifies_iff_exists fixture_shape).mpr ⟨full,fullCert⟩,⟨high,highOK,highScore⟩,?_⟩
  intro ts maximum best
  have le : coverage strictInput ts ≤ 5 := coverage_le_rows fixture_shape (verified_targets maximum)
  by_contra highCover
  have fullCover : coverage strictInput ts = 5 := by omega
  have bound := full_coverage_additive_upper maximum fullCover
  omega

end CanonicalResidual.ChoiceCapacity.Transversal.Deficit.Coverage
