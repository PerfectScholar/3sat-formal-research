import ResidualTernaryAffineFanoOnePinThreshold

/-! Three incident clauses and four transversal clauses give sharp conditional consequences. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull.Saturation.FanoClauseBlocks.OnePin

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.NAE (fano fanoTriples)

def lineOf (p v : Nat) : Names :=
  (fanoTriples.find? fun l => l.contains p && l.contains v).getD []

def mate (p v : Nat) : Nat :=
  ((lineOf p v).find? fun u => (u != p) && (u != v)).getD 0

private def otherLines (p v : Nat) : List Names :=
  fanoTriples.filter fun l => l.contains p && l != lineOf p v

private def leftLine (p v : Nat) : Names := (otherLines p v).getD 0 []
private def rightLine (p v : Nat) : Names := (otherLines p v).getD 1 []

private theorem line_data : ∀ p ∈ activeNames, ∀ v ∈ activeNames, p ≠ v →
    lineOf p v ∈ fanoTriples ∧ p ∈ lineOf p v ∧ v ∈ lineOf p v ∧
    mate p v ∈ activeNames ∧ mate p v ≠ p ∧ mate p v ≠ v ∧
    (∀ x ∈ lineOf p v, x = p ∨ x = v ∨ x = mate p v) ∧
    leftLine p v ∈ fanoTriples ∧ p ∈ leftLine p v ∧
    rightLine p v ∈ fanoTriples ∧ p ∈ rightLine p v := by decide +kernel

private theorem meets_mate : ∀ p ∈ activeNames, ∀ v ∈ activeNames, p ≠ v →
    ∀ L ∈ fanoTriples, p ∉ L → v ∉ L → mate p v ∈ L := by decide +kernel

set_option synthInstance.maxSize 360 in
private theorem joins_other_lines : ∀ p ∈ activeNames, ∀ v ∈ activeNames, p ≠ v →
    ∀ x ∈ leftLine p v, ∀ y ∈ rightLine p v, x ≠ p → y ≠ p →
    lineOf x y ∈ fanoTriples ∧ p ∉ lineOf x y ∧ x ∈ lineOf x y ∧ y ∈ lineOf x y ∧
      ∀ z ∈ lineOf x y, z = x ∨ z = y ∨ z = v ∨ z = mate p v := by decide +kernel

theorem mate_is_free {p v : Nat} (hp : p ∈ activeNames) (hv : v ∈ activeNames) (different : p ≠ v) :
    mate p v ∈ activeNames ∧ p ≠ mate p v := by
  have data := (line_data p hp v hv different).2.2.2
  exact ⟨data.1,Ne.symm data.2.1⟩

def balancedBlock (p : Nat) (b : Bool) : Form := (entries.filter (strong p b)).map clause

def forcesEntry (p : Nat) (b : Bool) (v : Nat) (d : Entry) : Bool :=
  active p b d && (d.1.contains p || (d.1.contains v == (d.2 != b)))

def forceBlock (p : Nat) (b : Bool) (v : Nat) : Form := (entries.filter (forcesEntry p b v)).map clause

theorem balanced_count : ∀ p ∈ activeNames, ∀ b : Bool, (balancedBlock p b).length = 7 := by
  decide +kernel

theorem force_count : ∀ p ∈ activeNames, ∀ b : Bool, ∀ v ∈ activeNames, p ≠ v →
    (forceBlock p b v).length = 7 := by decide +kernel

private theorem filter_source (test : Entry → Bool) : (entries.filter test).map clause ⊆ fano := by
  intro r hr
  rw [← entries_rows]
  obtain ⟨d,used,rfl⟩ := List.mem_map.mp hr
  exact List.mem_map_of_mem (List.mem_filter.mp used).1

theorem balanced_subset (p : Nat) (b : Bool) : balancedBlock p b ⊆ fano := filter_source _
theorem force_subset (p : Nat) (b : Bool) (v : Nat) : forceBlock p b v ⊆ fano := filter_source _

private theorem on_model {L : Names} {s : Bool} {a : Assignment} (v : Nat)
    (seen : v ∈ L) (agrees : a v = s) : (signed L s).eval a = true :=
  (Clause.eval_eq_true_iff ..).mpr ⟨(v,s),List.mem_map_of_mem seen,agrees⟩

private theorem read_model {L : Names} {s : Bool} {a : Assignment} (good : (signed L s).eval a = true) :
    ∃ v ∈ L, a v = s := by
  obtain ⟨l,used,value⟩ := (Clause.eval_eq_true_iff ..).mp good
  obtain ⟨v,seen,rfl⟩ := List.mem_map.mp used
  exact ⟨v,seen,value⟩

private theorem complement_of_ne {x y : Bool} (different : x ≠ y) : (!x) = y := by
  cases x <;> cases y <;> simp_all

private theorem forced_row {p v : Nat} {b : Bool} {L : Names} (source : L ∈ fanoTriples) (on : p ∈ L) :
    signed L (!b) ∈ forceBlock p b v := by
  have hit : forcesEntry p b v (L,!b) = true := by cases b <;> simp [forcesEntry,active,on]
  exact List.mem_map_of_mem (List.mem_filter.mpr ⟨entry_mem.mpr source,hit⟩)

private theorem balanced_row {p : Nat} {b : Bool} {L : Names} (source : L ∈ fanoTriples) (on : p ∈ L) :
    signed L (!b) ∈ balancedBlock p b := by
  have hit : strong p b (L,!b) = true := by cases b <;> simp [strong,active,weak,on]
  exact List.mem_map_of_mem (List.mem_filter.mpr ⟨entry_mem.mpr source,hit⟩)

theorem forceBlock_unit {p : Nat} (hp : p ∈ activeNames) (b : Bool) {v : Nat}
    (hv : v ∈ activeNames) (different : p ≠ v) (a : Assignment) (guard : a p = b)
    (model : (forceBlock p b v).eval a = true) : a v = !b := by
  by_contra bad
  have vGuard : a v = b := by
    by_contra differentBit
    exact bad ((complement_of_ne (Ne.symm differentBit)).symm)
  obtain ⟨line,pLine,vLine,_,_,_,three,_,_,_,_⟩ := line_data p hp v hv different
  have hit := (CNF.eval_eq_true_iff ..).mp model (signed (lineOf p v) (!b)) (forced_row line pLine)
  obtain ⟨m,hm,hbit⟩ := read_model hit
  have convert : a (mate p v) = !b := by
    rcases three m hm with rfl | rfl | rfl
    · rw [guard] at hbit
      cases b <;> contradiction
    · rw [vGuard] at hbit
      cases b <;> contradiction
    · exact hbit
  have all : fano.eval a = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨d,listed,rfl⟩ := List.mem_map.mp (entries_rows.symm ▸ hr)
    by_cases isActive : active p b d = true
    · by_cases chosen : forcesEntry p b v d = true
      · exact (CNF.eval_eq_true_iff ..).mp model _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨listed,chosen⟩))
      · have sides : p ∉ d.1 ∧ (d.1.contains v == (d.2 != b)) = false := by
          have no := Bool.eq_false_iff.mpr chosen
          simpa [forcesEntry,isActive,Bool.or_eq_false_iff] using no
        by_cases mode : d.2 = b
        · have seen : v ∈ d.1 := by simpa [mode] using sides.2
          exact on_model v seen (vGuard.trans mode.symm)
        · have diff : (d.2 != b) = true := by simpa using mode
          have seen : v ∉ d.1 := by simpa [diff] using sides.2
          have use := meets_mate p hp v hv different d.1 (entry_mem.mp listed) sides.1 seen
          have sign : (!b) = d.2 := complement_of_ne (Ne.symm mode)
          exact on_model _ use (convert.trans sign)
    · exact active_of_inactive_not_holds guard (Bool.eq_false_iff.mpr isActive)
  exact Feedback.Pairwise.Fano.unsat_stalled.1 ⟨a,all⟩

theorem balancedBlock_opposite {p : Nat} (hp : p ∈ activeNames) (b : Bool) {v : Nat}
    (hv : v ∈ activeNames) (different : p ≠ v) (a : Assignment) (guard : a p = b)
    (model : (balancedBlock p b).eval a = true) : a v ≠ a (mate p v) := by
  obtain ⟨line,pLine,_,_,_,_,three,left,pLeft,right,pRight⟩ := line_data p hp v hv different
  have available (L : Names) (used : L ∈ fanoTriples) (on : p ∈ L) :
      ∃ x ∈ L, a x = !b ∧ x ≠ p := by
    obtain ⟨x,hx,bit⟩ := read_model ((CNF.eval_eq_true_iff ..).mp model _ (balanced_row used on))
    refine ⟨x,hx,bit,?_⟩
    rintro rfl
    rw [guard] at bit
    cases b <;> contradiction
  intro same
  obtain ⟨z,hz,zBit,_⟩ := available (lineOf p v) line pLine
  have first : a v = !b := by
    rcases three z hz with rfl | rfl | rfl
    · rw [guard] at zBit
      cases b <;> contradiction
    · exact zBit
    · exact same.trans zBit
  obtain ⟨x,hx,bitX,notX⟩ := available (leftLine p v) left pLeft
  obtain ⟨y,hy,bitY,notY⟩ := available (rightLine p v) right pRight
  obtain ⟨out,notOn,_,_,all⟩ := joins_other_lines p hp v hv different x hx y hy notX notY
  have test : strong p b (lineOf x y,b) = true := by simp [active,strong,weak,notOn]
  have part : signed (lineOf x y) b ∈ balancedBlock p b :=
    List.mem_map_of_mem (List.mem_filter.mpr ⟨entry_mem.mpr out,test⟩)
  obtain ⟨u,hu,wrong⟩ := read_model ((CNF.eval_eq_true_iff ..).mp model _ part)
  have none : a u = !b := by
    rcases all u hu with rfl | rfl | rfl | rfl
    · exact bitX
    · exact bitY
    · exact first
    · exact same.symm.trans first
  have impossible := wrong.symm.trans none
  cases b <;> contradiction

theorem short_slice_has_model {p : Nat} (hp : p ∈ activeNames) (b : Bool) {todo : Form}
    (source : todo ⊆ fano) (short : todo.length ≤ 10) :
    ∃ a : Assignment, a p = b ∧ todo.eval a = true := by
  have space := missing_size hp b todo
  obtain ⟨r,missed⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0 < (missing p b todo).length)
  obtain ⟨d,used,enabled,rfl,off⟩ := missing_entry missed
  by_cases h : weak p b d = true
  · exact ⟨_,weak_phase_pin p b d,private_satisfies_omission (weak_phase_private used h) source off⟩
  · have kind : strong p b d = true := by simp [strong,enabled,h]
    exact ⟨_,strong_phase_pin kind none (by simp),
      private_satisfies_omission (phase_private (entry_mem.mp used) d.2 none) source off⟩

theorem seven_threshold_witness {p : Nat} (hp : p ∈ activeNames) (b : Bool)
    {v : Nat} (hv : v ∈ activeNames) (different : p ≠ v) :
    (forceBlock p b v).length = 7 ∧
    (∃ a : Assignment, a p = b ∧ (forceBlock p b v).eval a = true) ∧
    (∀ a : Assignment, a p = b → (forceBlock p b v).eval a = true → a v = !b) :=
  ⟨force_count p hp b v hv different,short_slice_has_model hp b (force_subset _ _ _)
    ((force_count p hp b v hv different).le.trans (by decide)),forceBlock_unit hp b hv different⟩

theorem exact_one_pin_threshold {p : Nat} (hp : p ∈ activeNames) (b : Bool)
    {v : Nat} (hv : v ∈ activeNames) (different : p ≠ v) (cap : Nat) :
    (∃ todo : Form, todo ⊆ fano ∧ todo.length ≤ cap ∧
      (∃ a : Assignment, a p = b ∧ todo.eval a = true) ∧
      ∃ e : Eqn, (∀ a : Assignment, a p = b → todo.eval a = true → e.Holds a) ∧
        ∃ a : Assignment, a p = b ∧ ¬ e.Holds a) ↔ 7 ≤ cap := by
  constructor
  · rintro ⟨todo,subset,size,_,e,law,a,pinned,violates⟩
    by_contra small
    exact violates (no_gain_through_six hp b subset (by omega) law a pinned)
  · intro large
    obtain ⟨size,model,unit⟩ := seven_threshold_witness hp b hv different
    refine ⟨_,force_subset p b v,size.le.trans large,model,⟨[v],!b⟩,?_,fun _ => b,rfl,?_⟩
    · intro a pinned holds
      simpa [AffineEquation.Holds] using unit a pinned holds
    · cases b <;> simp [AffineEquation.Holds]

theorem three_seven_blocks_conflict {p : Nat} (hp : p ∈ activeNames) (b : Bool)
    {v : Nat} (hv : v ∈ activeNames) (different : p ≠ v) (a : Assignment) (guard : a p = b) :
    ¬ ((forceBlock p b v).eval a = true ∧ (forceBlock p b (mate p v)).eval a = true ∧
       (balancedBlock p b).eval a = true) := by
  intro ⟨left,right,balanced⟩
  obtain ⟨hm,differentMate⟩ := mate_is_free hp hv different
  have bitV := forceBlock_unit hp b hv different a guard left
  have bitM := forceBlock_unit hp b hm differentMate a guard right
  exact balancedBlock_opposite hp b hv different a guard balanced (bitV.trans bitM.symm)

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull.Saturation.FanoClauseBlocks.OnePin
