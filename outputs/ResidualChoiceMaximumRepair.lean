import ResidualChoiceDeficitReserve

/-! Decide whether a given ordinary matching can be completed without moving any of its choices
and without using new colors. The unmatched rows compete for distinct already-matched colors. -/
namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit.MaximumRepair

open ConflictTransversal ConflictTransversal.ClassRelaxation
open SemanticSupport.ChoiceMatching (Choice Lists Matchable decideMatch decideMatch_exact)

def attaches (q : Input) (row : List Vertex) (t : Mark) : Bool :=
  (menu q row).any (fun x => (x.2 == t.2.2) && !blocked q x.1 t.2.1)

def repairRow (q : Input) (targets : Targets OptionLabel) (row : List Vertex × Nat) : List Choice :=
  if (targets.map Prod.fst).contains row.2 then [ticket row.2]
  else (targets.filter (attaches q row.1)).map (fun t => code t.2.2)

def board (q : Input) (targets : Targets OptionLabel) : Lists :=
  q.1.1.zipIdx.map (repairRow q targets)

def check (q : Input) (targets : Targets OptionLabel) : Bool := decideMatch (board q targets)

variable {q : Input} {shape : Shape q}

def Extends (m : Matching (system q shape)) (pick : At q → OptionLabel) : Prop :=
  ∀ c, pick (m.row c) = m.option c

private def Assigned (m : Matching (system q shape)) (i : At q) : Prop :=
  ∃ c, m.row c = i

private def Attachable (m : Matching (system q shape)) (i : At q)
    (c : {c // c ∈ m.colors}) (x : OptionLabel) : Prop :=
  (system q shape).offers i x ∧ x.2 = c.val ∧ ¬ (system q shape).conflict x (m.option c)

private theorem targets_iff {m : Matching (system q shape)} {targets : Targets OptionLabel}
    (encoded : Encodes (system q shape) m targets) (i : At q) :
    (targets.map Prod.fst).contains i.val = true ↔ Assigned m i := by
  rw [List.contains_iff_mem,List.mem_map]
  constructor
  · rintro ⟨t,used,atRow⟩
    obtain ⟨c,rfl⟩ := (encoded t).mp used
    exact ⟨c,Fin.ext atRow⟩
  · rintro ⟨c,h⟩
    exact ⟨_,(encoded _).mpr ⟨c,rfl⟩,congrArg Fin.val h⟩

private theorem attaches_iff {m : Matching (system q shape)} (i : At q)
    (c : {c // c ∈ m.colors}) :
    attaches q q.1.1[i.val] ((m.row c).val,m.option c) = true ↔ ∃ x, Attachable m i c x := by
  simp only [attaches,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',
    Bool.eq_false_iff,menu_exact shape]
  apply exists_congr
  intro x
  constructor
  · rintro ⟨offer,same,allowed⟩
    exact ⟨offer,same.trans (m.correct c),fun conflict => allowed (blocked_exact.mpr conflict.2.2)⟩
  · rintro ⟨offer,same,allowed⟩
    exact ⟨offer,same.trans (m.correct c).symm,
      fun edge => allowed ⟨offer.2.1,(m.offered c).2.1,blocked_exact.mp edge⟩⟩

private theorem board_length (q : Input) (targets : Targets OptionLabel) :
    (board q targets).length = q.1.1.length := by simp [board]

private theorem board_at {m : Matching (system q shape)} {targets : Targets OptionLabel}
    (encoded : Encodes (system q shape) m targets) (i : At q) (y : Choice) :
    y ∈ (board q targets)[i.val]'((board_length q targets).symm ▸ i.isLt) ↔
    (Assigned m i ∧ y = ticket i.val) ∨
      (¬ Assigned m i ∧ ∃ c : {c // c ∈ m.colors}, y = code c.val ∧ ∃ x, Attachable m i c x) := by
  simp only [board,List.getElem_map,List.getElem_zipIdx,Nat.zero_add,repairRow]
  by_cases fixed : Assigned m i
  · have h := (targets_iff encoded i).mpr fixed
    rw [ite_eq_left h]
    simp [fixed]
  · have h := Bool.eq_false_iff.mpr (fun yes => fixed ((targets_iff encoded i).mp yes))
    simp only [h,Bool.false_eq_true,ite_false,fixed,false_and,false_or,not_false_eq_true,true_and,
      List.mem_map,List.mem_filter]
    constructor
    · rintro ⟨t,⟨used,possible⟩,hy⟩
      obtain ⟨c,rfl⟩ := (encoded t).mp used
      exact ⟨c,hy.symm.trans (congrArg code (m.correct c)),(attaches_iff i c).mp possible⟩
    · rintro ⟨c,hy,possible⟩
      exact ⟨_,⟨(encoded _).mpr ⟨c,rfl⟩,(attaches_iff i c).mpr possible⟩,
        (congrArg code (m.correct c)).trans hy.symm⟩

private theorem board_has {targets : Targets OptionLabel} :
    Matchable (board q targets) ↔
    ∃ select : At q → Choice, Function.Injective select ∧
      ∀ i, select i ∈ (board q targets)[i.val]'((board_length q targets).symm ▸ i.isLt) := by
  let there := Fin.cast (board_length q targets)
  let back := Fin.cast (board_length q targets).symm
  constructor
  · rintro ⟨s,inj,offered⟩
    exact ⟨s ∘ back,fun _ _ eq => Fin.ext (congrArg (fun i : Fin (board q targets).length => i.val) (inj eq)),fun i => offered (back i)⟩
  · rintro ⟨s,inj,offered⟩
    exact ⟨s ∘ there,fun _ _ eq => Fin.ext (congrArg (fun i : At q => i.val) (inj eq)),fun i => offered (there i)⟩

private theorem conflict_swap {p : OptionLabel} {x : OptionLabel} :
    (system q shape).conflict p x ↔ (system q shape).conflict x p := by
  constructor <;> rintro ⟨a,b,h | h⟩
  · exact ⟨b,a,Or.inr h⟩
  · exact ⟨b,a,Or.inl h⟩
  · exact ⟨b,a,Or.inr h⟩
  · exact ⟨b,a,Or.inl h⟩

private theorem from_board {m : Matching (system q shape)} {targets : Targets OptionLabel}
    (encoded : Encodes (system q shape) m targets) (yes : Matchable (board q targets)) :
    ∃ pick, Valid (system q shape) pick ∧ Extends m pick ∧ ∀ i, (pick i).2 ∈ m.colors := by
  classical
  obtain ⟨select,injective,listed⟩ := board_has.mp yes
  let partner (i : At q) (h : Assigned m i) := Classical.choose h
  have row (i : At q) (h : Assigned m i) : m.row (partner i h) = i := Classical.choose_spec h
  have attach (i : At q) (h : ¬ Assigned m i) :
      ∃ c : {c // c ∈ m.colors}, select i = code c.val ∧ ∃ x, Attachable m i c x := by
    rcases (board_at encoded i (select i)).mp (listed i) with pin | linked
    · exact (h pin.1).elim
    · exact linked.2
  let tag (i : At q) (h : ¬ Assigned m i) := Classical.choose (attach i h)
  have linked (i : At q) (h : ¬ Assigned m i) :
      select i = code (tag i h).val ∧ ∃ x, Attachable m i (tag i h) x := Classical.choose_spec (attach i h)
  let extra (i : At q) (h : ¬ Assigned m i) := Classical.choose (linked i h).2
  have extra_ok (i : At q) (h : ¬ Assigned m i) : Attachable m i (tag i h) (extra i h) :=
    Classical.choose_spec (linked i h).2
  let pick (i : At q) := if h : Assigned m i then m.option (partner i h) else extra i h
  have kept {i : At q} (h : Assigned m i) : pick i = m.option (partner i h) := dite_eq_left h
  have added {i : At q} (h : ¬ Assigned m i) : pick i = extra i h := dite_eq_right h
  have separate {i j : At q} {c : {c // c ∈ m.colors}} (hc : (pick i).2 = c.val)
      (h : ¬ Assigned m j) (eq : (pick i).2 = (pick j).2) : c = tag j h :=
    Subtype.ext (hc.symm.trans (eq.trans ((added h) ▸ (extra_ok j h).2.1)))
  refine ⟨pick,⟨?_,?_⟩,?_,?_⟩
  · intro i
    by_cases h : Assigned m i
    · rw [kept h]
      exact Eq.mp (congrArg (fun r => (system q shape).offers r (m.option (partner i h))) (row i h))
        (m.offered (partner i h))
    · rw [added h]
      exact (extra_ok i h).1
  · intro i j ne bad
    have eq : (pick i).2 = (pick j).2 := (system q shape).withinColor bad
    by_cases hi : Assigned m i <;> by_cases hj : Assigned m j
    · rw [kept hi,kept hj] at eq
      have tagEq : partner i hi = partner j hj :=
        Subtype.ext ((m.correct _).symm.trans (eq.trans (m.correct _)))
      exact ne ((row i hi).symm.trans (tagEq ▸ row j hj))
    · have tagEq := separate ((kept hi) ▸ m.correct (partner i hi)) hj eq
      rw [kept hi,added hj,tagEq] at bad
      exact (extra_ok j hj).2.2 (conflict_swap.mp bad)
    · have tagEq := separate ((kept hj) ▸ m.correct (partner j hj)) hi eq.symm
      rw [added hi,kept hj,tagEq] at bad
      exact (extra_ok i hi).2.2 bad
    · rw [added hi,added hj,(extra_ok i hi).2.1,(extra_ok j hj).2.1] at eq
      exact ne (injective ((linked i hi).1.trans ((congrArg code eq).trans (linked j hj).1.symm)))
  · intro c
    let h : Assigned m (m.row c) := ⟨c,rfl⟩
    rw [kept h,m.distinct (row (m.row c) h)]
  · intro i
    by_cases h : Assigned m i
    · rw [kept h]
      have label : (m.option (partner i h)).2 = (partner i h).val := m.correct (partner i h)
      exact label.symm ▸ (partner i h).property
    · rw [added h,(extra_ok i h).2.1]
      exact (tag i h).property

private theorem different_extras {m : Matching (system q shape)} {pick : At q → OptionLabel}
    (valid : Valid (system q shape) pick) (fixed : Extends m pick)
    {i j : At q} (hi : ¬ Assigned m i) (hj : ¬ Assigned m j)
    (present : (pick i).2 ∈ m.colors) (eq : (pick i).2 = (pick j).2) : i = j := by
  by_contra different
  let c : {c // c ∈ m.colors} := ⟨(pick i).2,present⟩
  have same : (pick (m.row c)).2 = (pick i).2 := (fixed c) ▸ m.correct c
  let s := fiber (system q shape) pick (pick i).2
  have members : i ∈ s ∧ j ∈ s ∧ m.row c ∈ s :=
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq.symm⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,same⟩⟩
  exact (Nat.not_lt_of_ge (at_most_two_per_class shape valid _)) (Finset.two_lt_card_iff.mpr
    ⟨i,j,m.row c,members.1,members.2.1,members.2.2,different,
      fun h => hi ⟨c,h.symm⟩,fun h => hj ⟨c,h.symm⟩⟩)

private theorem to_board {m : Matching (system q shape)} {targets : Targets OptionLabel}
    (encoded : Encodes (system q shape) m targets) {pick : At q → OptionLabel}
    (valid : Valid (system q shape) pick) (fixed : Extends m pick)
    (uses : ∀ i, (pick i).2 ∈ m.colors) : Matchable (board q targets) := by
  classical
  let select (i : At q) := if Assigned m i then ticket i.val else code (pick i).2
  apply board_has.mpr
  refine ⟨select,?_,?_⟩
  · intro i j eq
    by_cases hi : Assigned m i <;> by_cases hj : Assigned m j
    · exact Fin.ext (ticket_injective (by simpa [select,hi,hj] using eq))
    · simp [select,hi,hj] at eq
    · simp [select,hi,hj] at eq
    · exact different_extras valid fixed hi hj (uses i) (code_injective (by simpa [select,hi,hj] using eq))
  · intro i
    apply (board_at encoded i (select i)).mpr
    by_cases h : Assigned m i
    · exact Or.inl ⟨h,by simp [select,h]⟩
    · let c : {c // c ∈ m.colors} := ⟨(pick i).2,uses i⟩
      refine Or.inr ⟨h,c,by simp [c,select,h],pick i,valid.1 i,rfl,?_⟩
      rw [← fixed c]
      exact valid.2 i (m.row c) (fun eq => h ⟨c,eq.symm⟩)

theorem check_exact {m : Matching (system q shape)} {targets : Targets OptionLabel}
    (encoded : Encodes (system q shape) m targets) :
    check q targets = true ↔
      ∃ pick, Valid (system q shape) pick ∧ Extends m pick ∧ ∀ i, (pick i).2 ∈ m.colors := by
  rw [check,decideMatch_exact]
  exact ⟨from_board encoded,fun ⟨_,valid,fixed,uses⟩ => to_board encoded valid fixed uses⟩

theorem check_maximum_exact {m : Matching (system q shape)} {targets : Targets OptionLabel}
    (encoded : Encodes (system q shape) m targets)
    (maximum : ∀ other : Matching (system q shape), other.colors.card ≤ m.colors.card) :
    check q targets = true ↔ ∃ pick, Valid (system q shape) pick ∧ Extends m pick := by
  rw [check_exact encoded]
  constructor
  · rintro ⟨pick,valid,fixed,_⟩
    exact ⟨pick,valid,fixed⟩
  · rintro ⟨pick,valid,fixed⟩
    have sub : m.colors ⊆ used (system q shape) pick := by
      intro c hc
      let tag : {c // c ∈ m.colors} := ⟨c,hc⟩
      exact (mem_used _).mpr ⟨m.row tag,(fixed tag) ▸ m.correct tag⟩
    have le : (used (system q shape) pick).card ≤ m.colors.card :=
      maximum (ofSelection _ pick valid.1)
    rw [Finset.eq_of_subset_of_card_le sub le]
    exact ⟨pick,valid,fixed,fun i => (mem_used _).mpr ⟨i,rfl⟩⟩

theorem exists_maximum_check_iff (shape : Shape q) :
    HasTransversal q.1 ↔ ∃ (m : Matching (system q shape)) (targets : Targets OptionLabel),
      (∀ other : Matching (system q shape), other.colors.card ≤ m.colors.card) ∧
        Encodes (system q shape) m targets ∧ check q targets = true := by
  classical
  constructor
  · intro sat
    obtain ⟨m,maximum⟩ := exists_maximum shape
    obtain ⟨w,valid⟩ := (valid_iff_transversal shape).mpr sat
    obtain ⟨pick,good,cover⟩ := retain_matching_colors (system q shape) m valid
    let chosen := ofSelection (system q shape) pick good.1
    have best (other : Matching (system q shape)) : other.colors.card ≤ chosen.colors.card :=
      (maximum other).trans (Finset.card_le_card cover)
    let targets := chosen.colors.attach.toList.map (fun c => ((chosen.row c).val,chosen.option c))
    have encoded : Encodes (system q shape) chosen targets := by
      intro e
      simp [targets,eq_comm]
    exact ⟨chosen,targets,best,encoded,(check_maximum_exact encoded best).mpr ⟨pick,good,fun _ => rfl⟩⟩
  · rintro ⟨m,targets,maximum,encoded,yes⟩
    obtain ⟨pick,valid,_⟩ := (check_maximum_exact encoded maximum).mp yes
    exact (valid_iff_transversal shape).mp ⟨pick,valid⟩


theorem vertex_row_unique (shape : Shape q) {v : Vertex} {i j : At q}
    (left : v ∈ q.1.1[i.val]) (right : v ∈ q.1.1[j.val]) : i = j := by
  by_contra different
  have order := (List.nodup_flatten.mp shape.bounded.partition).2
  rcases lt_or_gt_of_ne (fun eq => different (Fin.ext eq)) with before | after
  · exact (List.disjoint_left.mp (order.rel_getElem_of_lt i.isLt j.isLt before)) left right
  · exact (List.disjoint_left.mp (order.rel_getElem_of_lt j.isLt i.isLt after)) right left

private theorem attach_exception {m : Matching (system q shape)} {i : At q}
    {c : {c // c ∈ m.colors}} {x : OptionLabel} (free : ¬ Assigned m i)
    (fits : Attachable m i c x) : Exception q c.val x.1 (m.option c).1 := by
  have correct : (m.option c).2 = c.val := m.correct c
  refine ⟨?_,fits.2.1 ▸ fits.1.2.1,correct ▸ (m.offered c).2.1,?_⟩
  · intro same
    exact free ⟨c,vertex_row_unique shape (m.offered c).1 (same ▸ fits.1.1)⟩
  · intro adjacent
    exact fits.2.2 ⟨fits.1.2.1,(m.offered c).2.1,adjacent⟩

private theorem only_one_attachment_row {m : Matching (system q shape)}
    {i j : At q} {c : {c // c ∈ m.colors}} {x y : OptionLabel}
    (freeI : ¬ Assigned m i) (freeJ : ¬ Assigned m j)
    (a : Attachable m i c x) (b : Attachable m j c y) : i = j := by
  have one := attach_exception freeI a
  rcases shape.one_exception one (attach_exception freeJ b) with same | swapped
  · exact vertex_row_unique shape a.1.1 (same.1.symm ▸ b.1.1)
  · exact (one.1 swapped.1).elim

private theorem shared_choice_same_row {m : Matching (system q shape)} {ts : Targets OptionLabel}
    (encoded : Encodes (system q shape) m ts) {i j : At q} {y : Choice}
    (left : y ∈ (board q ts)[i.val]'((board_length q ts).symm ▸ i.isLt))
    (right : y ∈ (board q ts)[j.val]'((board_length q ts).symm ▸ j.isLt)) : i = j := by
  rcases (board_at encoded i y).mp left with ⟨_,atI⟩ | ⟨freeI,c,atI,x,attachI⟩
  · rcases (board_at encoded j y).mp right with ⟨_,atJ⟩ | ⟨_,d,atJ,_,_⟩
    · exact Fin.ext (ticket_injective (atI.symm.trans atJ))
    · exact (ticket_ne_code i.val d.val (atI.symm.trans atJ)).elim
  · rcases (board_at encoded j y).mp right with ⟨_,atJ⟩ | ⟨freeJ,d,atJ,z,attachJ⟩
    · exact (code_ne_ticket c.val j.val (atI.symm.trans atJ)).elim
    · have tag : c = d := Subtype.ext (code_injective (atI.symm.trans atJ))
      exact only_one_attachment_row freeI freeJ attachI (tag.symm ▸ attachJ)

def localCheck (q : Input) (ts : Targets OptionLabel) : Bool :=
  (board q ts).all (fun row => !row.isEmpty)

/-- Under the shape condition a color on the fixed matching can serve at most one extra row.
A nonempty menu per row already gives distinct representatives. -/
theorem localCheck_same {m : Matching (system q shape)} {ts : Targets OptionLabel}
    (encoded : Encodes (system q shape) m ts) : localCheck q ts = check q ts := by
  classical
  apply Bool.eq_iff_iff.mpr
  rw [localCheck,check,List.all_eq_true,decideMatch_exact]
  constructor
  · intro all
    let entry (i : At q) := (board q ts)[i.val]'((board_length q ts).symm ▸ i.isLt)
    have inBoard (i : At q) : entry i ∈ board q ts := List.getElem_mem _
    have row (i : At q) : (!(entry i).isEmpty) = true := all _ (inBoard i)
    have available (i : At q) : ∃ y, y ∈ entry i :=
      List.isEmpty_eq_false_iff_exists_mem.mp (by simpa only [Bool.not_eq_true'] using row i)
    let pick (i : At q) := Classical.choose (available i)
    have listed (i : At q) : pick i ∈ entry i := Classical.choose_spec (available i)
    refine board_has.mpr ⟨pick,fun i j same => ?_,listed⟩
    have onJ : pick i ∈ entry j := by
      rw [same]
      exact listed j
    exact shared_choice_same_row encoded (listed i) onJ
  · rintro ⟨pick,_,listed⟩ row present
    obtain ⟨i,inside,atRow⟩ := List.mem_iff_getElem.mp present
    have nonempty : row.isEmpty = false := List.isEmpty_eq_false_iff_exists_mem.mpr
      ⟨pick ⟨i,inside⟩,atRow ▸ listed ⟨i,inside⟩⟩
    simpa only [Bool.not_eq_true'] using nonempty

end CanonicalResidual.ChoiceCapacity.Transversal.Deficit.MaximumRepair
