import ResidualChoiceCapacity

namespace CanonicalResidual.ChoiceCapacity

abbrev Targets (A : Type) := List (Nat × A)

def missing {A C : Type} [DecidableEq C] (color : A → C) (xs : List A) (e : Nat × A) : Bool :=
  !(xs.map color).contains (color e.2)

def step {A C : Type} [DecidableEq C] (color : A → C) (targets : Targets A) (xs : List A) : List A :=
  match targets.find? (missing color xs) with
  | none => xs
  | some e => xs.set e.1 e.2

def repair {A C : Type} [DecidableEq C] (color : A → C) (targets : Targets A) (xs : List A) : List A :=
  (step color targets)^[targets.length] xs

section Exact

variable {A C : Type} [DecidableEq C] {n : Nat} (p : System (Fin n) A C)

def read (xs : List A) (h : xs.length = n) (i : Fin n) : A := xs[i.val]'(h.symm ▸ i.isLt)

def Encodes (m : Matching p) (targets : Targets A) : Prop :=
  ∀ e, e ∈ targets ↔ ∃ c : {c // c ∈ m.colors}, e = ((m.row c).val,m.option c)

theorem Encodes.enough {m : Matching p} {targets : Targets A} (encoded : Encodes p m targets) :
    m.colors.card ≤ targets.length := by
  have keeps : m.colors ⊆ (targets.map (fun e => p.color e.2)).toFinset := by
    intro c hc
    let label : {c // c ∈ m.colors} := ⟨c,hc⟩
    have listed := (encoded _).mpr ⟨label,rfl⟩
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,listed,m.correct label⟩)
  exact (Finset.card_le_card keeps).trans (by simpa using List.toFinset_card_le (targets.map (fun e => p.color e.2)))

private theorem read_congr {xs ys : List A} (same : xs = ys) (hx : xs.length = n) (hy : ys.length = n) :
    read xs hx = read ys hy := by
  subst ys
  rfl

private theorem read_set (xs : List A) (h : xs.length = n) (i : Fin n) (a : A) :
    read (xs.set i.val a) (List.length_set.trans h) = Function.update (read xs h) i a := by
  funext j
  by_cases same : j = i
  · subst j; simp [read]
  · have off : i.val ≠ j.val := fun eq => same (Fin.ext eq.symm)
    simp [read,List.getElem_set_ne off,Function.update_of_ne same]

private theorem missing_iff (xs : List A) (h : xs.length = n) (e : Nat × A) :
    missing p.color xs e = true ↔ p.color e.2 ∉ used p (read xs h) := by
  have member : ((xs.map p.color).contains (p.color e.2)) = true ↔ p.color e.2 ∈ xs.map p.color :=
    List.contains_iff_mem
  rw [missing,Bool.not_eq_true',Bool.eq_false_iff]
  apply not_congr
  rw [member,mem_used,List.mem_map]
  constructor
  · rintro ⟨a,seen,eq⟩
    obtain ⟨i,ib,atI⟩ := List.mem_iff_getElem.mp seen
    exact ⟨⟨i,h ▸ ib⟩,(congrArg p.color atI).trans eq⟩
  · rintro ⟨i,eq⟩
    exact ⟨read xs h i,List.getElem_mem _,eq⟩

theorem step_length (color : A → C) (targets : Targets A) (xs : List A) :
    (step color targets xs).length = xs.length := by
  unfold step
  split <;> simp

private theorem step_certificate (m : Matching p) {targets : Targets A} (encoded : Encodes p m targets)
    (xs : List A) (h : xs.length = n) (valid : Valid p (read xs h)) :
    let next := step p.color targets xs
    let hnext := (step_length p.color targets xs).trans h
    Valid p (read next hnext) ∧
      (m.colors ⊆ used p (read next hnext) ∨
        (aligned p m (read xs h)).card < (aligned p m (read next hnext)).card) := by
  intro next hnext
  cases found : targets.find? (missing p.color xs) with
  | none =>
    have all (c : {c // c ∈ m.colors}) : c.val ∈ used p (read xs h) := by
      have hit := (List.find?_eq_none.mp found) _ ((encoded _).mpr ⟨c,rfl⟩)
      by_contra absent
      exact hit ((missing_iff p xs h _).mpr (by simpa only [m.correct] using absent))
    have same : read next hnext = read xs h := read_congr (by simp [step,found]) hnext h
    rw [same]
    exact ⟨valid,Or.inl fun c hc => all ⟨c,hc⟩⟩
  | some entry =>
    obtain ⟨c,rfl⟩ := (encoded entry).mp (List.mem_of_find?_eq_some found)
    have fresh := (missing_iff p xs h _).mp (List.find?_some found)
    have result := exchange p m valid (c := c) (by simpa only [m.correct] using fresh)
    have readNext : read next hnext = Function.update (read xs h) (m.row c) (m.option c) := by
      have same : next = xs.set (m.row c).val (m.option c) := by simp [next,step,found]
      rw [read_congr same hnext (List.length_set.trans h)]
      exact read_set xs h (m.row c) (m.option c)
    rw [readNext]
    exact ⟨result.1,Or.inr (Finset.card_lt_card result.2)⟩

private theorem stable_of_covered (m : Matching p) {targets : Targets A} (encoded : Encodes p m targets)
    (xs : List A) (h : xs.length = n) (covered : m.colors ⊆ used p (read xs h)) :
    step p.color targets xs = xs := by
  have none : targets.find? (missing p.color xs) = none := List.find?_eq_none.mpr (by
    intro e hit absent
    obtain ⟨c,rfl⟩ := (encoded e).mp hit
    have no := (missing_iff p xs h _).mp absent
    exact no (by simpa only [m.correct] using covered c.property))
  simp [step,none]

theorem iterate_length (color : A → C) (targets : Targets A) (xs : List A) (i : Nat) :
    ((step color targets)^[i] xs).length = xs.length := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply',step_length,ih]

theorem repair_correct (m : Matching p) {targets : Targets A} (encoded : Encodes p m targets)
    (xs : List A) (h : xs.length = n)
    (valid : Valid p (read xs h)) :
    let out := repair p.color targets xs
    let lengthEq := (iterate_length p.color targets xs targets.length).trans h
    Valid p (read out lengthEq) ∧ m.colors ⊆ used p (read out lengthEq) := by
  have progress (i : Nat) :
      let current := (step p.color targets)^[i] xs
      let size := (iterate_length p.color targets xs i).trans h
      Valid p (read current size) ∧
        (m.colors ⊆ used p (read current size) ∨ i ≤ (aligned p m (read current size)).card) := by
    induction i with
    | zero => exact ⟨valid,Or.inr (Nat.zero_le _)⟩
    | succ i ih =>
      let current := (step p.color targets)^[i] xs
      have size : current.length = n := (iterate_length p.color targets xs i).trans h
      change Valid p (read current size) ∧ _ at ih
      have stepProof := step_certificate p m encoded current size ih.1
      let next := step p.color targets current
      have nextSize : next.length = n := (step_length p.color targets current).trans size
      have goes : ((step p.color targets)^[i + 1] xs) = next := Function.iterate_succ_apply' ..
      change Valid p (read _ _) ∧ (m.colors ⊆ used p (read ((step p.color targets)^[i + 1] xs) _) ∨
        _ ≤ (aligned p m (read ((step p.color targets)^[i + 1] xs) _)).card)
      rw [read_congr goes ((iterate_length p.color targets xs (i + 1)).trans h) nextSize]
      refine ⟨stepProof.1,?_⟩
      rcases ih.2 with covered | rank
      · have stable := stable_of_covered p m encoded current size covered
        left
        have same : read next nextSize = read current size := read_congr stable nextSize size
        rw [same]
        exact covered
      · exact stepProof.2.imp_right (fun increased => Nat.succ_le_of_lt (rank.trans_lt increased))
  intro out size
  obtain ⟨good,covered | full⟩ := progress targets.length
  · exact ⟨good,covered⟩
  · refine ⟨good,fun c hc => ?_⟩
    have ceiling : (Finset.univ : Finset {c // c ∈ m.colors}).card = m.colors.card := by simp
    have all : aligned p m (read out size) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (ceiling.symm ▸ (Encodes.enough p encoded).trans full)
    let label : {c // c ∈ m.colors} := ⟨c,hc⟩
    have belongs : label ∈ aligned p m (read out size) := by simp [all]
    exact (mem_used p).mpr ⟨m.row label,(mem_aligned p m _ label).mp belongs⟩

end Exact

end CanonicalResidual.ChoiceCapacity
