import ResidualChoiceMaximumRepair

namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit.MaximumRepair

open ConflictTransversal ConflictTransversal.ClassRelaxation

def verifyTargets (q : Input) (ts : Targets OptionLabel) : Bool :=
  distinctList (ts.map Prod.fst) && distinctList (ts.map (fun t => t.2.2)) &&
    ts.all (marked q).contains

def verifyMaximum (q : Input) (ts : Targets OptionLabel) : Bool :=
  verifyTargets q ts && (measure q q.1.1.length == some (q.1.1.length - ts.length))

def certifiesSat (q : Input) (ts : Targets OptionLabel) : Bool :=
  verifyMaximum q ts && localCheck q ts

theorem verifyTargets_exact {q : Input} {ts : Targets OptionLabel} :
    verifyTargets q ts = true ↔ (ts.map Prod.fst).Nodup ∧
      (ts.map (fun t => t.2.2)).Nodup ∧ ∀ t ∈ ts, t ∈ marked q := by
  simp only [verifyTargets,Bool.and_eq_true,distinctList,beq_iff_eq,List.nodup_iff_length_dedup_eq,
    List.all_eq_true,List.contains_iff_mem]
  tauto

theorem decoded_matching {q : Input} (shape : Shape q) {ts : Targets OptionLabel}
    (ok : verifyTargets q ts = true) :
    ∃ m : Matching (system q shape), Encodes (system q shape) m ts ∧ m.colors.card = ts.length := by
  classical
  obtain ⟨rows,labels,offered⟩ := verifyTargets_exact.mp ok
  let colors := (ts.map (fun t => t.2.2)).toFinset
  have source (c : {c // c ∈ colors}) : ∃ t ∈ ts, t.2.2 = c.val :=
    List.mem_map.mp (List.mem_toFinset.mp c.property)
  let mark (c : {c // c ∈ colors}) : Mark := Classical.choose (source c)
  have spec (c : {c // c ∈ colors}) : mark c ∈ ts ∧ (mark c).2.2 = c.val :=
    Classical.choose_spec (source c)
  have site (c : {c // c ∈ colors}) :=
    (marked_exact shape (mark c)).mp (offered _ (spec c).1)
  let row (c : {c // c ∈ colors}) : At q := ⟨(mark c).1,Classical.choose (site c)⟩
  have distinct : Function.Injective row := by
    intro a b eq
    have same : mark a = mark b := List.inj_on_of_nodup_map rows (spec a).1 (spec b).1
      (congrArg (fun i : At q => i.val) eq)
    exact Subtype.ext ((spec a).2.symm.trans ((congrArg (fun t : Mark => t.2.2) same).trans (spec b).2))
  let m : Matching (system q shape) :=
    ⟨colors,row,fun c => (mark c).2,distinct,fun c => Classical.choose_spec (site c),fun c => (spec c).2⟩
  refine ⟨m,?_,?_⟩
  · intro t
    constructor
    · intro included
      let key : {c // c ∈ colors} := ⟨t.2.2,List.mem_toFinset.mpr (List.mem_map_of_mem included)⟩
      have same : t = mark key := List.inj_on_of_nodup_map labels included (spec key).1 (spec key).2.symm
      exact ⟨key,same⟩
    · rintro ⟨c,rfl⟩
      exact (spec c).1
  · change colors.card = ts.length
    rw [show colors = (ts.map (fun t => t.2.2)).toFinset from rfl,List.toFinset_card_of_nodup labels,
      List.length_map]

theorem decoded_maximum {q : Input} (shape : Shape q) {ts : Targets OptionLabel}
    (ok : verifyMaximum q ts = true) :
    ∃ m : Matching (system q shape), Encodes (system q shape) m ts ∧
      (∀ other : Matching (system q shape), other.colors.card ≤ m.colors.card) := by
  have pair : verifyTargets q ts = true ∧
      (measure q q.1.1.length == some (q.1.1.length - ts.length)) = true := by
    simpa only [verifyMaximum,Bool.and_eq_true] using ok
  obtain ⟨good,rank⟩ := pair
  obtain ⟨m,encoded,size⟩ := decoded_matching shape good
  obtain ⟨best,largest⟩ := exists_maximum shape
  have measured := (measure_exact shape best largest q.1.1.length).trans
    (ite_eq_left (Nat.sub_le _ _))
  have same := Option.some.inj ((beq_iff_eq.mp rank).symm.trans measured)
  have m_le := matching_le_rows shape m
  have b_le := matching_le_rows shape best
  have cardEq : m.colors.card = best.colors.card := by omega
  exact ⟨m,encoded,fun other => cardEq.symm ▸ largest other⟩

theorem certifiesSat_sound {q : Input} (shape : Shape q) {ts : Targets OptionLabel}
    (yes : certifiesSat q ts = true) : HasTransversal q.1 := by
  have pair : verifyMaximum q ts = true ∧ localCheck q ts = true := by
    simpa only [certifiesSat,Bool.and_eq_true] using yes
  obtain ⟨valid,passed⟩ := pair
  obtain ⟨m,encoded,largest⟩ := decoded_maximum shape valid
  rw [localCheck_same encoded] at passed
  obtain ⟨pick,good,_⟩ := (check_maximum_exact encoded largest).mp passed
  exact (valid_iff_transversal shape).mp ⟨pick,good⟩


theorem encode_maximum {q : Input} (shape : Shape q) (m : Matching (system q shape))
    (largest : ∀ other : Matching (system q shape), other.colors.card ≤ m.colors.card) :
    ∃ ts, Encodes (system q shape) m ts ∧ verifyMaximum q ts = true := by
  classical
  let entry (c : {c // c ∈ m.colors}) : Mark := ((m.row c).val,m.option c)
  let ts := m.colors.attach.toList.map entry
  have reads : Encodes (system q shape) m ts := by
    intro e
    simp [ts,entry,eq_comm]
  have distinctRows : (ts.map Prod.fst).Nodup := by
    rw [show ts.map Prod.fst = m.colors.attach.toList.map (fun c => (m.row c).val) by simp [ts,entry]]
    exact (m.colors.attach.nodup_toList).map (fun _ _ eq => m.distinct (Fin.ext eq))
  have distinctColors : (ts.map (fun t => t.2.2)).Nodup := by
    rw [show ts.map (fun t => t.2.2) = m.colors.attach.toList.map Subtype.val by
      simp [ts,entry,Function.comp_def,show ∀ c : {c // c ∈ m.colors}, (m.option c).2 = c.val from m.correct]]
    exact (m.colors.attach.nodup_toList).map Subtype.val_injective
  have wellFormed : verifyTargets q ts = true := verifyTargets_exact.mpr
    ⟨distinctRows,distinctColors,fun e listed => by
      obtain ⟨c,rfl⟩ := (reads e).mp listed
      exact (marked_exact shape _).mpr ⟨(m.row c).isLt,m.offered c⟩⟩
  have size : ts.length = m.colors.card := by simp [ts]
  have measured : measure q q.1.1.length = some (q.1.1.length - ts.length) := by
    rw [size,measure_exact shape m largest,ite_eq_left (Nat.sub_le _ _)]
  exact ⟨ts,reads,by simp [verifyMaximum,wellFormed,measured]⟩

theorem certifiesSat_iff_exists {q : Input} (shape : Shape q) :
    HasTransversal q.1 ↔ ∃ ts, certifiesSat q ts = true := by
  classical
  constructor
  · intro sat
    obtain ⟨m,old,largest,encoded,accepted⟩ := (exists_maximum_check_iff shape).mp sat
    obtain ⟨pick,valid,fixed⟩ := (check_maximum_exact encoded largest).mp accepted
    obtain ⟨ts,reads,checked⟩ := encode_maximum shape m largest
    have answer := (check_maximum_exact reads largest).mpr ⟨pick,valid,fixed⟩
    exact ⟨ts,by simp [certifiesSat,checked,localCheck_same reads,answer]⟩
  · rintro ⟨ts,answer⟩
    exact certifiesSat_sound shape answer

end CanonicalResidual.ChoiceCapacity.Transversal.Deficit.MaximumRepair
