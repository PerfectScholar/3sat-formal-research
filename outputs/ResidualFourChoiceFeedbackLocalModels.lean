import ResidualFourChoiceCofactorFeedbackNative

/-! Characterize the actual partial probe by the clauses it sees, and
    characterize a live fixed point by the remaining local models. -/
namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ClauseInput.CofactorLearning.Feedback

open Cslib.Logic.PL Cslib.Complexity

def touches (p : Key) (r : Clause Nat) : Bool :=
  r.any fun l => (l.1 == p.1.1) || (l.1 == p.2.1)

theorem touches_exact (p : Key) (r : Clause Nat) :
    touches p r = true ↔ ∃ l ∈ r, l.1 = p.1.1 ∨ l.1 = p.2.1 := by
  simp [touches,List.any_eq_true,Bool.or_eq_true]

def visible (f : CNF Nat) (p : Key) : CNF Nat :=
  f.filter fun r => LocalBinary.isBinary r || touches p r

theorem visible_mem (f : CNF Nat) (p : Key) (r : Clause Nat) :
    r ∈ visible f p ↔ r ∈ f ∧
      (r.length ≤ 2 ∨ ∃ l ∈ r, l.1 = p.1.1 ∨ l.1 = p.2.1) := by
  simp [visible,LocalBinary.isBinary,Bool.or_eq_true,touches_exact]

private theorem noTouch_filter {p : Key} {r : Clause Nat}
    (away : ¬ ∃ l ∈ r, l.1 = p.1.1 ∨ l.1 = p.2.1) (l : Literal Nat)
    (name : l.1 = p.1.1 ∨ l.1 = p.2.1) : r.filter (· ≠ l) = r := by
  apply List.filter_eq_self.mpr
  intro m used
  apply decide_eq_true
  exact fun eq => away ⟨m,used,eq.symm ▸ name⟩

theorem visible_cofactor_mem {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) {p : Key}
    (ok : literalCompatible p.1 p.2 = true) (c : Clause Nat) :
    c ∈ (seed f p).2.1 ↔ c ∈ cofactor (visible f p) p := by
  simp only [seed,LocalBinary.start,List.mem_filter,LocalBinary.isBinary,decide_eq_true_eq,
    cofactor,ite_eq_left ok]
  constructor
  · rintro ⟨used,thin⟩
    obtain ⟨after,seen,survives,eq⟩ := CNF.mem_restrict.mp used
    obtain ⟨before,original,prior,cut⟩ := CNF.mem_restrict.mp seen
    have detectable : before ∈ visible f p := by
      apply (visible_mem ..).mpr
      refine ⟨original,?_⟩
      by_cases near : ∃ l ∈ before, l.1 = p.1.1 ∨ l.1 = p.2.1
      · exact .inr near
      · have sameFirst := noTouch_filter near (p.1.1,!p.1.2) (Or.inl rfl)
        have noChange : before = after := sameFirst.symm.trans cut
        have sameSecond := noTouch_filter near (p.2.1,!p.2.2) (Or.inr rfl)
        have same : before = c := sameSecond.symm.trans (by rwa [← noChange] at eq)
        exact .inl (same.symm ▸ thin)
    exact CNF.mem_restrict.mpr ⟨after,CNF.mem_restrict.mpr ⟨before,detectable,prior,cut⟩,survives,eq⟩
  · intro used
    obtain ⟨after,seen,survives,eq⟩ := CNF.mem_restrict.mp used
    obtain ⟨before,detectable,prior,cut⟩ := CNF.mem_restrict.mp seen
    obtain ⟨original,why⟩ := (visible_mem ..).mp detectable
    have stayed : after ∈ f.restrict p.1.1 p.1.2 :=
      CNF.mem_restrict.mpr ⟨before,original,prior,cut⟩
    have final : c ∈ (f.restrict p.1.1 p.1.2).restrict p.2.1 p.2.2 :=
      CNF.mem_restrict.mpr ⟨after,stayed,survives,eq⟩
    have s1 : after.Sublist before := cut ▸ List.filter_sublist
    have s2 : c.Sublist after := eq ▸ List.filter_sublist
    have smaller := s2.trans s1
    refine ⟨final,?_⟩
    rcases why with short | ⟨l,hl,near⟩
    · exact smaller.length_le.trans short
    · have absent : l ∉ c := by
        intro inC
        rcases near with left | right
        · exact CNF.fst_ne_of_mem_restrict stayed (s2.subset inC) left
        · exact CNF.fst_ne_of_mem_restrict final inC right
      have strict : c.length < before.length :=
        Nat.lt_of_le_of_ne smaller.length_le (fun same => absent (by rwa [smaller.eq_of_length same]))
      have large := width before original
      omega

theorem seed_not_ready {f : CNF Nat} {p : Key} {r : Clause Nat} (used : r ∈ f)
    (long : r.length = 3) (ok : literalCompatible p.1 p.2 = true)
    (away : ¬ ∃ l ∈ r, l.1 = p.1.1 ∨ l.1 = p.2.1) :
    (seed f p).2.2 = false := by
  have firstAbsent : (p.1.1,p.1.2) ∉ r := fun bad => away ⟨_,bad,Or.inl rfl⟩
  have secondAbsent : (p.2.1,p.2.2) ∉ r := fun bad => away ⟨_,bad,Or.inr rfl⟩
  have firstSame := noTouch_filter away (p.1.1,!p.1.2) (Or.inl rfl)
  have secondSame := noTouch_filter away (p.2.1,!p.2.2) (Or.inr rfl)
  have first : r ∈ f.restrict p.1.1 p.1.2 :=
    CNF.mem_restrict.mpr ⟨r,used,firstAbsent,firstSame⟩
  have second : r ∈ cofactor f p := by
    rw [cofactor,ite_eq_left ok]
    exact CNF.mem_restrict.mpr ⟨r,first,secondAbsent,secondSame⟩
  have wide : r ∈ (LocalBinary.start (cofactor f p)).2 :=
    List.mem_filter.mpr ⟨second,by simp [LocalBinary.isBinary,long]⟩
  apply Bool.eq_false_of_not_eq_true
  intro empty
  have no : (LocalBinary.start (cofactor f p)).2 = [] := List.isEmpty_iff.mp empty
  rw [no] at wide
  exact List.not_mem_nil wide

def LocalModel (f g : CNF Nat) (p : Key) : Prop :=
  ∃ a, (visible f p ++ g).eval a = true ∧ Fits a p

theorem localModel_exact (f g : CNF Nat) (p : Key) :
    LocalModel f g p ↔ ∃ a, Fits a p ∧ g.eval a = true ∧
      ∀ r ∈ f, (r.length ≤ 2 ∨ ∃ l ∈ r, l.1 = p.1.1 ∨ l.1 = p.2.1) → r.eval a = true := by
  constructor
  · rintro ⟨a,model,pins⟩
    rw [CNF.eval_append,Bool.and_eq_true_iff] at model
    exact ⟨a,pins,model.2,fun r hr see =>
      (CNF.eval_eq_true_iff ..).mp model.1 r ((visible_mem ..).mpr ⟨hr,see⟩)⟩
  · rintro ⟨a,pins,board,seen⟩
    refine ⟨a,?_,pins⟩
    rw [CNF.eval_append,Bool.and_eq_true_iff]
    exact ⟨(CNF.eval_eq_true_iff ..).mpr fun r hr =>
      seen r ((visible_mem ..).mp hr).1 ((visible_mem ..).mp hr).2,board⟩

theorem probe_sat_iff_local {f g : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3)
    (thin : Thin g) {p : Key} (ok : literalCompatible p.1 p.2 = true) :
    TwoSAT.solve ((seed f p).2.1 ++ cofactor g p) = true ↔ LocalModel f g p := by
  have baseThin : Thin (seed f p).2.1 := LocalBinary.start_binary _
  have appended : Thin ((seed f p).2.1 ++ cofactor g p) :=
    fun c used => (List.mem_append.mp used).elim (baseThin c) (cofactor_thin thin p c)
  rw [TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT,and_iff_right appended,LocalModel,← cofactor_exact,
    cofactor_append (visible f p) g ok]
  apply exists_congr
  intro a
  simp only [CNF.eval_append,Bool.and_eq_true_iff]
  apply and_congr_left
  intro _
  simp only [CNF.eval_eq_true_iff]
  constructor
  · intro yes c used
    exact yes c ((visible_cofactor_mem width ok c).mpr used)
  · intro yes c used
    exact yes c ((visible_cofactor_mem width ok c).mp used)

theorem reply_reject_iff {f g : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3)
    (thin : Thin g) {e : Entry} (present : e ∈ prepare f) :
    reply e g = some false ↔ ¬ LocalModel f g e.1 := by
  obtain ⟨p,used,rfl⟩ := List.mem_map.mp present
  have iffModel := probe_sat_iff_local width thin (key_compatible used)
  change reply (seed f p) g = some false ↔ ¬ LocalModel f g p
  unfold reply
  rw [show (seed f p).1 = p from rfl]
  cases success : TwoSAT.solve ((seed f p).2.1 ++ cofactor g p) with
  | false => simp [success,← iffModel]
  | true =>
      cases ready : (seed f p).2.2 <;> simp [success,ready,← iffModel]

theorem prepare_nodup (f : CNF Nat) : (prepare f).Nodup :=
  (keys_nodup f).map (fun _ _ eq => congrArg Prod.fst eq)

theorem live_fixed_iff {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3)
    {bank : Stock} (sub : bank.Sublist (prepare f)) (alive : TwoSAT.solve (denials bank) = true) :
    step (prepare f) bank = bank ↔
      ∀ e ∈ prepare f, e ∉ bank → LocalModel f (denials bank) e.1 := by
  classical
  let stock := prepare f
  have local_iff {e : Entry} (used : e ∈ stock) :=
    reply_reject_iff width (denial_thin bank) used
  constructor
  · intro fixed e used absent
    by_contra no
    have rejected := (local_iff used).mpr no
    have new : e ∈ step stock bank := by
      rw [step,ite_eq_left alive]
      exact List.mem_filter.mpr ⟨used,by simp [rejected]⟩
    exact absent (fixed ▸ new)
  · intro keeps
    have retained := step_retains sub
    have included : step stock bank ⊆ bank := by
      intro e used
      have membership : e ∈ stock.filter
          (fun u => bank.contains u || reply u (denials bank) == some false) := by
        simpa only [step,ite_eq_left alive] using used
      obtain ⟨prior,bad⟩ := List.mem_filter.mp membership
      rcases Bool.or_eq_true_iff.mp bad with inside | denied
      · exact List.contains_iff_mem.mp inside
      · by_contra missing
        exact ((local_iff prior).mp (beq_iff_eq.mp denied)) (keeps e prior missing)
    have unique : (step stock bank).Nodup := (prepare_nodup f).sublist (step_sublist ..)
    have cap := unique.length_le_of_subset included
    exact (retained.eq_of_length (Nat.le_antisymm retained.length_le cap)).symm

theorem close_empty_iff {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) :
    close (prepare f) = [] ↔ ∀ p ∈ keys f, LocalModel f [] p := by
  let stock := prepare f
  have empty : denials [] = [] := rfl
  have alive : TwoSAT.solve (denials []) = true := by decide
  have law := live_fixed_iff width (List.nil_sublist stock) alive
  constructor
  · intro done p used
    have fixed : step stock [] = [] := by simpa [stock,done] using close_fixed stock
    have pos := (law.mp fixed) (seed f p) (List.mem_map_of_mem used) (by simp)
    exact pos
  · intro all
    have fixed : step stock [] = [] := law.mpr (by
      intro e used _
      obtain ⟨p,fromKeys,rfl⟩ := List.mem_map.mp used
      exact all p fromKeys)
    change close stock = []
    rw [close,(trace_invariant stock _).1]
    exact Function.iterate_fixed fixed _

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ClauseInput.CofactorLearning.Feedback
