import ResidualSameScopeTrim

/-! A local prime subclause exposes exactly the pairwise constraints on
which polarities can be used for Horn propagation. -/
namespace CanonicalResidual.SameScopeTrim

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.Cofactor.HornBlock

def meet (mask a b : Nat → Bool) (v : Nat) : Bool :=
  if mask v then a v || b v else a v && b v

def MeetClosed (mask : Nat → Bool) (q : CNF Nat) : Prop :=
  ∀ a b, q.eval a = true → q.eval b = true → q.eval (meet mask a b) = true

def PairCondition (m : Nat → Bool) (r : Clause Nat) : Prop :=
  ∀ l ∈ r, ∀ k ∈ r, l ≠ k → l.eval m = true ∨ k.eval m = true

theorem eval_meet (l : Lit) (m a b : Nat → Bool) :
    l.eval (meet m a b) =
      if l.eval m then l.eval a || l.eval b else l.eval a && l.eval b := by
  rcases l with ⟨v,s⟩
  cases s <;> cases hm : m v <;> cases ha : a v <;> cases hb : b v <;>
    simp [meet,Literal.eval,hm,ha,hb]

private theorem rowChecks_pair (m : Nat → Bool) {r : Clause Nat} (unique : r.Nodup) :
    (Orientation.rowChecks r).eval m = true ↔ PairCondition m r := by
  induction r with
  | nil => simp [Orientation.rowChecks,PairCondition]
  | cons l ls ih =>
    obtain ⟨apart,each⟩ := List.nodup_cons.mp unique
    rw [Orientation.rowChecks_cons,CNF.eval_append,Bool.and_eq_true,ih each]
    rw [CNF.eval_eq_true_iff,List.forall_mem_map]
    simp only [Clause.eval_cons,Clause.eval_nil,Bool.or_false,Bool.or_eq_true]
    constructor
    · rintro ⟨head,tail⟩ x hx y hy different
      rcases List.mem_cons.mp hx with rfl | inX <;> rcases List.mem_cons.mp hy with rfl | inY
      · exact (different rfl).elim
      · exact head y inY
      · exact (head x inX).symm
      · exact tail x inX y inY different
    · intro all
      refine ⟨fun k used => all l List.mem_cons_self k (List.mem_cons_of_mem _ used) ?_,?_⟩
      · rintro rfl
        exact apart used
      · exact fun x hx y hy different =>
          all x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) different

private theorem row_meet {m a b : Nat → Bool} {r : Clause Nat} (pair : PairCondition m r)
    (left : r.eval a = true) (right : r.eval b = true) : r.eval (meet m a b) = true := by
  obtain ⟨l,hl,la⟩ := (Clause.eval_eq_true_iff ..).mp left
  obtain ⟨k,hk,kb⟩ := (Clause.eval_eq_true_iff ..).mp right
  have lYes : l.eval a = true := (Literal.eval_eq_true_iff ..).mpr la
  have kYes : k.eval b = true := (Literal.eval_eq_true_iff ..).mpr kb
  by_cases equal : l = k
  · subst k
    refine (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,(Literal.eval_eq_true_iff ..).mp ?_⟩
    simp [eval_meet,lYes,kYes]
  · rcases pair l hl k hk equal with leftChosen | rightChosen
    · exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,(Literal.eval_eq_true_iff ..).mp
        (by simp [eval_meet,leftChosen,lYes])⟩
    · exact (Clause.eval_eq_true_iff ..).mpr ⟨k,hk,(Literal.eval_eq_true_iff ..).mp
        (by simp [eval_meet,rightChosen,kYes])⟩

private theorem other_false {r : Clause Nat} {a : Nat → Bool} {l t : Lit}
    (no : (drop r l).eval a = false) (used : t ∈ r) (different : t ≠ l) :
    t.eval a = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  have hit : (drop r l).eval a = true :=
    (Clause.eval_eq_true_iff ..).mpr ⟨t,List.mem_filter.mpr ⟨used,by simp [different]⟩,
      (Literal.eval_eq_true_iff ..).mp yes⟩
  exact Bool.noConfusion (no.symm.trans hit)

theorem lower_pair_of_closed {f : CNF Nat} {r : Clause Nat} (used : r ∈ f)
    (small : r.length ≤ 3) {m : Nat → Bool} (closed : MeetClosed m (group f r)) :
    PairCondition m (lower f r) := by
  intro l hl k hk apart
  by_contra no
  have lno : l.eval m = false := Bool.eq_false_iff.mpr (fun h => no (Or.inl h))
  have kno : k.eval m = false := Bool.eq_false_iff.mpr (fun h => no (Or.inr h))
  obtain ⟨a,ha,exceptL⟩ := lower_essential small hl
  obtain ⟨b,hb,exceptK⟩ := lower_essential small hk
  have model := lower_consequence used small (closed a b ha hb)
  obtain ⟨t,ht,value⟩ := (Clause.eval_eq_true_iff ..).mp model
  have yes : t.eval (meet m a b) = true := (Literal.eval_eq_true_iff ..).mpr value
  by_cases left : t = l
  · subst t
    have falseB := other_false exceptK hl apart
    rw [eval_meet,lno,falseB] at yes
    simp at yes
  · by_cases right : t = k
    · subst t
      have falseA := other_false exceptL hk apart.symm
      rw [eval_meet,kno,falseA] at yes
      contradiction
    · have falseA := other_false exceptL ht left
      have falseB := other_false exceptK ht right
      rw [eval_meet,falseA,falseB] at yes
      simp at yes

private theorem checks_lowered (f : CNF Nat) (m : Nat → Bool) :
    (Orientation.checks (lowered f)).eval m = true ↔
      ∀ r ∈ f, PairCondition m (lower f r) := by
  simp only [Orientation.checks,lowered,List.flatMap_map,CNF.eval_eq_true_iff,List.forall_mem_flatMap]
  refine forall_congr' (fun r => imp_congr_right fun _ => ?_)
  simpa only [CNF.eval_eq_true_iff] using rowChecks_pair m (lower_nodup f r)

theorem semantic_orientation (f : CNF Nat) (small : ∀ r ∈ f, r.length ≤ 3) (m : Nat → Bool) :
    (Orientation.checks (lowered f)).eval m = true ↔ ∀ r ∈ f, MeetClosed m (group f r) := by
  rw [checks_lowered]
  constructor
  · intro all r _ a b ha hb
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c hc
    obtain ⟨old,same⟩ := List.mem_filter.mp hc
    have shared : group f r = group f c := groups_same same
    have left := lower_consequence old (small c old) (shared ▸ ha)
    have right := lower_consequence old (small c old) (shared ▸ hb)
    obtain ⟨l,hl,holds⟩ := (Clause.eval_eq_true_iff ..).mp (row_meet (all c old) left right)
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,(lower_sublist f c).subset hl,holds⟩
  · intro closed r used
    exact lower_pair_of_closed used (small r used) (closed r used)

theorem common_orientation (f : CNF Nat) (small : ∀ r ∈ f, r.length ≤ 3) :
    TwoSAT.solve (Orientation.checks (lowered f)) = true ↔
      ∃ m, ∀ r ∈ f, MeetClosed m (group f r) := by
  rw [TwoSAT.solve_eq_true_iff,and_iff_right (Orientation.checks_width _)]
  exact exists_congr (semantic_orientation f small)

end CanonicalResidual.SameScopeTrim
