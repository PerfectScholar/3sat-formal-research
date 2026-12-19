import ResidualPairExactRowBlocker

/-! Recover the unique set of literals of a nonconstant one-clause projection. -/
namespace CanonicalResidual.PairExactRow

open Cslib.Logic.PL
open PairProjection (Input phase localProjection outsideRows)

private theorem unit_eval (l : Literal Nat) (a : Nat → Bool) :
    CNF.eval a [[l]] = true ↔ l.eval a = true := by
  simp [CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil]

def literalCovers (p : Input) (l : Literal Nat) : Bool :=
  JointPhaseCover.covers ([[l]],JointPivot.pool p)

theorem literalCovers_exact (p : Input) (l : Literal Nat) : literalCovers p l = true ↔
    ∀ a : Nat → Bool, l.eval a = true → (localProjection p).eval a = true := by
  rw [literalCovers,JointPhaseCover.covers_spec _ _ (by rfl) (by simp)]
  simp only [unit_eval,JointPivot.pool_eval]

def recover (p : Input) (s : Clause Nat) : Clause Nat :=
  s.dedup.filter (literalCovers p)

theorem recover_mem {p : Input} {s : Clause Nat} {l : Literal Nat} :
    l ∈ recover p s ↔ l ∈ s ∧ literalCovers p l = true := by
  simp [recover]

theorem recover_sublist (p : Input) (s : Clause Nat) : (recover p s).Sublist s :=
  List.filter_sublist.trans (List.dedup_sublist _)

theorem recover_forward {p : Input} {s : Clause Nat} {a : Nat → Bool} (good : (recover p s).eval a = true) :
    (localProjection p).eval a = true := by
  obtain ⟨l,used,yes⟩ := (Clause.eval_eq_true_iff ..).mp good
  exact ((literalCovers_exact p l).mp (recover_mem.mp used).2) a ((Literal.eval_eq_true_iff ..).mpr yes)

private theorem update_keeps_false {r : Clause Nat} {a : Nat → Bool} {l : Literal Nat}
    (off : r.eval a = false) (absent : l ∉ r) :
    r.eval (Function.update a l.1 l.2) = false := by
  apply (Clause.eval_eq_false_iff ..).mpr
  intro k used
  by_cases eq : k.1 = l.1
  · have different : k.2 ≠ l.2 := fun h => absent ((Prod.ext eq h) ▸ used)
    rw [eq,Function.update_self]
    cases hk : k.2 <;> cases hl : l.2 <;> simp_all
  · rw [Function.update_of_ne eq]
    exact (Clause.eval_eq_false_iff ..).mp off k used

private theorem updates_true (a : Nat → Bool) (l : Literal Nat) :
    l.eval (Function.update a l.1 l.2) = true :=
  (Literal.eval_eq_true_iff ..).mpr (Function.update_self ..)

theorem literal_characterization {p : Input} {r : Clause Nat} (equiv : ∀ a : Nat → Bool,
    (localProjection p).eval a = true ↔ r.eval a = true) (off : ∃ a : Nat → Bool, r.eval a = false)
    (l : Literal Nat) : literalCovers p l = true ↔ l ∈ r := by
  rw [literalCovers_exact]
  constructor
  · intro yes
    by_contra absent
    obtain ⟨a,ha⟩ := off
    have hit := (equiv _).mp (yes _ (updates_true a l))
    rw [update_keeps_false ha absent] at hit
    exact Bool.false_ne_true hit
  · intro used a yes
    exact (equiv a).mpr ((Clause.eval_eq_true_iff ..).mpr ⟨l,used,(Literal.eval_eq_true_iff ..).mp yes⟩)

theorem blocker_falsifiable {p : Input} {s : Clause Nat} (found : blocker p = some s) :
    ∃ a : Nat → Bool,s.eval a = false := by
  have fails : ¬ ∀ a : Nat → Bool,s.eval a = true := by
    intro valid
    exact Bool.false_ne_true ((blocker_some found).2.symm.trans ((SilentPivot.tautology_iff_eval s).mpr valid))
  obtain ⟨a,ha⟩ := not_forall.mp fails
  exact ⟨a,Bool.eq_false_iff.mpr ha⟩

private theorem blocker_entails {p : Input} {s : Clause Nat} (found : blocker p = some s)
    {a : Nat → Bool} (good : (localProjection p).eval a = true) : s.eval a = true :=
  (CNF.eval_eq_true_iff ..).mp ((distributed_eval p a).mpr good) s (blocker_some found).1

theorem recover_all_units {p : Input} {s : Clause Nat} (found : blocker p = some s) (l : Literal Nat) :
    l ∈ recover p s ↔ literalCovers p l = true := by
  refine ⟨fun used => (recover_mem.mp used).2,fun yes => recover_mem.mpr ⟨?_,yes⟩⟩
  by_contra absent
  obtain ⟨a,ha⟩ := blocker_falsifiable found
  have hit := (literalCovers_exact p l).mp yes _ (updates_true a l)
  exact Bool.false_ne_true ((update_keeps_false ha absent).symm.trans (blocker_entails found hit))

theorem recover_complete {p : Input} {s r : Clause Nat} (found : blocker p = some s)
    (equiv : ∀ a : Nat → Bool, (localProjection p).eval a = true ↔ r.eval a = true) :
    ∀ l : Literal Nat,l ∈ recover p s ↔ l ∈ r := by
  obtain ⟨a,ha⟩ := blocker_falsifiable found
  have disagree : r.eval a = false := Bool.eq_false_iff.mpr fun yes =>
    Bool.false_ne_true (ha.symm.trans (blocker_entails found ((equiv a).mpr yes)))
  intro l
  rw [recover_all_units found,literal_characterization equiv ⟨a,disagree⟩]

def entailsRecovered (p : Input) (r : Clause Nat) : Bool :=
  (JointPivot.pool p).all fun g => JointPivot.implies (g,[r])

theorem entailsRecovered_exact (p : Input) (r : Clause Nat)
    (width : ∀ c ∈ p.1,c.length ≤ 3) : entailsRecovered p r = true ↔
      ∀ a : Nat → Bool, (localProjection p).eval a = true → r.eval a = true := by
  have bankWidth (g : CNF Nat) (used : g ∈ JointPivot.pool p) : ∀ c ∈ g,c.length ≤ 2 := by
    simp only [JointPivot.pool,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl | rfl <;> exact PairProjection.local_phase_binary p _ _ width
  rw [entailsRecovered,List.all_eq_true]
  constructor
  · intro h a yes
    obtain ⟨g,used,model⟩ := (JointPivot.pool_eval p a).mpr yes
    have single := (JointPivot.implies_spec g [r] (bankWidth g used)).mp (h g used) a model
    exact (CNF.eval_eq_true_iff ..).mp single r (by simp)
  · intro h g used
    apply (JointPivot.implies_spec g [r] (bankWidth g used)).mpr
    intro a model
    have row := h a ((JointPivot.pool_eval p a).mp ⟨g,used,model⟩)
    simpa [CNF.eval_cons,CNF.eval_nil] using row

def verify (p : Input) (s : Clause Nat) : Option (CNF Nat) :=
  let r := recover p s
  if entailsRecovered p r then some [r] else none

def summarize (p : Input) : Option (CNF Nat) :=
  (blocker p).elim (some []) (verify p)

theorem summarize_exact {p : Input} {out : CNF Nat} (found : summarize p = some out)
    (width : ∀ c ∈ p.1,c.length ≤ 3) (a : Nat → Bool) :
    out.eval a = true ↔ (localProjection p).eval a = true := by
  cases h : blocker p with
  | none =>
    have eq : [] = out := by simpa [summarize,h] using found
    rw [← eq]
    simp [CNF.eval_nil,blocker_none h a]
  | some s =>
    have rExact : verify p s = some out := by simpa [summarize,h] using found
    change (if entailsRecovered p (recover p s) then some [recover p s] else none) = some out at rExact
    split at rExact
    · rename_i verdict
      cases rExact
      simp only [CNF.eval_cons,CNF.eval_nil,Bool.and_true]
      exact ⟨recover_forward,((entailsRecovered_exact p (recover p s) width).mp verdict) a⟩
    · simp at rExact

theorem summarize_complete {p : Input} {r : Clause Nat}
    (width : ∀ c ∈ p.1,c.length ≤ 3)
    (equiv : ∀ a : Nat → Bool, (localProjection p).eval a = true ↔ r.eval a = true) :
    (summarize p).isSome = true := by
  cases h : blocker p with
  | none => simp [summarize,h]
  | some s =>
    have same := recover_complete h equiv
    have yes : entailsRecovered p (recover p s) = true :=
      (entailsRecovered_exact p _ width).mpr fun a model => by
        obtain ⟨l,used,on⟩ := (Clause.eval_eq_true_iff ..).mp ((equiv a).mp model)
        exact (Clause.eval_eq_true_iff ..).mpr ⟨l,(same l).mpr used,on⟩
    simp [summarize,h,verify,yes]

theorem summarize_decides (p : Input) (width : ∀ c ∈ p.1,c.length ≤ 3) :
    (summarize p).isSome = true ↔ ∃ r : Clause Nat, ∀ a : Nat → Bool,
      (localProjection p).eval a = true ↔ r.eval a = true := by
  refine ⟨fun found => ?_,fun ⟨r,equiv⟩ => summarize_complete width equiv⟩
  cases h : blocker p with
  | none =>
    refine ⟨[(0,false),(0,true)],fun a => ?_⟩
    cases b : a 0 <;> simp [blocker_none h a,Clause.eval_cons,Clause.eval_nil,Literal.eval,b]
  | some s =>
    have yes : entailsRecovered p (recover p s) = true := by
      cases test : entailsRecovered p (recover p s) <;> simp [summarize,h,verify,test] at found ⊢
    have got : summarize p = some [recover p s] := by simp [summarize,h,verify,yes]
    refine ⟨recover p s,fun a => ?_⟩
    simpa [CNF.eval_cons,CNF.eval_nil] using (summarize_exact got width a).symm

theorem summarize_short {p : Input} {r : Clause Nat} (width : ∀ c ∈ p.1,c.length ≤ 3)
    (fit : r.length ≤ 3) (equiv : ∀ a : Nat → Bool, (localProjection p).eval a = true ↔ r.eval a = true) :
    ∃ out, summarize p = some out ∧ ∀ c ∈ out,c.length ≤ 3 := by
  cases h : blocker p with
  | none => exact ⟨[],by simp [summarize,h],by simp⟩
  | some s =>
    have found := summarize_complete width equiv
    have test : entailsRecovered p (recover p s) = true := by
      cases test : entailsRecovered p (recover p s) <;> simp [summarize,h,verify,test] at found ⊢
    refine ⟨[recover p s],by simp [summarize,h,verify,test],?_⟩
    intro c used
    have eq : c = recover p s := by simpa using used
    subst c
    have sub : recover p s ⊆ r := fun l hl => (recover_complete h equiv l).mp hl
    exact (List.Nodup.length_le_of_subset ((List.nodup_dedup s).filter _) sub).trans fit

theorem summarize_project {p : Input} {out : CNF Nat} (found : summarize p = some out)
    (width : ∀ c ∈ p.1,c.length ≤ 3) (a : Nat → Bool) :
    (outsideRows p ++ out).eval a = true ↔ ∃ b : Nat → Bool,
      (∀ v, v ≠ p.2.1 → v ≠ p.2.2 → b v = a v) ∧ p.1.eval b = true := by
  rw [← PairProjection.project_exact p a,PairProjection.project,CNF.eval_append,CNF.eval_append,
    Bool.and_eq_true,Bool.and_eq_true,summarize_exact found width a]

end CanonicalResidual.PairExactRow
