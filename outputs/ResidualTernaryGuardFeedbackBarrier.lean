import ResidualTernaryGuardFeedbackNative
import ResidualTernarySharedGuardExamples

/-! Local extension around each pin can make every round of binary feedback tautological. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning

open Cslib.Logic.PL Cslib.Complexity
open SemanticJointPivot (Binary)

structure Patchable (s : State) (R : Nat → Bool → Assignment → Prop) : Prop where
  value : ∀ v ∈ guards s, ∀ p a, R v p a → a v = p
  live : ∀ v ∈ guards s, ∀ p, ∃ a, R v p a
  join : ∀ v ∈ guards s, ∀ x y (a : Assignment), ∃ p t, R v p t ∧ t x = a x ∧ t y = a y
  pair : ∀ v ∈ guards s, ∀ p, ∀ b ∈ s.2, ∀ c ∈ s.2, ∀ x y a, R v p a →
    ∃ t, R v p t ∧ t x = a x ∧ t y = a y ∧ Model b t ∧ Model c t

private theorem clause_agree {a b : Assignment} {r : Clause Nat} {x y : Nat}
    (uses : ∀ l ∈ r, l.1 = x ∨ l.1 = y) (hx : a x = b x) (hy : a y = b y) : r.eval a = r.eval b :=
  Clause.eval_congr fun l hl => (uses l hl).elim (fun eq => eq.symm ▸ hx) (fun eq => eq.symm ▸ hy)

theorem pinned_closure_holds {s : State} {R : Nat → Bool → Assignment → Prop} (patch : Patchable s R)
    (valid : CheckedInput s) {g : Form} (taut : ∀ a : Assignment, g.eval a = true)
    {v : Nat} (seen : v ∈ guards s) (p : Bool) {a : Assignment} (fits : R v p a) :
    (closed (g,s.2) v p).eval a = true := by
  let q := pin (g,s.2) v p
  have all (n : Nat) : ∀ t : Assignment, R v p t →
      (((Feedback.Pairwise.teach (Feedback.plan q))^[n] (Feedback.seed q))).eval t = true := by
    induction n with
    | zero =>
      intro t ht
      have base : q.1.eval t = true := by
        simpa [q,pin,CNF.eval_cons,Clause.eval_cons,Literal.eval,taut t] using patch.value v seen p t ht
      exact (CNF.eval_eq_true_iff ..).mpr fun r hr =>
        (CNF.eval_eq_true_iff ..).mp base r (List.contains_iff_mem.mp (List.mem_filter.mp hr).2)
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      intro t ht
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r hr
      obtain ⟨inside,test⟩ := List.mem_filter.mp hr
      rcases (Feedback.Pairwise.admits_exact (Feedback.Pairwise.rounds_binary q n) valid.2 r).mp test with
        old | ⟨b,hb,c,hc,use⟩
      · exact (CNF.eval_eq_true_iff ..).mp (ih t ht) r old
      · obtain ⟨x,y,scope⟩ := Feedback.Pairwise.test_names r (Feedback.catalog_mem.mp inside).1
        obtain ⟨u,ok,hx,hy,first,second⟩ := patch.pair v seen p b hb c hc x y t ht
        exact (clause_agree scope hx hy) ▸ use u (ih u ok) first second
  exact all _ a fits

theorem agreed_taut {s : State} {R : Nat → Bool → Assignment → Prop} (patch : Patchable s R)
    (valid : CheckedInput s) {g : Form} (taut : ∀ a : Assignment, g.eval a = true)
    {v : Nat} (seen : v ∈ guards s) {r : Clause Nat} (short : r.length ≤ 2)
    (yes : agrees (report (g,s.2) v) r = true) (a : Assignment) : r.eval a = true := by
  have stays (p : Bool) : TwoSAT.solve (closed (g,s.2) v p) = true := by
    obtain ⟨t,ok⟩ := patch.live v seen p
    exact (TwoSAT.solve_eq_true_iff_mem _).mpr (mem_TwoSAT.mpr
      ⟨Feedback.Pairwise.train_binary _,t,pinned_closure_holds patch valid taut seen p ok⟩)
  have reads : r ∈ closed (g,s.2) v false ∧ r ∈ closed (g,s.2) v true := by
    simpa [agrees,report,support,armResult,stays false,stays true] using yes
  obtain ⟨x,y,scope⟩ := Feedback.Pairwise.test_names r short
  obtain ⟨p,t,ok,hx,hy⟩ := patch.join v seen x y a
  have used : r ∈ closed (g,s.2) v p := by cases p; exact reads.1; exact reads.2
  exact (clause_agree scope hx hy) ▸
    (CNF.eval_eq_true_iff ..).mp (pinned_closure_holds patch valid taut seen p ok) r used

theorem rounds_taut {s : State} {R : Nat → Bool → Assignment → Prop} (patch : Patchable s R)
    (valid : CheckedInput s) (taut : ∀ a : Assignment, s.1.eval a = true) (n : Nat) (a : Assignment) :
    (rounds s n).eval a = true := by
  induction n generalizing a with
  | zero =>
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    exact (CNF.eval_eq_true_iff ..).mp (taut a) r (List.contains_iff_mem.mp (List.mem_filter.mp hr).2)
  | succ n ih =>
    change (((cycle (plan s))^[n+1] (initial s))).eval a = true
    rw [Function.iterate_succ_apply']
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    have inCatalog : r ∈ BinaryCoreSummary.catalog (guards s) := (List.mem_filter.mp hr).1
    have tests : (rounds s n).contains r = true ∨ (scan (guards s) (rounds s n,s.2)).any (agrees · r) = true :=
      Bool.or_eq_true_iff.mp (List.mem_filter.mp hr).2
    rcases tests with old | learned
    · exact (CNF.eval_eq_true_iff ..).mp (ih a) r (List.contains_iff_mem.mp old)
    · obtain ⟨d,hd,agreed⟩ := List.any_eq_true.mp learned
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hd
      exact agreed_taut patch valid ih hv ((BinaryCoreSummary.catalog_spec _ _).mp inCatalog).1 agreed a

theorem close_taut {s : State} {R : Nat → Bool → Assignment → Prop} (patch : Patchable s R)
    (valid : CheckedInput s) (taut : ∀ a : Assignment, s.1.eval a = true) (a : Assignment) :
    (close s).eval a = true := rounds_taut patch valid taut _ a

theorem learned_frame_taut {s : State} {R : Nat → Bool → Assignment → Prop} (patch : Patchable s R)
    (valid : CheckedInput s) (taut : ∀ a : Assignment, s.1.eval a = true) (a : Assignment) :
    (learned s).1.eval a = true := close_taut patch valid taut a

theorem taut_guard_obstruction {q : Query} (valid : CheckedInput q.1.1)
    (taut : ∀ a : Assignment, q.1.1.1.eval a = true) {b : Block} (hb : b ∈ q.1.1.2)
    (absent : q.2 ∉ names b) (scope : names b ⊆ border q b)
    {r : Row} (single : b = blockFor [r] r.2.1) (distinct : Feedback.ThreeDistinct r) (p : Bool) :
    inspect q p b = none := by
  cases h : inspect q p b with
  | none => rfl
  | some g =>
    exfalso
    let d := Wide.projectPhase g (names b)
    have short : Binary d := fun _ hr => (Wide.projectPhase_row hr).1
    have emptyShort : Binary ([] : Form) := by simp [Binary]
    have same_model {a t : Assignment} (same : ∀ v ∈ names b, t v = a v) : Model b t ↔ Model b a :=
      block_agrees (List.mem_cons_self : b ∈ [b]) (by simpa [bankNames] using same)
    have exact' (a : Assignment) : d.eval a = true ↔ CNF.eval a ([] : Form) = true ∧ Model b a := by
      rw [Wide.projectPhase_exact (inspect_binary h)]
      constructor
      · rintro ⟨t,holds,same⟩
        obtain ⟨w,_,bw,match'⟩ := (inspect_exact valid hb h t).mp holds
        exact ⟨rfl,(same_model (fun v hv => (match' v (scope hv)).trans (same v hv))).mp bw⟩
      · rintro ⟨_,holds⟩
        let t := Function.update a q.2 p
        have same (v : Nat) (hv : v ∈ names b) : t v = a v := by
          apply Function.update_of_ne
          intro eq
          exact absent (eq ▸ hv)
        have base : (seed q p).eval t = true := (seed_exact q p t).mpr ⟨by simp [t],taut t⟩
        have model := (inspect_exact valid hb h t).mpr ⟨t,base,(same_model same).mpr holds,fun _ _ => rfl⟩
        exact ⟨t,model,same⟩
    obtain ⟨left,right⟩ := valid.2 b hb
    have can := summary_complete emptyShort left right short exact'
    rw [single,distinct_singleton_declines r distinct.1 distinct.2.1 distinct.2.2] at can
    exact Bool.noConfusion can

theorem finish_declines {s : State} (valid : CheckedInput s)
    (taut : ∀ a : Assignment, s.1.eval a = true)
    (witness : ∀ v ∈ guards s, ∃ b ∈ s.2, v ∉ names b ∧
      (∀ x ∈ names b, ∃ c ∈ s.2, c ≠ b ∧ x ∈ names c) ∧
      ∃ r : Row, b = blockFor [r] r.2.1 ∧ Feedback.ThreeDistinct r) : finish s = none := by
  have live := (TwoSAT.solve_eq_true_iff_mem _).mpr (mem_TwoSAT.mpr ⟨valid.1,_,taut (fun _ => false)⟩)
  have declined : pick s = none := by
    apply List.findSome?_eq_none_iff.mpr
    intro v hv
    obtain ⟨b,hb,miss,overlap,r,only,distinct⟩ := witness v hv
    let q : Query := ((s,[]),v)
    have scope : names b ⊆ border q b := by
      intro x hx
      obtain ⟨c,hc,other,read⟩ := overlap x hx
      refine border_spec.mpr ⟨.inl hx,List.mem_append_right _ (List.mem_flatMap.mpr ⟨c,?_,read⟩)⟩
      exact List.mem_filter.mpr ⟨hc,bne_iff_ne.mpr other⟩
    have rejected := taut_guard_obstruction (q := q) valid taut hb miss scope only distinct false
    cases h : forGuard s v with
    | none => rfl
    | some d =>
      have hit : merge q = some d := h
      have all := (merge_ready q).mp (by simp [hit]) false b hb
      simp [rejected] at all
  simp [finish,live,declined]

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning
