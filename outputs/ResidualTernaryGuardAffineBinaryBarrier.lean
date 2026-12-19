import ResidualTernaryGuardAffineFixedPoint
import ResidualTernaryGuardFeedbackBarrier

/-! A local extension criterion relative to a possibly nontrivial binary frame. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange

open Cslib.Logic.PL Cslib.Complexity
open SemanticJointPivot (Binary)

structure RelativePatch (s : State) (R : Nat → Bool → Assignment → Prop) : Prop where
  pinned : ∀ v ∈ guards s, ∀ p a, R v p a → s.1.eval a = true ∧ a v = p
  live : ∀ v ∈ guards s, ∀ p, ∃ a, R v p a
  join : ∀ v ∈ guards s, ∀ x y a, s.1.eval a = true →
    ∃ p t, R v p t ∧ t x = a x ∧ t y = a y
  pair : ∀ v ∈ guards s, ∀ p, ∀ b ∈ s.2, ∀ c ∈ s.2, ∀ x y a, R v p a →
    ∃ t, R v p t ∧ t x = a x ∧ t y = a y ∧ Model b t ∧ Model c t

private theorem same_eval {a b : Assignment} {r : Clause Nat} {x y : Nat}
    (uses : ∀ l ∈ r, l.1 = x ∨ l.1 = y) (hx : a x = b x) (hy : a y = b y) : r.eval a = r.eval b :=
  Clause.eval_congr fun l hl => (uses l hl).elim (fun eq => eq.symm ▸ hx) (fun eq => eq.symm ▸ hy)

private theorem relative_pin {s : State} {R : Nat → Bool → Assignment → Prop} (patch : RelativePatch s R)
    (valid : CheckedInput s) {g : Form} (sound : ∀ a : Assignment, s.1.eval a = true → g.eval a = true)
    {v : Nat} (seen : v ∈ guards s) (p : Bool) {a : Assignment} (fits : R v p a) :
    (Learning.closed (g,s.2) v p).eval a = true := by
  let q := Learning.pin (g,s.2) v p
  have all (n : Nat) : ∀ t : Assignment, R v p t →
      (((Feedback.Pairwise.teach (Feedback.plan q))^[n] (Feedback.seed q))).eval t = true := by
    induction n with
    | zero =>
      intro t ht
      obtain ⟨base,bit⟩ := patch.pinned v seen p t ht
      have seed : q.1.eval t = true := by simp [q,Learning.pin,CNF.eval_cons,Clause.eval_cons,Literal.eval,bit,sound t base]
      exact (CNF.eval_eq_true_iff ..).mpr fun r hr =>
        (CNF.eval_eq_true_iff ..).mp seed r (List.contains_iff_mem.mp (List.mem_filter.mp hr).2)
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
        exact (same_eval scope hx hy) ▸ use u (ih u ok) first second
  exact all _ a fits

private theorem relative_agreed {s : State} {R : Nat → Bool → Assignment → Prop} (patch : RelativePatch s R)
    (valid : CheckedInput s) {g : Form} (sound : ∀ a : Assignment, s.1.eval a = true → g.eval a = true)
    {v : Nat} (seen : v ∈ guards s) {r : Clause Nat} (short : r.length ≤ 2)
    (yes : agrees (report (g,s.2) v) r = true) (a : Assignment) (base : s.1.eval a = true) : r.eval a = true := by
  have stays (p : Bool) : TwoSAT.solve (Learning.closed (g,s.2) v p) = true := by
    obtain ⟨t,ok⟩ := patch.live v seen p
    exact (TwoSAT.solve_eq_true_iff_mem _).mpr (mem_TwoSAT.mpr
      ⟨Feedback.Pairwise.train_binary _,t,relative_pin patch valid sound seen p ok⟩)
  have reads : r ∈ Learning.closed (g,s.2) v false ∧ r ∈ Learning.closed (g,s.2) v true := by
    simpa [agrees,report,support,armResult,stays false,stays true] using yes
  obtain ⟨x,y,scope⟩ := Feedback.Pairwise.test_names r short
  obtain ⟨p,t,ok,hx,hy⟩ := patch.join v seen x y a base
  have used : r ∈ Learning.closed (g,s.2) v p := by cases p; exact reads.1; exact reads.2
  exact (same_eval scope hx hy) ▸
    (CNF.eval_eq_true_iff ..).mp (relative_pin patch valid sound seen p ok) r used

theorem binary_cycle_preserves_frame {s : State} {R : Nat → Bool → Assignment → Prop} (patch : RelativePatch s R)
    (valid : CheckedInput s) {g : Form} (sound : ∀ a : Assignment, s.1.eval a = true → g.eval a = true)
    (a : Assignment) (base : s.1.eval a = true) : (Learning.cycle (Learning.plan s) g).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  have inCatalog : r ∈ BinaryCoreSummary.catalog (guards s) := (List.mem_filter.mp hr).1
  have tests : g.contains r = true ∨ (scan (guards s) (g,s.2)).any (agrees · r) = true :=
    Bool.or_eq_true_iff.mp (List.mem_filter.mp hr).2
  rcases tests with old | learned
  · exact (CNF.eval_eq_true_iff ..).mp (sound a base) r (List.contains_iff_mem.mp old)
  · obtain ⟨d,hd,agreed⟩ := List.any_eq_true.mp learned
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hd
    exact relative_agreed patch valid sound hv ((BinaryCoreSummary.catalog_spec _ _).mp inCatalog).1 agreed a base

theorem binary_rounds_preserve_frame {s : State} {R : Nat → Bool → Assignment → Prop} (patch : RelativePatch s R)
    (valid : CheckedInput s) (n : Nat) (a : Assignment) (base : s.1.eval a = true) :
    (Learning.rounds s n).eval a = true := by
  induction n generalizing a with
  | zero =>
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    exact (CNF.eval_eq_true_iff ..).mp base r (List.contains_iff_mem.mp (List.mem_filter.mp hr).2)
  | succ n ih =>
    change (((Learning.cycle (Learning.plan s))^[n+1] (Learning.initial s))).eval a = true
    rw [Function.iterate_succ_apply']
    exact binary_cycle_preserves_frame patch valid ih a base

theorem binary_learned_preserves_frame {s : State} {R : Nat → Bool → Assignment → Prop}
    (patch : RelativePatch s R) (valid : CheckedInput s) (a : Assignment) (base : s.1.eval a = true) :
    (Learning.learned s).1.eval a = true := binary_rounds_preserve_frame patch valid _ a base

theorem frame_obstruction {q : Query} (valid : CheckedInput q.1.1)
    {b : Block} (hb : b ∈ q.1.1.2) (scope : names b ⊆ border q b)
    {r : Row} (single : b = blockFor [r] r.2.1) (distinct : Feedback.ThreeDistinct r) (p : Bool)
    (lift : ∀ a : Assignment, ∃ t, (seed q p).eval t = true ∧ ∀ v ∈ names b, t v = a v) :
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
        obtain ⟨t,base,same⟩ := lift a
        have model := (inspect_exact valid hb h t).mpr ⟨t,base,(same_model same).mpr holds,fun _ _ => rfl⟩
        exact ⟨t,model,same⟩
    obtain ⟨left,right⟩ := valid.2 b hb
    have can := summary_complete emptyShort left right short exact'
    rw [single,distinct_singleton_declines r distinct.1 distinct.2.1 distinct.2.2] at can
    exact Bool.noConfusion can

theorem binary_finish_declines {s : State} (valid : CheckedInput s) (live : s.1.Satisfiable)
    (witness : ∀ v ∈ guards s, ∃ b ∈ s.2,
      (∀ x ∈ names b, ∃ c ∈ s.2, c ≠ b ∧ x ∈ names c) ∧
      (∃ r : Row, b = blockFor [r] r.2.1 ∧ Feedback.ThreeDistinct r) ∧
      ∀ a : Assignment, ∃ t : Assignment, s.1.eval t = true ∧ t v = false ∧ ∀ w ∈ names b, t w = a w) :
    Learning.finish s = none := by
  have base := (TwoSAT.solve_eq_true_iff_mem _).mpr (mem_TwoSAT.mpr ⟨valid.1,live⟩)
  have declined : pick s = none := by
    apply List.findSome?_eq_none_iff.mpr
    intro v hv
    obtain ⟨b,hb,overlap,⟨r,only,distinct⟩,lift⟩ := witness v hv
    let q : Query := ((s,[]),v)
    have scope : names b ⊆ border q b := by
      intro x hx
      obtain ⟨c,hc,other,read⟩ := overlap x hx
      refine border_spec.mpr ⟨.inl hx,List.mem_append_right _ (List.mem_flatMap.mpr ⟨c,?_,read⟩)⟩
      exact List.mem_filter.mpr ⟨hc,bne_iff_ne.mpr other⟩
    have rejected := frame_obstruction (q := q) valid hb scope only distinct false (fun a => by
      obtain ⟨t,frame,pinBit,agrees⟩ := lift a
      exact ⟨t,(seed_exact q false t).mpr ⟨pinBit,frame⟩,agrees⟩)
    cases h : forGuard s v with
    | none => rfl
    | some d =>
      have hit : merge q = some d := h
      have all := (merge_ready q).mp (by simp [hit]) false b hb
      simp [rejected] at all
  simp [Learning.finish,base,declined]

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange
