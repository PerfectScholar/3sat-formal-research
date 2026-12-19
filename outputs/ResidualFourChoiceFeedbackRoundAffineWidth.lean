import ResidualFourChoiceFeedbackRoundAffineNative
import ResidualUnitCutWidthFeedback

/-! For inputs without extracted affine equations, every rejection of the
    shared round can be explained by a binary cofactor with two guard literals. -/
namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ClauseInput.CofactorLearning.Feedback.RoundAffine.Width

open Cslib.Logic.PL Cslib.Complexity AffineSharedElimination
open UnitCutWidth (Bounded Covered covered_mono covered_empty binary_refutation_covered)

set_option maxHeartbeats 1200000
set_option maxRecDepth 19000

abbrev WidthFour (f : CNF Nat) (r : Clause Nat) := Covered 4 f r

def AffineRedundant (f : CNF Nat) : Prop :=
  ∀ a, ((basis f).1).eval a = true → (AffineCache.core f).Holds a

theorem core_unrestricted {f : CNF Nat} (empty : AffineCertificate.extract f = []) (a : Nat → Bool) :
    (AffineCache.core f).Holds a := by
  simp only [AffineCache.core,empty,List.nil_append,AffineSystem.Holds,List.forall_mem_map]
  intro v _
  change a v + (a v + 0) = false
  rw [add_zero,BooleanRing.add_self]
  rfl

theorem redundant_of_empty {f : CNF Nat} (empty : AffineCertificate.extract f = []) : AffineRedundant f :=
  fun a _ => core_unrestricted empty a

private theorem ordinary_width (f : CNF Nat) {g : CNF Nat} (thin : Thin g) : Thin ((basis f).1 ++ g) :=
  fun r used => (List.mem_append.mp used).elim (LocalBinary.start_binary f r) (thin r)

private theorem hull_keeps {ns : List Nat} {g : CNF Nat} (thin : Thin g) {a : Nat → Bool}
    (model : g.eval a = true) : (scopedHull ns g).Holds a :=
  fun e used => AffineFrameConsequences.hull_holds thin model e (List.mem_filter.mp used).1

theorem stage_empty_iff_ordinary {f g : CNF Nat} (redundant : AffineRedundant f)
    (thin : Thin g) :
    Update.accepts (stage (basis f) g) [] = true ↔ ((basis f).1 ++ g).Satisfiable := by
  have small := ordinary_width f thin
  rw [stage_empty_exact]
  constructor
  · rintro ⟨a,_,hull⟩
    by_contra impossible
    let e : AffineEquation Nat := ⟨[],true⟩
    have inHull : e ∈ AffineFrameConsequences.hull ((basis f).1 ++ g) :=
      (AffineFrameConsequences.hull_iff small e).mpr
        ⟨by simp [e],by simp [e],fun b model => (impossible ⟨b,model⟩).elim⟩
    have impossibleEquation := hull e (List.mem_filter.mpr ⟨inHull,rfl⟩)
    change (false : Bool) = true at impossibleEquation
    exact Bool.false_ne_true impossibleEquation
  · rintro ⟨a,model⟩
    have short := (Bool.and_eq_true_iff.mp ((CNF.eval_append a _ _).symm.trans model)).1
    exact ⟨a,redundant a short,hull_keeps small model⟩

private theorem short_visible (f : CNF Nat) (p : Key) : (basis f).1 ⊆ visible f p := by
  intro r used
  obtain ⟨source,short⟩ := List.mem_filter.mp used
  exact (visible_mem f p r).mpr ⟨source,.inl (of_decide_eq_true short)⟩

private theorem model_short {f : CNF Nat} {p : Key} {a : Nat → Bool}
    (nearby : (visible f p).eval a = true) : ((basis f).1).eval a = true :=
  (CNF.eval_eq_true_iff ..).mpr fun r used => (CNF.eval_eq_true_iff ..).mp nearby r (short_visible f p used)

private theorem model_ordinary {f g : CNF Nat} {p : Key} {a : Nat → Bool}
    (nearby : (visible f p).eval a = true) (known : g.eval a = true) :
    ((basis f).1 ++ g).eval a = true := by
  rw [CNF.eval_append,Bool.and_eq_true_iff]
  exact ⟨model_short nearby,known⟩

theorem cached_reject_iff_binary {f g : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3)
    (redundant : AffineRedundant f) (thin : Thin g) {p : Key} (root : p ∈ keys f) :
    reply (AffineCache.entry (AffineCache.setup f) p) g = some false ↔
      reply (Feedback.seed f p) g = some false := by
  refine ⟨?_,AffineCache.reply_covers_binary width thin root⟩
  intro refused
  apply (Feedback.reply_reject_iff width thin (List.mem_map_of_mem root)).mpr
  rintro ⟨a,satisfies,fits⟩
  change Fits a p at fits
  change (visible f p ++ g).eval a = true at satisfies
  rw [CNF.eval_append,Bool.and_eq_true_iff] at satisfies
  have side := AffineCache.rows_hold root (redundant a (model_short satisfies.1)) fits
  apply (AffineCache.reply_reject_iff width thin root).mp refused
  exact ⟨a,by simp [CNF.eval_append,satisfies.1,satisfies.2,side],fits⟩

theorem stage_reject_implies_binary {f g : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3)
    (redundant : AffineRedundant f) (thin : Thin g) {p : Key} (root : p ∈ keys f)
    (refused : Update.accepts (stage (basis f) g) (pinSystem p) = false) :
    reply (Feedback.seed f p) g = some false := by
  apply (Feedback.reply_reject_iff width thin (List.mem_map_of_mem root)).mpr
  rintro ⟨a,satisfies,fits⟩
  change Fits a p at fits
  change (visible f p ++ g).eval a = true at satisfies
  rw [CNF.eval_append,Bool.and_eq_true_iff] at satisfies
  have consistent := (stage_pin_exact root).mpr
    ⟨a,redundant a (model_short satisfies.1),hull_keeps (ordinary_width f thin)
      (model_ordinary satisfies.1 satisfies.2),fits⟩
  exact Bool.false_ne_true (refused.symm.trans consistent)

theorem stage_dead_implies_binary {f g : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3)
    (redundant : AffineRedundant f) (thin : Thin g) {p : Key} (root : p ∈ keys f)
    (dead : Update.accepts (stage (basis f) g) [] = false) :
    reply (Feedback.seed f p) g = some false := by
  apply (Feedback.reply_reject_iff width thin (List.mem_map_of_mem root)).mpr
  rintro ⟨a,satisfies,_⟩
  change (visible f p ++ g).eval a = true at satisfies
  rw [CNF.eval_append,Bool.and_eq_true_iff] at satisfies
  have yes := (stage_empty_iff_ordinary redundant thin).mpr ⟨a,model_ordinary satisfies.1 satisfies.2⟩
  exact Bool.false_ne_true (dead.symm.trans yes)

private theorem denial_length (p : Key) : (denial p).length ≤ 2 := by
  unfold denial
  split <;> simp

private theorem opposite_list_subset (p : Key) :
    [opposite p.1,opposite p.2] ⊆ denial p := by
  unfold denial
  by_cases same : p.1 = p.2
  · simp [same]
  · simp [same]

private theorem restriction_source {g : CNF Nat} {r : Clause Nat} {l : Literal Nat}
    (used : r ∈ g.restrict l.1 l.2) : ∃ c ∈ g,c ⊆ opposite l :: r := by
  obtain ⟨c,inG,_,rfl⟩ := CNF.mem_restrict.mp used
  refine ⟨c,inG,?_⟩
  intro k hk
  by_cases removed : k = opposite l
  · exact List.mem_cons.mpr (.inl removed)
  · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hk,decide_eq_true removed⟩)

theorem cofactor_row_lifts {g : CNF Nat} {p : Key} (ok : literalCompatible p.1 p.2 = true)
    {r : Clause Nat} (used : r ∈ cofactor g p) : ∃ c ∈ g,c ⊆ denial p ++ r := by
  rw [cofactor,ite_eq_left ok] at used
  obtain ⟨middle,inFirst,second⟩ := restriction_source used
  obtain ⟨original,inG,first⟩ := restriction_source inFirst
  refine ⟨original,inG,?_⟩
  intro v hv
  rcases List.mem_cons.mp (first hv) with outer | inside
  · apply List.mem_append_left
    exact opposite_list_subset p (List.mem_cons.mpr (.inl outer))
  · rcases List.mem_cons.mp (second inside) with inner | there
    · apply List.mem_append_left
      exact opposite_list_subset p (List.mem_cons_of_mem _ (List.mem_singleton.mpr inner))
    · exact List.mem_append_right _ there

private theorem input_covered {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3)
    {r : Clause Nat} (used : r ∈ f) : WidthFour f r :=
  ⟨r,Bounded.input used ((List.toFinset_card_le r).trans ((width r used).trans (by decide))),
    List.Subset.refl _⟩

theorem reply_width_four {f g : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3)
    (thin : Thin g) (prior : ∀ r ∈ g,WidthFour f r) {p : Key} (root : p ∈ keys f)
    (refused : reply (Feedback.seed f p) g = some false) : WidthFour f (denial p) := by
  let h := cofactor (f ++ g) p
  have compatible := key_compatible root
  rw [seed_reply f g width thin p compatible] at refused
  have size := cofactor_width (source_width width thin) p
  have dead : ¬ (LocalBinary.start h).1.Satisfiable := by
    intro a
    have succeeds := (TwoSAT.solve_eq_true_iff _).mpr ⟨LocalBinary.start_binary h,a⟩
    change binary h = some false at refused
    simp [binary,(widthCheck_exact h).mpr size,inspect,succeeds] at refused
  apply binary_refutation_covered (g := (LocalBinary.start h).1)
    (by have := denial_length p; omega) (LocalBinary.start_binary h) _ dead
  intro r used
  obtain ⟨c,fromSource,sub⟩ := cofactor_row_lifts compatible (List.mem_filter.mp used).1
  rcases List.mem_append.mp fromSource with original | learned
  · exact covered_mono (input_covered width original) sub
  · exact covered_mono (prior c learned) sub

theorem step_width_four {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3)
    (redundant : AffineRedundant f) {known : Stock}
    (prior : ∀ r ∈ claims known,WidthFour f r) :
    ∀ r ∈ claims (step (basis f,AffineCache.stock f) known),WidthFour f r := by
  let g := denials known
  have thin : Thin g := denial_thin _
  have bank : ∀ r ∈ g,WidthFour f r := fun r used => prior r (List.mem_filter.mp used).1
  intro r used
  obtain ⟨e,inStep,rfl⟩ := List.mem_map.mp used
  change e ∈ step (basis f,AffineCache.stock f) known at inStep
  by_cases live : Update.accepts (stage (basis f) g) [] = true
  · rw [step,ite_eq_left live] at inStep
    obtain ⟨inStock,reason⟩ := List.mem_filter.mp inStep
    rcases Bool.or_eq_true_iff.mp reason with normal | shared
    · rcases Bool.or_eq_true_iff.mp normal with old | tested
      · exact prior _ (List.mem_map_of_mem (List.contains_iff_mem.mp old))
      · obtain ⟨p,root,rfl⟩ := List.mem_map.mp inStock
        have bad := (cached_reject_iff_binary width redundant thin root).mp (beq_iff_eq.mp tested)
        exact reply_width_four width thin bank root bad
    · obtain ⟨p,root,rfl⟩ := List.mem_map.mp inStock
      change (!Update.accepts (stage (basis f) g) (pinSystem p)) = true at shared
      have rejects : Update.accepts (stage (basis f) g) (pinSystem p) = false := by
        simpa only [Bool.not_eq_true'] using shared
      have bad := stage_reject_implies_binary width redundant thin root rejects
      exact reply_width_four width thin bank root bad
  · rw [step,ite_eq_right live] at inStep
    obtain ⟨p,root,rfl⟩ := List.mem_map.mp inStep
    exact reply_width_four width thin bank root
      (stage_dead_implies_binary width redundant thin root (Bool.eq_false_iff.mpr live))

theorem rounds_width_four {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3)
    (redundant : AffineRedundant f) (n : Nat) :
    ∀ r ∈ claims ((step (basis f,AffineCache.stock f))^[n] []),WidthFour f r := by
  induction n with
  | zero => intro r absent; exact (List.not_mem_nil absent).elim
  | succ n ih => rw [Function.iterate_succ_apply']; exact step_width_four width redundant ih

theorem close_width_four {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3)
    (redundant : AffineRedundant f) :
    ∀ r ∈ denials (close (basis f,AffineCache.stock f)),WidthFour f r := by
  let p : Plan := (basis f,AffineCache.stock f)
  intro r used
  have present := (List.mem_filter.mp used).1
  rw [show (basis f,AffineCache.stock f) = p from rfl,close,(trace_exact p _).1] at present
  exact rounds_width_four width redundant _ r present

theorem dead_stage_width_four {f g : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3)
    (redundant : AffineRedundant f) (thin : Thin g) (prior : ∀ r ∈ g,WidthFour f r)
    (dead : Update.accepts (stage (basis f) g) [] = false) : f.RefutableInWidth 4 := by
  have no : ¬ ((basis f).1 ++ g).Satisfiable :=
    fun yes => Bool.false_ne_true (dead.symm.trans ((stage_empty_iff_ordinary redundant thin).mpr yes))
  apply covered_empty
  apply binary_refutation_covered (w := 4) (guard := []) (by decide) (ordinary_width f thin) _ no
  intro r used
  rcases List.mem_append.mp used with original | old
  · exact input_covered width (List.mem_filter.mp original).1
  · exact prior r old

theorem round_live_of_no_width_four {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3)
    (redundant : AffineRedundant f) (wide : ¬ f.RefutableInWidth 4) (n : Nat) :
    Update.accepts (stage (basis f) (denials ((step (basis f,AffineCache.stock f))^[n] []))) [] = true := by
  apply Bool.eq_true_of_not_eq_false
  intro dead
  exact wide (dead_stage_width_four width redundant (denial_thin _)
    (fun r used => rounds_width_four width redundant n r (List.mem_filter.mp used).1) dead)

theorem refutes_width_four_of_redundant {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3)
    (redundant : AffineRedundant f) (refuted : refutes f = true) : f.RefutableInWidth 4 := by
  have valid := (widthCheck_exact f).mpr width
  by_cases live : Update.accepts (stage (basis f) []) [] = true
  · have dead : Update.accepts (stage (basis f) (denials (close (basis f,AffineCache.stock f)))) [] = false := by
      simpa [refutes,valid,stockFrom_exact,finish,live] using refuted
    exact dead_stage_width_four width redundant (denial_thin _) (close_width_four width redundant) dead
  · exact dead_stage_width_four width redundant (by simp [Thin])
      (fun _ h => (List.not_mem_nil h).elim) (Bool.eq_false_iff.mpr live)

theorem refutes_width_four {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3)
    (empty : AffineCertificate.extract f = []) (refuted : refutes f = true) : f.RefutableInWidth 4 :=
  refutes_width_four_of_redundant width (redundant_of_empty empty) refuted

theorem empty_fixed_of_local {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3)
    (redundant : AffineRedundant f) (shortLive : (basis f).1.Satisfiable)
    (all : ∀ p ∈ keys f, LocalModel f [] p) : step (basis f,AffineCache.stock f) [] = [] := by
  have emptyThin : Thin ([] : CNF Nat) := by simp [Thin]
  have guard := (stage_empty_iff_ordinary redundant emptyThin).mpr (by simpa using shortLive)
  rw [step,show denials [] = [] from rfl]
  simp only [ite_eq_left guard]
  apply List.filter_eq_nil_iff.mpr
  intro e used reason
  obtain ⟨p,root,rfl⟩ := List.mem_map.mp used
  have no : reply (Feedback.seed f p) [] ≠ some false :=
    fun bad => (Feedback.reply_reject_iff width emptyThin (List.mem_map_of_mem root)).mp bad (all p root)
  rcases Bool.or_eq_true_iff.mp reason with usual | shared
  · rcases Bool.or_eq_true_iff.mp usual with old | typed
    · exact List.not_mem_nil (List.contains_iff_mem.mp old)
    · exact no ((cached_reject_iff_binary width redundant emptyThin root).mp (beq_iff_eq.mp typed))
  · change (!Update.accepts (stage (basis f) []) (pinSystem p)) = true at shared
    have rejected : Update.accepts (stage (basis f) []) (pinSystem p) = false := by
      simpa only [Bool.not_eq_true'] using shared
    exact no (stage_reject_implies_binary width redundant emptyThin root rejected)

theorem local_models_prevent_rejection {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3)
    (redundant : AffineRedundant f) (shortLive : (basis f).1.Satisfiable)
    (all : ∀ p ∈ keys f, LocalModel f [] p) :
    close (basis f,AffineCache.stock f) = [] ∧ refutes f = false := by
  let p : Plan := (basis f,AffineCache.stock f)
  have fixed := empty_fixed_of_local width redundant shortLive all
  have remains : close p = [] := by
    rw [close,(trace_exact p _).1]
    exact Function.iterate_fixed fixed _
  have guard := (stage_empty_iff_ordinary redundant (g := []) (by simp [Thin])).mpr (by simpa using shortLive)
  have valid := (widthCheck_exact f).mpr width
  exact ⟨remains,by simp [refutes,valid,stockFrom_exact,finish,show (basis f,AffineCache.stock f) = p from rfl,
    remains,show denials [] = [] from rfl,guard]⟩

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ClauseInput.CofactorLearning.Feedback.RoundAffine.Width
