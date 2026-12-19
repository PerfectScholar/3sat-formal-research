import ResidualFourChoiceFeedbackAffineTransfer
import ResidualSharedAffineDenialReplayNative

/-! Condition one shared affine description before learning binary denials.
    Each signed root keeps the same affine consequences in every feedback round. -/
namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ClauseInput.CofactorLearning.Feedback.AffineCache

open Cslib.Logic.PL Cslib.Complexity
open SharedAffineDenialReplay (Book Cut build condition survives)
open AffineRelativeBasis (holds_append)

set_option maxHeartbeats 900000
set_option maxRecDepth 16000

abbrev Setup := CNF Nat × (Book × CNF Nat)

def zeroLabel (v : Nat) : AffineEquation Nat := ⟨[v,v],false⟩

def core (f : CNF Nat) : XORSAT.System :=
  AffineCertificate.extract f ++ f.distinctVars.map zeroLabel

theorem core_holds {f : CNF Nat} {a : Nat → Bool} (model : f.eval a = true) : (core f).Holds a := by
  refine (holds_append ..).mpr ⟨AffineCertificate.extract_holds model,?_⟩
  intro e used
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp used
  change a v + (a v + 0) = false
  rw [add_zero,BooleanRing.add_self]
  rfl

def setup (f : CNF Nat) : Setup := (f,build (core f),BinaryCoreSummary.catalog f.distinctVars)

def summary (b : Book) (t : Cut) (cs : CNF Nat) : CNF Nat :=
  cs.filter fun c => !survives b t c

def rows (s : Setup) (p : Key) : CNF Nat :=
  let t := condition s.2.1 (denial p)
  summary s.2.1 t s.2.2

private theorem catalogue_covers {f : CNF Nat} {c : Clause Nat} (used : c ∈ (setup f).2.2) :
    SharedAffineDenialReplay.Covers (core f) c := by
  intro l inRow
  have inNames := ((BinaryCoreSummary.catalog_spec _ _).mp used).2 l inRow
  exact XORSAT.mem_labels.mpr ⟨zeroLabel l.1,List.mem_append_right _ (List.mem_map_of_mem inNames),
    by simp [zeroLabel]⟩

private theorem rooted {f : CNF Nat} {p : Key} (used : p ∈ keys f) :
    denial p ∈ (setup f).2.2 := by
  have ⟨left,right,_⟩ := (keys_member f p).mp used
  have name {l : Literal Nat} (seen : l ∈ f.flatten) : l.1 ∈ f.distinctVars :=
    CNF.mem_distinctVars.mpr (List.mem_map_of_mem seen)
  apply (BinaryCoreSummary.catalog_spec _ _).mpr
  by_cases same : p.1 = p.2
  · simp [denial,same,opposite,name right]
  · simp [denial,same,opposite,name left,name right]

private theorem denial_false (p : Key) (a : Nat → Bool) :
    (denial p).eval a = false ↔ Fits a p := by
  classical
  rw [Bool.eq_false_iff]
  change ¬ ((denial p).eval a = true) ↔ Fits a p
  rw [denial_exact,not_not]

theorem rows_exact {f : CNF Nat} {p : Key} (root : p ∈ keys f) (c : Clause Nat) :
    c ∈ rows (setup f) p ↔
      c ∈ (setup f).2.2 ∧ ∀ a, (core f).Holds a → Fits a p → c.eval a = true := by
  simp only [rows,summary,List.mem_filter]
  apply and_congr_right
  intro listed
  have live := SharedAffineDenialReplay.survives_exact (core f)
    (catalogue_covers (rooted root)) (catalogue_covers listed)
  change (!survives (build (core f)) (condition (build (core f)) (denial p)) c) = true ↔ _
  rw [Bool.not_eq_true',Bool.eq_false_iff]
  change ¬ (_ = true) ↔ _
  rw [live]
  constructor
  · intro excluded a model fits
    apply Bool.eq_true_of_not_eq_false
    intro bad
    exact excluded ⟨a,model,(denial_false p a).mpr fits,bad⟩
  · rintro forced ⟨a,model,deny,bad⟩
    exact Bool.false_ne_true (bad.symm.trans (forced a model ((denial_false p a).mp deny)))

theorem rows_thin (f : CNF Nat) (p : Key) : Thin (rows (setup f) p) :=
  fun _ used => ((BinaryCoreSummary.catalog_spec _ _).mp (List.mem_filter.mp used).1).1

theorem rows_hold {f : CNF Nat} {p : Key} (root : p ∈ keys f) {a : Nat → Bool}
    (model : (core f).Holds a) (fits : Fits a p) : (rows (setup f) p).eval a = true :=
  (CNF.eval_eq_true_iff ..).mpr fun c used => ((rows_exact root c).mp used).2 a model fits

def entry (s : Setup) (p : Key) : Entry :=
  let old := Feedback.seed s.1 p
  (p,old.2.1 ++ cofactor (rows s p) p,old.2.2)

def stock (f : CNF Nat) : Stock :=
  let s := setup f
  (keys f).map (entry s)

theorem stock_count (f : CNF Nat) : (stock f).length = (keys f).length := List.length_map _

theorem reply_cached {f g : CNF Nat} {p : Key} (root : p ∈ keys f) :
    reply (entry (setup f) p) g = reply (Feedback.seed f p) (rows (setup f) p ++ g) := by
  let old := Feedback.seed f p
  let select (frame : CNF Nat) : Option Bool :=
    if TwoSAT.solve frame then if old.2.2 then some true else none else some false
  change select ((old.2.1 ++ cofactor (rows (setup f) p) p) ++ cofactor g p) =
    select (old.2.1 ++ cofactor (rows (setup f) p ++ g) p)
  exact congrArg select (by rw [cofactor_append _ _ (key_compatible root),List.append_assoc])

theorem reply_exact {f g : CNF Nat} (width : ∀ c ∈ f,c.length ≤ 3) (thin : Thin g)
    {p : Key} (root : p ∈ keys f) {b : Bool}
    (hit : reply (entry (setup f) p) g = some b) :
    b = true ↔ ∃ a, f.eval a = true ∧ g.eval a = true ∧ Fits a p := by
  let bank := rows (setup f) p ++ g
  have bankThin : Thin bank := fun c used =>
    (List.mem_append.mp used).elim (rows_thin f p c) (thin c)
  rw [reply_cached root,seed_reply f bank width bankThin p (key_compatible root)] at hit
  have fullWidth := cofactor_width (source_width width bankThin) p
  rw [binary_exact _ _ hit]
  change ((∀ r ∈ cofactor (f ++ bank) p,r.length ≤ 3) ∧ (cofactor (f ++ bank) p).Satisfiable) ↔ _
  rw [and_iff_right fullWidth,cofactor_exact]
  apply exists_congr
  intro a
  simp only [bank,CNF.eval_append,Bool.and_eq_true_iff]
  constructor
  · rintro ⟨⟨source,_,learned⟩,fits⟩
    exact ⟨source,learned,fits⟩
  · rintro ⟨source,learned,fits⟩
    exact ⟨⟨source,rows_hold root (core_holds source) fits,learned⟩,fits⟩

theorem reply_reject_iff {f g : CNF Nat} (width : ∀ c ∈ f,c.length ≤ 3) (thin : Thin g)
    {p : Key} (root : p ∈ keys f) :
    reply (entry (setup f) p) g = some false ↔ ¬ LocalModel f (rows (setup f) p ++ g) p := by
  rw [reply_cached root]
  exact Feedback.reply_reject_iff width
    (fun c used => (List.mem_append.mp used).elim (rows_thin f p c) (thin c))
    (List.mem_map_of_mem root)

theorem reply_covers_binary {f g : CNF Nat} (width : ∀ c ∈ f,c.length ≤ 3) (thin : Thin g)
    {p : Key} (root : p ∈ keys f) (old : reply (Feedback.seed f p) g = some false) :
    reply (entry (setup f) p) g = some false := by
  apply (reply_reject_iff width thin root).mpr
  have none := (Feedback.reply_reject_iff width thin (List.mem_map_of_mem root)).mp old
  change ¬ LocalModel f g p at none
  rintro ⟨a,valid,fits⟩
  simp only [CNF.eval_append,Bool.and_eq_true_iff] at valid
  exact none ⟨a,by simp [CNF.eval_append,valid.1,valid.2.2],fits⟩

theorem reply_reject_iff_joint {f g : CNF Nat} (width : ∀ c ∈ f,c.length ≤ 3) (thin : Thin g)
    {p : Key} (root : p ∈ keys f)
    (complete : ∀ a, (rows (setup f) p).eval a = true → Fits a p → (core f).Holds a) :
    reply (entry (setup f) p) g = some false ↔
      ¬ ∃ a, (core f).Holds a ∧ (visible f p).eval a = true ∧ g.eval a = true ∧ Fits a p := by
  rw [reply_reject_iff width thin root,LocalModel]
  apply not_congr
  apply exists_congr
  intro a
  simp only [CNF.eval_append,Bool.and_eq_true_iff]
  constructor
  · rintro ⟨⟨nearby,affine,bank⟩,fits⟩
    exact ⟨complete a affine fits,nearby,bank,fits⟩
  · rintro ⟨affine,nearby,bank,fits⟩
    exact ⟨⟨nearby,rows_hold root affine fits,bank⟩,fits⟩

theorem rounds_sound {f : CNF Nat} (width : ∀ c ∈ f,c.length ≤ 3) {a : Nat → Bool}
    (model : f.eval a = true) (k : Nat) : (denials (rounds (stock f) k)).eval a = true := by
  induction k with
  | zero => rfl
  | succ k ih =>
      let prior := rounds (stock f) k
      rw [rounds,Function.iterate_succ_apply']
      apply (trim_exact ..).mpr
      apply (CNF.eval_eq_true_iff ..).mpr
      intro c used
      obtain ⟨e,kept,rfl⟩ := List.mem_map.mp used
      have live : TwoSAT.solve (denials prior) = true :=
        (TwoSAT.solve_eq_true_iff _).mpr (mem_TwoSAT.mpr ⟨denial_thin _,a,ih⟩)
      change e ∈ step (stock f) prior at kept
      rw [step,ite_eq_left live] at kept
      obtain ⟨atSource,reason⟩ := List.mem_filter.mp kept
      rcases Bool.or_eq_true_iff.mp reason with earlier | new
      · exact (CNF.eval_eq_true_iff ..).mp ((trim_exact ..).mp ih) _
          (List.mem_map_of_mem (List.contains_iff_mem.mp earlier))
      · obtain ⟨p,root,rfl⟩ := List.mem_map.mp atSource
        exact (denial_exact p a).mpr fun fits =>
          Bool.false_ne_true ((reply_exact width (denial_thin prior) root (beq_iff_eq.mp new)).mpr
            ⟨a,model,ih,fits⟩)

theorem answer_exact {f : CNF Nat} (width : ∀ c ∈ f,c.length ≤ 3) (k : Nat) {b : Bool}
    (hit : answer f (stock f) (rounds (stock f) k) = some b) : b = true ↔ f ∈ ThreeSAT := by
  let bank := denials (rounds (stock f) k)
  have thin : Thin bank := denial_thin _
  have preserved : (f ++ bank).Satisfiable ↔ f.Satisfiable := by
    apply exists_congr
    intro a
    simp only [CNF.eval_append,Bool.and_eq_true_iff]
    exact ⟨And.left,fun model => ⟨model,rounds_sound width model k⟩⟩
  cases direct : binary (f ++ bank) with
  | some verdict =>
    have eq : verdict = b := by simpa [answer,bank,direct] using hit
    exact (binary_exact _ _ (eq ▸ direct)).trans
      ((and_iff_right (source_width width thin)).trans (preserved.trans (and_iff_right width).symm))
  | none =>
    by_cases any : (stock f).any (fun e => reply e bank == some true) = true
    · have eq : true = b := by simpa [answer,bank,direct,any] using hit
      obtain ⟨e,used,yes⟩ := List.any_eq_true.mp any
      obtain ⟨p,root,rfl⟩ := List.mem_map.mp used
      obtain ⟨a,model,_,_⟩ := (reply_exact width thin root (beq_iff_eq.mp yes)).mp rfl
      exact ⟨fun _ => ⟨width,a,model⟩,fun _ => eq.symm⟩
    · simp [answer,bank,direct,any] at hit

def run (f : CNF Nat) : Option Bool :=
  if widthCheck f then
    let s := stock f
    answer f s (close s)
  else some false

theorem run_exact : Correct run := by
  intro f b hit
  by_cases valid : widthCheck f = true
  · have width := (widthCheck_exact f).mp valid
    exact answer_exact width (stock f).length (by
      simpa only [run,valid,↓reduceIte,close,(trace_invariant _ _).1] using hit)
  · have eq : false = b := by simpa [run,valid] using hit
    exact iff_of_false (eq ▸ Bool.false_ne_true) (fun member => valid ((widthCheck_exact f).mpr member.1))

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ClauseInput.CofactorLearning.Feedback.AffineCache
