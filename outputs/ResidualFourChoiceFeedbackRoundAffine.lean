import ResidualAffineSharedEliminationUpdateNative
import ResidualFourChoiceFeedbackAffineCacheNative

/-! Feed the binary bank's exact short affine consequences into one shared
    update. All canonical signed pairs reuse the resulting pivots. -/
namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ClauseInput.CofactorLearning.Feedback.RoundAffine

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.AffineClauseLearning (pin)

open AffineSharedElimination

set_option maxHeartbeats 1050000
set_option maxRecDepth 18000

abbrev Basis := CNF Nat × Update.Book
abbrev Plan := Basis × Stock

def basis (f : CNF Nat) : Basis :=
  ((LocalBinary.start f).1,Update.prepare (AffineCache.core f))

def sharedBook (b : Update.Book) : SharedAffineDenialReplay.Book :=
  let coordinates := b.1.map (SignedAffineStamps.stamp b.2.1 b.1)
  (coordinates.length,b.2.2,coordinates)

def stockFrom (f : CNF Nat) (b : Update.Book) : Stock :=
  let setup : AffineCache.Setup := (f,sharedBook b,BinaryCoreSummary.catalog f.distinctVars)
  (keys f).map (AffineCache.entry setup)

theorem stockFrom_exact (f : CNF Nat) : stockFrom f (basis f).2 = AffineCache.stock f := rfl

def scopedHull (ns : List Nat) (g : CNF Nat) : XORSAT.System :=
  (AffineFrameConsequences.hull g).filter fun e => e.vars.all ns.contains

def stage (b : Basis) (g : CNF Nat) : Update.Stage :=
  Update.install b.2 (scopedHull b.2.1 (b.1 ++ g))

def pinSystem (p : Key) : XORSAT.System := [pin p.1,pin p.2]

theorem pinSystem_holds (p : Key) (a : Nat → Bool) : (pinSystem p).Holds a ↔ Fits a p := by
  simp [pinSystem,Fits,AffineSystem.Holds,PhaseJoin.AffineClauseLearning.pin_exact]

private theorem stage_scope (f g : CNF Nat) :
    Update.Covered (AffineCache.core f) (scopedHull (basis f).2.1 ((basis f).1 ++ g)) := by
  intro e used v inRow
  exact List.contains_iff_mem.mp (List.all_eq_true.mp (List.mem_filter.mp used).2 v inRow)

private theorem label_of_literal {f : CNF Nat} {l : Literal Nat} (inSource : l ∈ f.flatten) :
    l.1 ∈ XORSAT.labels (AffineCache.core f) := by
  have name := CNF.mem_distinctVars.mpr (List.mem_map_of_mem (f := Prod.fst) inSource)
  exact XORSAT.mem_labels.mpr ⟨AffineCache.zeroLabel l.1,
    List.mem_append_right _ (List.mem_map_of_mem name),by simp [AffineCache.zeroLabel]⟩

private theorem pin_scope {f : CNF Nat} {p : Key} (root : p ∈ keys f) :
    Update.Covered (AffineCache.core f) (pinSystem p) := by
  obtain ⟨left,right,_⟩ := (keys_member f p).mp root
  intro e used
  simp only [pinSystem,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl
  · simpa [pin] using label_of_literal left
  · simpa [pin] using label_of_literal right

theorem stage_empty_exact (f g : CNF Nat) :
    Update.accepts (stage (basis f) g) [] = true ↔
      ∃ a, (AffineCache.core f).Holds a ∧
        (scopedHull (basis f).2.1 ((basis f).1 ++ g)).Holds a := by
  exact (Update.accepts_exact (stage_scope f g) (by simp [Update.Covered])).trans
    (by simp [AffineSystem.Holds])

theorem stage_pin_exact {f g : CNF Nat} {p : Key} (root : p ∈ keys f) :
    Update.accepts (stage (basis f) g) (pinSystem p) = true ↔
      ∃ a, (AffineCache.core f).Holds a ∧
        (scopedHull (basis f).2.1 ((basis f).1 ++ g)).Holds a ∧ Fits a p := by
  exact (Update.accepts_exact (stage_scope f g) (pin_scope root)).trans
    (exists_congr fun a => and_congr_right fun _ => and_congr_right fun _ => pinSystem_holds p a)

private theorem stage_model {f g : CNF Nat} {a : Nat → Bool} (thin : Thin g)
    (model : f.eval a = true) (bank : g.eval a = true) :
    (AffineCache.core f).Holds a ∧ (scopedHull (basis f).2.1 ((basis f).1 ++ g)).Holds a := by
  have known : ((basis f).1 ++ g).eval a = true := by
    rw [CNF.eval_append,Bool.and_eq_true_iff]
    exact ⟨(CNF.eval_eq_true_iff ..).mpr fun c inShort =>
      (CNF.eval_eq_true_iff ..).mp model c (List.mem_filter.mp inShort).1,bank⟩
  have width : Thin ((basis f).1 ++ g) := fun c used =>
    (List.mem_append.mp used).elim (LocalBinary.start_binary f c) (thin c)
  exact ⟨AffineCache.core_holds model,fun e used =>
    AffineFrameConsequences.hull_holds width known e (List.mem_filter.mp used).1⟩

theorem stage_empty_sound {f g : CNF Nat} {a : Nat → Bool} (thin : Thin g)
    (model : f.eval a = true) (bank : g.eval a = true) :
    Update.accepts (stage (basis f) g) [] = true :=
  (stage_empty_exact f g).mpr ⟨a,stage_model thin model bank⟩

theorem stage_pin_sound {f g : CNF Nat} {a : Nat → Bool} (thin : Thin g)
    (model : f.eval a = true) (bank : g.eval a = true) {p : Key} (root : p ∈ keys f) (fits : Fits a p) :
    Update.accepts (stage (basis f) g) (pinSystem p) = true := by
  have seen := stage_model thin model bank
  exact (stage_pin_exact root).mpr ⟨a,seen.1,seen.2,fits⟩

def step (p : Plan) (known : Stock) : Stock :=
  let g := denials known
  let shared := stage p.1 g
  if Update.accepts shared [] then
    p.2.filter fun e => known.contains e || (reply e g == some false) ||
      !Update.accepts shared (pinSystem e.1)
  else p.2

theorem step_sublist (p : Plan) (known : Stock) : (step p known).Sublist p.2 := by
  unfold step
  dsimp only
  split
  · exact List.filter_sublist
  · exact List.Sublist.refl _

theorem step_retains {p : Plan} {known : Stock} (sub : known.Sublist p.2) :
    known.Sublist (step p known) := by
  unfold step
  dsimp only
  split
  · apply List.sublist_filter_iff.mpr
    exact ⟨known,sub,(List.filter_eq_self.mpr (fun _ used =>
      Bool.or_eq_true_iff.mpr (.inl (Bool.or_eq_true_iff.mpr (.inl (List.contains_iff_mem.mpr used)))))).symm⟩
  · exact sub

def tick (p : Plan) (q : Stock × Bool) : Stock × Bool :=
  if q.2 then q else
    let next := step p q.1
    (next,next.length == q.1.length)

def trace (p : Plan) (n : Nat) : Stock × Bool := (tick p)^[n] ([],false)

theorem trace_sublist (p : Plan) (n : Nat) : (trace p n).1.Sublist p.2 := by
  induction n with
  | zero => exact List.nil_sublist _
  | succ n prior =>
      rw [trace,Function.iterate_succ_apply']
      change (tick p (trace p n)).1.Sublist p.2
      by_cases fixed : (trace p n).2 = true
      · simpa [tick,fixed] using prior
      · simpa [tick,fixed] using step_sublist p (trace p n).1

theorem trace_exact (p : Plan) (n : Nat) :
    (trace p n).1 = (step p)^[n] [] ∧ ((trace p n).2 = true → step p (trace p n).1 = (trace p n).1) := by
  induction n with
  | zero => simp [trace]
  | succ n ih =>
    rw [trace,Function.iterate_succ_apply',Function.iterate_succ_apply']
    change (tick p (trace p n)).1 = step p ((step p)^[n] []) ∧
      ((tick p (trace p n)).2 = true → step p (tick p (trace p n)).1 = (tick p (trace p n)).1)
    by_cases fixed : (trace p n).2 = true
    · have noChange := ih.2 fixed
      rw [tick,ite_eq_left fixed,← ih.1]
      exact ⟨noChange.symm,fun _ => noChange⟩
    · rw [tick,ite_eq_right fixed]
      refine ⟨congrArg (step p) ih.1,fun eq => ?_⟩
      have same := (step_retains (trace_sublist p n)).eq_of_length (beq_iff_eq.mp eq).symm
      exact congrArg (step p) same.symm

def close (p : Plan) : Stock := (trace p p.2.length).1

theorem close_fixed (p : Plan) : step p (close p) = close p := by
  have finish (k : Nat) (g : Stock) (sub : g.Sublist p.2) (enough : p.2.length ≤ g.length+k) :
      step p ((step p)^[k] g) = (step p)^[k] g := by
    induction k generalizing g with
    | zero =>
      have upper := (step_sublist p g).length_le
      exact ((step_retains sub).eq_of_length_le (by omega)).symm
    | succ k ih =>
      by_cases done : step p g = g
      · simpa only [Function.iterate_fixed done] using done
      · have strict := Nat.lt_of_le_of_ne (step_retains sub).length_le
          (fun eq => done ((step_retains sub).eq_of_length eq).symm)
        rw [Function.iterate_succ_apply]
        exact ih _ (step_sublist p g) (by omega)
  rw [close,(trace_exact p _).1]
  exact finish _ [] (List.nil_sublist _) (by simp)

theorem step_sound {f : CNF Nat} {a : Nat → Bool} (width : ∀ c ∈ f,c.length ≤ 3)
    (model : f.eval a = true) {known : Stock} (prior : (denials known).eval a = true) :
    (denials (step (basis f,AffineCache.stock f) known)).eval a = true := by
  have live := stage_empty_sound (denial_thin known) model prior
  apply (trim_exact ..).mpr
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c used
  obtain ⟨e,inRound,rfl⟩ := List.mem_map.mp used
  rw [step,ite_eq_left live] at inRound
  obtain ⟨inStock,yes⟩ := List.mem_filter.mp inRound
  rcases Bool.or_eq_true_iff.mp yes with first | added
  · rcases Bool.or_eq_true_iff.mp first with old | plain
    · exact (CNF.eval_eq_true_iff ..).mp ((trim_exact ..).mp prior) _
        (List.mem_map_of_mem (List.contains_iff_mem.mp old))
    · obtain ⟨q,root,rfl⟩ := List.mem_map.mp inStock
      exact (denial_exact q a).mpr fun pins =>
        Bool.false_ne_true ((AffineCache.reply_exact width (denial_thin known) root (beq_iff_eq.mp plain)).mpr
          ⟨a,model,prior,pins⟩)
  · obtain ⟨q,root,rfl⟩ := List.mem_map.mp inStock
    exact (denial_exact q a).mpr fun pins => by
      have compatible := stage_pin_sound (denial_thin known) model prior root pins
      change (!Update.accepts (stage (basis f) (denials known)) (pinSystem q)) = true at added
      rw [compatible] at added
      contradiction

theorem close_sound {f : CNF Nat} {a : Nat → Bool} (width : ∀ c ∈ f,c.length ≤ 3)
    (model : f.eval a = true) : (denials (close (basis f,AffineCache.stock f))).eval a = true := by
  let p : Plan := (basis f,AffineCache.stock f)
  have each (n : Nat) : (denials ((step p)^[n] [])).eval a = true := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply']; exact step_sound width model ih
  simp only [show (basis f,AffineCache.stock f) = p from rfl,close,(trace_exact p _).1]
  exact each _

def finish (p : Plan) : Bool := !Update.accepts (stage p.1 (denials (close p))) []

def refutes (f : CNF Nat) : Bool :=
  if widthCheck f then
    let b := basis f
    if Update.accepts (stage b []) [] then
      finish (b,stockFrom f b.2)
    else true
  else true

theorem refutes_sound {f : CNF Nat} (hit : refutes f = true) : f ∉ ThreeSAT := by
  rintro ⟨width,a,model⟩
  have valid := (widthCheck_exact f).mpr width
  have first := stage_empty_sound (g := []) (by simp [Thin]) model rfl
  have last := stage_empty_sound (denial_thin _) model (close_sound width model)
  simp [refutes,stockFrom_exact,finish,valid,first,last] at hit

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ClauseInput.CofactorLearning.Feedback.RoundAffine
