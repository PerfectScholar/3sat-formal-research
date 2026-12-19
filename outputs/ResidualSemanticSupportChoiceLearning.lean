import ResidualSemanticSupportPairLearning
import ResidualSemanticSupportPinnedChoices

/-! Feed refutations over all pending rows back into the bounded short-clause store. -/
namespace CanonicalResidual.SemanticSupport.ChoiceLearning

open Cslib.Logic.PL SignedSaturation ProjectionWidth
open BinaryAffine (Lit binaryCore boundary summary blocked setup pins_miss binaryCore_width)
open ConsequenceClosure (signedNames_mem shortWords mem_shortWords)
open ChoicePath (remaining)
open Unate (flip)

def context (f : CNF Nat) : CNF Nat × CNF Nat := ((setup f).2,remaining f)

def useful (ctx : CNF Nat × CNF Nat) (r : Clause Nat) : Bool :=
  let pins := r.map flip
  !blocked ctx.1 pins && (PinnedChoices.run ctx.1 pins ctx.2 == some true)

def fresh (f : CNF Nat) : CNF Nat := (shortWords (boundary f) 2).dedup.filter (useful (context f))

private theorem row_scope (f : CNF Nat) : ChoiceLeaf.Scoped (boundary f) (remaining f) := by
  intro r hr l hl
  exact signedNames_mem.mpr (CNF.mem_distinctVars.mpr
    (CNF.mem_vars.mpr ⟨r,(List.mem_filter.mp hr).1,l.2,hl⟩))

private theorem pin_scope {f : CNF Nat} {r : Clause Nat} (near : r ⊆ boundary f) :
    ∀ m ∈ r.map flip, flip m ∈ boundary f := by
  intro m hm
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hm
  rw [BinaryAffine.flip_involutive]
  exact near hl

theorem fresh_spec {f : CNF Nat} {r : Clause Nat} : r ∈ fresh f ↔
    r.length ≤ 2 ∧ r ⊆ boundary f ∧
    blocked (context f).1 (r.map flip) = false ∧ PinnedChoices.run (context f).1 (r.map flip) (context f).2 = some true := by
  simp only [fresh,List.mem_filter,List.mem_dedup,mem_shortWords,useful,Bool.and_eq_true,
    Bool.not_eq_true',beq_iff_eq,and_assoc]

theorem refute_exact {f : CNF Nat} {r : Clause Nat} (near : r ⊆ boundary f) {b : Bool}
    (hit : PinnedChoices.run (context f).1 (r.map flip) (context f).2 = some b) :
    b = true ↔ ¬ ∃ a : Nat → Bool, f.eval a = true ∧ r.eval a = false := by
  have exactRun := PinnedChoices.run_exact (binaryCore_width f) (row_scope f) (pin_scope near) hit
  apply exactRun.trans
  apply not_congr
  constructor
  · rintro ⟨a,core,fit,rest⟩
    refine ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_,(pins_miss r a).mp fit⟩
    intro row used
    by_cases short : row.length ≤ 2
    · exact (CNF.eval_eq_true_iff ..).mp core row (List.mem_filter.mpr ⟨used,decide_eq_true short⟩)
    · exact (CNF.eval_eq_true_iff ..).mp rest row
        (List.mem_filter.mpr ⟨used,decide_eq_true (Nat.lt_of_not_ge short)⟩)
  · rintro ⟨a,model,fails⟩
    have each := (CNF.eval_eq_true_iff ..).mp model
    exact ⟨a,(CNF.eval_eq_true_iff ..).mpr (fun q hq => each q (List.mem_filter.mp hq).1),
      (pins_miss r a).mpr fails,(CNF.eval_eq_true_iff ..).mpr (fun q hq => each q (List.mem_filter.mp hq).1)⟩

theorem append_exact (f : CNF Nat) (a : Nat → Bool) :
    (f ++ fresh f : CNF Nat).eval a = true ↔ f.eval a = true := by
  rw [CNF.eval_append,Bool.and_eq_true]
  refine ⟨And.left,fun model => ⟨model,(CNF.eval_eq_true_iff ..).mpr fun r used => ?_⟩⟩
  obtain ⟨_,near,_,hit⟩ := fresh_spec.mp used
  exact Bool.eq_true_of_not_eq_false (fun no => ((refute_exact near hit).mp rfl) ⟨a,model,no⟩)

private theorem append_names (f : CNF Nat) : (f ++ fresh f : CNF Nat).vars ⊆ f.vars := by
  intro v used
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp used
  rcases List.mem_append.mp hr with old | new
  · exact CNF.mem_vars.mpr ⟨r,old,b,hl⟩
  · exact CNF.mem_distinctVars.mp (signedNames_mem.mp ((fresh_spec.mp new).2.1 hl))

private theorem fresh_disjoint {f : CNF Nat} {r : Clause Nat} (used : r ∈ fresh f) : r ∉ f := by
  intro old
  obtain ⟨small,near,test,_⟩ := fresh_spec.mp used
  have possible := (ChoicePath.unblocked_iff (binaryCore_width f) (pin_scope near)).mp test
  obtain ⟨a,model,fit⟩ := possible
  have inCore : r ∈ binaryCore f := List.mem_filter.mpr ⟨old,decide_eq_true small⟩
  exact Bool.false_ne_true (((pins_miss r a).mp fit).symm.trans ((CNF.eval_eq_true_iff ..).mp model r inCore))

def advance (k : Nat) (f : CNF Nat) : CNF Nat :=
  let old := PairLearning.advance k f
  if old == f then f ++ fresh f else old

theorem advance_bound {f g : CNF Nat} (k : Nat) (h : StateBound f g ∧ g.Nodup) :
    StateBound f (advance k g) ∧ (advance k g).Nodup := by
  unfold advance
  dsimp only
  split
  · exact PairLearning.append_short_bound h (append_names g) (fun _ hr => (fresh_spec.mp hr).1)
      (fun _ hr => fresh_disjoint hr) ((List.nodup_dedup _).filter _)
  · exact PairLearning.advance_bound k h

theorem advance_rank {k B : Nat} {f : CNF Nat} (inside : (advance k f).length ≤ B)
    (changed : advance k f ≠ f) : SignedLearning.rank B (advance k f) < SignedLearning.rank B f := by
  by_cases idle : PairLearning.advance k f = f
  · simp only [advance,beq_iff_eq,idle,ite_true] at inside changed ⊢
    exact PairLearning.append_short_rank (append_names f) inside changed
  · simp only [advance,beq_iff_eq,idle,ite_false] at inside changed ⊢
    exact PairLearning.advance_rank inside changed

theorem advance_sat (k : Nat) (f : CNF Nat) : (advance k f).Satisfiable ↔ f.Satisfiable := by
  unfold advance
  dsimp only
  split
  · exact exists_congr (append_exact f)
  · exact PairLearning.advance_sat k f

theorem advance_width (k : Nat) {f : CNF Nat} {w : Nat} (two : 2 ≤ w) (width : ∀ r ∈ f, r.length ≤ w) :
    ∀ r ∈ advance k f, r.length ≤ w := by
  unfold advance
  dsimp only
  split
  · exact fun r hr => (List.mem_append.mp hr).elim (width r) (fun h => (fresh_spec.mp h).1.trans two)
  · exact PairLearning.advance_width k two width

theorem fixed_characterization (k : Nat) (f : CNF Nat) :
    advance k f = f ↔ PairLearning.advance k f = f ∧ fresh f = [] := by
  by_cases idle : PairLearning.advance k f = f
  · simp only [advance,beq_iff_eq,idle,ite_true,true_and]
    refine ⟨fun same => List.length_eq_zero_iff.mp ?_,fun eq => by simp [eq]⟩
    have length := congrArg List.length same
    rw [List.length_append] at length
    omega
  · simp [advance,idle]

def saturate (k : Nat) (f : CNF Nat) : CNF Nat :=
  (advance k)^[SignedLearning.fuel f] (SignedLearning.initial k f)

theorem iterate_bound (k n : Nat) (f : CNF Nat) :
    let g := (advance k)^[n] (SignedLearning.initial k f)
    StateBound f g ∧ g.Nodup := by
  induction n with
  | zero => exact SignedLearning.initial_bound k f
  | succ n ih => simpa only [Function.iterate_succ_apply'] using advance_bound k ih

theorem saturate_fixed (k : Nat) (f : CNF Nat) : advance k (saturate k f) = saturate k f :=
  SignedLearning.stable_with (advance k) (fun h => advance_bound k h) (fun h => advance_rank h)
    (SignedLearning.fuel f) (SignedLearning.initial_bound k f) (SignedLearning.initial_rank k f)

theorem saturate_sat (k : Nat) (f : CNF Nat) : (saturate k f).Satisfiable ↔ f.Satisfiable := by
  unfold saturate
  generalize SignedLearning.fuel f = n
  induction n with
  | zero => exact (PairComponents.Barrier.dedup_sat _).trans ((FloodClosure.saturate_sat k _).trans
      (PairComponents.Barrier.dedup_sat f))
  | succ n ih => rw [Function.iterate_succ_apply',advance_sat,ih]

theorem saturate_width (k : Nat) {f : CNF Nat} {w : Nat} (two : 2 ≤ w)
    (width : ∀ r ∈ f, r.length ≤ w) : ∀ r ∈ saturate k f, r.length ≤ w := by
  unfold saturate
  generalize SignedLearning.fuel f = n
  induction n with
  | zero =>
    exact fun r hr => FloodClosure.saturate_width k
      (fun q hq => width q (List.mem_dedup.mp hq)) r (List.mem_dedup.mp hr)
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact advance_width k two ih

end CanonicalResidual.SemanticSupport.ChoiceLearning
