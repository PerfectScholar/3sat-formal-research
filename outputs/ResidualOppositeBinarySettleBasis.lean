import ResidualTwoPinChoiceScope
import ResidualAffineRelativeBasisNative

/-! The last rank-one closure is needed only for genuinely new binary
implication equations. Stable affine boards also certify open probes
without requiring a model of the entire sliced CNF. -/
namespace CanonicalResidual.OppositeBinaryBalance.SettleBasis

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin
open AffineDenialFusion (Query)
open AffineRows (Eqn Equations)
open AffineRelativeBasis (select select_exact holds_append)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation

set_option maxRecDepth 8500
set_option maxHeartbeats 2300000

open RankOneClosure (Stable Entails Local)

private theorem source_row {q : Query} {s : Clause Nat} (used : s ∈ (MinimumClause.normalize q).2) :
    ∃ r ∈ q.2, MinimumClause.trim (SharedAffineDenialReplay.build (SeedBinary.extend q),r) = some s :=
  List.mem_filterMap.mp used

private theorem trim_preserves_evaluation {q : Query} {r s : Clause Nat} (used : r ∈ q.2)
    (hit : MinimumClause.trim (SharedAffineDenialReplay.build (SeedBinary.extend q),r) = some s)
    (a : Assignment) (board : q.1.Holds a) : s.eval a = r.eval a := by
  have names : SharedAffineDenialReplay.Covers (SeedBinary.extend q) r :=
    fun _ => SeedBinary.ordinary_named used
  have out := MinimumClause.trim_exact names ((SeedBinary.extend_holds q a).mpr board)
  simpa only [hit,Option.map_some,Option.getD_some] using out

theorem normalize_stable {q : Query} {G : Equations} (stable : Stable q G) :
    Stable (MinimumClause.normalize q) G := by
  refine ⟨stable.1,?_⟩
  intro s used ⟨law,expresses⟩ a base
  obtain ⟨r,original,hit⟩ := source_row used
  have eval (a : Assignment) (on : G.Holds a) : s.eval a = r.eval a :=
    trim_preserves_evaluation original hit a (stable.1 a on)
  have localR : Local G r := ⟨law,fun a on => by rw [← eval a on]; exact expresses a on⟩
  exact (eval a base).trans (stable.2 r original localR a base)

private theorem close_stable_for {q : Query} {G : Equations} (stable : Stable q G) :
    Stable (RankOneClosure.close q) G := by
  refine ⟨RankOneClosure.stable_entails_close stable,?_⟩
  intro s used
  exact stable.2 s ((RankOneClosure.iterate_scope q q.2.length).2.1.subset used)

def BinaryOn (G : Equations) (r : Clause Nat) : Prop :=
  ∃ s : Clause Nat, s.length ≤ 2 ∧ ∀ a : Assignment,G.Holds a → s.eval a = r.eval a

def ShortModels (q : Query) (G : Equations) (a : Assignment) : Prop :=
  G.Holds a ∧ ∀ r ∈ q.2, BinaryOn G r → r.eval a = true

def ShortModelsSpan (q : Query) (G : Equations) : Prop :=
  ∀ e : Eqn, (∀ a : Assignment, ShortModels q G a → e.Holds a) →
    ∀ a : Assignment, G.Holds a → e.Holds a

theorem stable_short_models_entail_settle {q : Query} {G : Equations}
    (stable : Stable q G) (spans : ShortModelsSpan q G) : Entails G (settle q).1 := by
  let p := RankOneClosure.close q
  let n := MinimumClause.normalize p
  have pStable : Stable p G := close_stable_for stable
  have nStable : Stable n G := normalize_stable pStable
  have survives (a : Assignment) (w : ShortModels q G a) : (Implication.binary n.2).eval a = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    obtain ⟨s,atP,hit⟩ := source_row (q := p) (List.mem_filter.mp used).1
    have equals (a : Assignment) (base : G.Holds a) : r.eval a = s.eval a :=
      trim_preserves_evaluation atP hit a (pStable.1 a base)
    exact (equals a w.1).trans (w.2 s
      ((RankOneClosure.iterate_scope q q.2.length).2.1.subset atP)
      ⟨r,Implication.binary_width _ _ used,equals⟩)
  have implied : Entails G (Implication.learn n.2) := by
    intro a fits e used
    apply spans e _ a fits
    intro w short
    have core := Implication.chart_sound (Implication.binary_width n.2)
      (Implication.binary n.2).distinctVars (survives w short)
    exact core e used
  have final : Stable (Implication.strengthen n) G :=
    ⟨fun a fits => (holds_append ..).mpr ⟨implied a fits,nStable.1 a fits⟩,nStable.2⟩
  exact RankOneClosure.stable_entails_close final

theorem open_probe_of_stable_short_models {q : Query} {uv : Nat × Nat} {a b : Bool}
    {G : Equations} (live : XORSAT.Satisfiable G)
    (stable : Stable (pairSlice q uv a b) G) (spans : ShortModelsSpan (pairSlice q uv a b) G) :
    phaseImpossible q uv a b = false := by
  obtain ⟨m,on⟩ := live
  have kept := stable_short_models_entail_settle stable spans m on
  have hit := (XORSAT.solve_eq_true_iff _).mpr ⟨m,kept⟩
  simp [phaseImpossible,hit]

def normalized (q : Query) : Query := MinimumClause.normalize (RankOneClosure.close q)

def newRows (q : Query) : Equations := select q.1 (Implication.learn q.2)

def stage (p : Query × Equations) : Query := (p.2 ++ p.1.1,p.1.2)

def finish (p : Query × Equations) : Query :=
  if p.2.isEmpty then p.1 else RankOneClosure.close (stage p)

def run (q : Query) : Query :=
  let n := normalized q
  finish (n,newRows n)

private theorem normalized_stable (q : Query) : Stable (normalized q) (RankOneClosure.close q).1 :=
  normalize_stable (close_stable_for (RankOneClosure.close_stable q))

private theorem no_net_rows_iff (F E : Equations) :
    select F E = [] ↔ Entails F E := by
  constructor
  · intro zero a base
    have chosen : (select F E).Holds a := by simp [zero,AffineSystem.Holds]
    exact (select_exact F E a base).mp chosen
  · intro holds
    have all : ∀ e ∈ E, AffineWidthTwo.implies (F,e) = true :=
      fun e used => (AffineWidthTwo.implies_exact F e).mpr fun a ha => holds a ha e used
    have step (E : Equations) (works : ∀ e ∈ E, AffineWidthTwo.implies (F,e) = true) :
        E.foldl (AffineRelativeBasis.step F) [] = [] := by
      induction E with
      | nil => rfl
      | cons e E ih =>
        rw [List.foldl_cons]
        have head := works e List.mem_cons_self
        simp only [AffineRelativeBasis.step,List.nil_append,head,ite_true]
        exact ih (fun e used => works e (List.mem_cons_of_mem _ used))
    exact step E all

theorem newRows_empty_iff (q : Query) :
    newRows q = [] ↔ Entails q.1 (Implication.learn q.2) := no_net_rows_iff .. 

private theorem stage_same (q : Query) (a : Assignment) :
    (stage (q,newRows q)).1.Holds a ↔ (Implication.strengthen q).1.Holds a := by
  change ((newRows q ++ q.1).Holds a) ↔ (Implication.learn q.2 ++ q.1).Holds a
  rw [holds_append,holds_append]
  exact and_congr_left fun fits => select_exact _ _ a fits

theorem settle_core_iff (q : Query) :
    (∀ a : Assignment, (settle q).1.Holds a ↔ (normalized q).1.Holds a) ↔
      newRows (normalized q) = [] := by
  let n := normalized q
  constructor
  · intro same
    apply (newRows_empty_iff n).mpr
    intro a fits
    exact ((holds_append ..).mp (RankOneClosure.iterate_board
      (Implication.strengthen n) _ a ((same a).mpr fits))).1
  · intro none a
    have old := normalized_stable q
    have shared := (newRows_empty_iff n).mp none
    have inv : Stable (Implication.strengthen n) n.1 :=
      ⟨fun a fits => (holds_append ..).mpr ⟨shared a fits,fits⟩,old.2⟩
    exact ⟨fun h => ((holds_append ..).mp (RankOneClosure.iterate_board
      (Implication.strengthen n) _ a h)).2,RankOneClosure.stable_entails_close inv a⟩

theorem run_board_exact (q : Query) (a : Assignment) : (run q).1.Holds a ↔ (settle q).1.Holds a := by
  let n := normalized q
  by_cases empty : newRows n = []
  · have keep := (settle_core_iff q).mpr empty a
    simpa only [run,finish,show normalized q = n by rfl,empty,List.isEmpty_nil,ite_true] using keep.symm
  · have nonempty : (newRows n).isEmpty = false := Bool.eq_false_iff.mpr fun h =>
      empty (List.isEmpty_iff.mp h)
    have same := RankOneClosure.close_core_iff
      (q := stage (n,newRows n)) (r := Implication.strengthen n)
      (stage_same n) (fun _ => Iff.rfl) a
    change (finish (n,newRows n)).1.Holds a ↔
      (RankOneClosure.close (Implication.strengthen n)).1.Holds a
    rw [finish,ite_eq_right (by simp [nonempty])]
    exact same

theorem run_models_exact (q : Query) (a : Assignment) :
    AffineUnitPropagation.Holds (run q) a ↔ AffineUnitPropagation.Holds q a := by
  let n := normalized q
  have steps : AffineUnitPropagation.Holds n a ↔ AffineUnitPropagation.Holds q a :=
    (MinimumClause.normalize_exact _ _).trans (RankOneClosure.close_exact _ _)
  by_cases empty : newRows n = []
  · simpa only [run,finish,show normalized q = n by rfl,empty,List.isEmpty_nil,ite_true] using steps
  · have nonempty : (newRows n).isEmpty = false := Bool.eq_false_iff.mpr fun h =>
      empty (List.isEmpty_iff.mp h)
    have phase : AffineUnitPropagation.Holds (stage (n,newRows n)) a ↔
        AffineUnitPropagation.Holds (Implication.strengthen n) a :=
      and_congr (stage_same n a) Iff.rfl
    have exactResult := (RankOneClosure.close_exact (stage (n,newRows n)) a).trans
      (phase.trans ((Implication.strengthen_exact n a).trans steps))
    simpa only [run,finish,show normalized q = n by rfl,nonempty,Bool.false_eq_true,ite_false] using exactResult

def impossible (q : Query) (uv : Nat × Nat) (a b : Bool) : Bool :=
  !XORSAT.solve (run (pairSlice q uv a b)).1

theorem impossible_exact (q : Query) (uv : Nat × Nat) (a b : Bool) :
    impossible q uv a b = phaseImpossible q uv a b := by
  unfold impossible phaseImpossible
  apply congrArg Bool.not
  apply Bool.eq_iff_iff.mpr
  rw [XORSAT.solve_eq_true_iff,XORSAT.solve_eq_true_iff]
  exact exists_congr (run_board_exact _)

end CanonicalResidual.OppositeBinaryBalance.SettleBasis
