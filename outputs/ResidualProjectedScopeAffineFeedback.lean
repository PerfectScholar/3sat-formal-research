import ResidualProjectedScopePeelNative
import CslibFrontier.Computability.Complexity.Problems.XORSAT

/-! Feed affine consequences from small projected factors back into their recorded words. -/
namespace CanonicalResidual.CNFPinHall.CofactorKeys.ScopePeel.AffineFeedback

open Cslib.Logic.PL Cslib.Complexity
open TwoTerminal (Names)
open CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector
open Join (Board Factor overlapAgrees)
open PairProjectionSupport (masks masks_capture)

abbrev System := XORSAT.System
abbrev Equation := AffineEquation Nat

private theorem masks_in_scope (k : Nat) (s w : Names) (used : w ∈ masks k s) : w ⊆ s := by
  induction k generalizing s w with
  | zero => simp [masks] at used; simp [used]
  | succ k ih =>
    cases s with
    | nil => simp [masks] at used; simp [used]
    | cons v rest =>
      rw [masks,List.mem_append] at used
      rcases used with seen | linked
      · exact fun x hx => List.mem_cons_of_mem _ (ih _ _ seen hx)
      · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp linked
        exact fun x hx => (List.mem_cons.mp hx).elim
          (fun eq => eq ▸ List.mem_cons_self) (fun h => List.mem_cons_of_mem _ (ih _ _ hz h))

def candidates (t : Factor) : System :=
  (masks 3 t.1).flatMap fun vs => [⟨vs,false⟩,⟨vs,true⟩]

def wordHolds (e : Equation) (w : Names) : Bool :=
  (e.vars.map w.contains).sum == e.rhs

theorem word_holds_exact (e : Equation) (w : Names) :
    wordHolds e w = true ↔ e.Holds w.contains := by
  simp [wordHolds,AffineEquation.Holds]

def learned (t : Factor) : System :=
  (candidates t).filter fun e => t.2.all (wordHolds e)

def system (ts : Board) : System := ts.flatMap learned

theorem learned_in_scope {t : Factor} {e : Equation} (learnedRow : e ∈ learned t) : e.vars ⊆ t.1 := by
  obtain ⟨vs,used,known⟩ := List.mem_flatMap.mp (List.mem_filter.mp learnedRow).1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at known
  rcases known with rfl | rfl <;> exact masks_in_scope _ _ _ used

theorem learnt_sound {t : Factor} {a : Nat → Bool} (given : Join.Holds a t) :
    (learned t).Holds a := by
  intro e active
  obtain ⟨w,found,agrees⟩ := given
  have equation := (word_holds_exact e w).mp (List.all_eq_true.mp (List.mem_filter.mp active).2 w found)
  have mapEq : e.vars.map a = e.vars.map w.contains := List.map_congr_left
    (fun v seen => agrees v (learned_in_scope active seen))
  simpa only [AffineEquation.Holds,mapEq] using equation

theorem system_sound {ts : Board} {a : Nat → Bool} (valid : Join.Models ts a) :
    (system ts).Holds a := by
  intro e used
  obtain ⟨t,ht,he⟩ := List.mem_flatMap.mp used
  exact learnt_sound (valid t ht) e he

def fixes (s w : Names) : System := s.map fun v => ⟨[v],w.contains v⟩

theorem fixes_exact (s w : Names) (a : Nat → Bool) :
    (fixes s w).Holds a ↔ ∀ v ∈ s, a v = w.contains v := by
  simp only [AffineSystem.Holds,fixes,List.forall_mem_map,AffineEquation.Holds,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]

def extend (p : (System × Names) × Names) : Bool :=
  XORSAT.solve (p.1.1 ++ fixes p.1.2 p.2)

theorem extend_exact (F : System) (s w : Names) :
    extend ((F,s),w) = true ↔ ∃ a, F.Holds a ∧ ∀ v ∈ s, a v = w.contains v := by
  rw [extend,XORSAT.solve_eq_true_iff]
  apply exists_congr
  intro a
  simp only [AffineSystem.Holds,List.mem_append]
  constructor
  · intro here
    refine ⟨fun e he => here e (Or.inl he),?_⟩
    exact (fixes_exact s w a).mp (fun e he => here e (Or.inr he))
  · rintro ⟨fst,snd⟩ e (he | he)
    · exact fst e he
    · exact ((fixes_exact s w a).mpr snd) e he

def trimWords (p : System × Factor) : Factor :=
  (p.2.1,p.2.2.filter (fun w => extend ((p.1,p.2.1),w)))

def round (ts : Board) : Board := ts.map (fun t => trimWords (system ts,t))

theorem round_models (ts : Board) (a : Nat → Bool) :
    Join.Models (round ts) a ↔ Join.Models ts a := by
  simp only [Join.Models,round,List.forall_mem_map]
  constructor
  · intro filtered t live
    obtain ⟨w,inside,loc⟩ := filtered t live
    exact ⟨w,(List.mem_filter.mp inside).1,loc⟩
  · intro model t live
    obtain ⟨w,inside,loc⟩ := model t live
    refine ⟨w,List.mem_filter.mpr ⟨inside,?_⟩,loc⟩
    exact (extend_exact _ _ _).mpr ⟨a,system_sound model,loc⟩

theorem round_sat (ts : Board) : Join.Satisfiable (round ts) ↔ Join.Satisfiable ts :=
  exists_congr (round_models ts)

def covered (p : System × Factor) : Bool :=
  (masks 3 p.2.1).all fun w =>
    !(extend ((p.1,p.2.1),w)) || p.2.2.any (overlapAgrees p.2.1 w)

def narrow (ts : Board) : Bool := ts.all fun t => decide (t.1.length ≤ 3)

theorem covered_exact (F : System) (t : Factor) (small : t.1.length ≤ 3) :
    covered (F,t) = true ↔ ∀ a, F.Holds a → Join.Holds a t := by
  constructor
  · intro tested a satisfies
    let w := t.1.filter a
    have listed : w ∈ masks 3 t.1 := masks_capture 3 _ _ small
    have names (v : Nat) (hv : v ∈ t.1) : a v = w.contains v := by
      apply Bool.eq_iff_iff.mpr
      simp [w,hv]
    have reaching : extend ((F,t.1),w) = true := (extend_exact _ _ _).mpr ⟨a,satisfies,names⟩
    have chk := List.all_eq_true.mp tested w listed
    change (!(extend ((F,t.1),w)) || t.2.any (overlapAgrees t.1 w)) = true at chk
    rw [reaching,Bool.not_true,Bool.false_or] at chk
    obtain ⟨y,hy,linked⟩ := List.any_eq_true.mp chk
    exact ⟨y,hy,fun v hv => (names v hv).trans (Join.overlap_agrees_exact.mp linked v hv)⟩
  · intro recognizes
    apply List.all_eq_true.mpr
    intro w listed
    by_cases good : extend ((F,t.1),w) = true
    · obtain ⟨a,valid,name⟩ := (extend_exact F t.1 w).mp good
      obtain ⟨y,hy,loc⟩ := recognizes a valid
      apply Bool.or_eq_true_iff.mpr
      exact Or.inr (List.any_eq_true.mpr ⟨y,hy,
        Join.overlap_agrees_exact.mpr (fun v hv => (name v hv).symm.trans (loc v hv))⟩)
    · exact Bool.or_eq_true_iff.mpr (Or.inl (by simpa using good))

def finishWith (p : Board × System) : Option Bool :=
  if !XORSAT.solve p.2 then some false
  else if narrow p.1 && p.1.all (fun t => covered (p.2,t)) then some true
  else none

def finish (ts : Board) : Option Bool := finishWith (ts,system ts)

theorem finish_exact {ts : Board} {ans : Bool} (hit : finish ts = some ans) :
    ans = true ↔ Join.Satisfiable ts := by
  let F := system ts
  change finishWith (ts,F) = some ans at hit
  cases possible : XORSAT.solve F with
  | false =>
    have value : ans = false := by simpa [finishWith,possible] using hit
    have unsat : ¬ Join.Satisfiable ts := by
      rintro ⟨a,model⟩
      have yes := (XORSAT.solve_eq_true_iff F).mpr ⟨a,system_sound model⟩
      rw [possible] at yes
      contradiction
    simp [value,unsat]
  | true =>
    by_cases all : (narrow ts && ts.all (fun t => covered (F,t))) = true
    · have value : ans = true := by simpa [finishWith,possible,all] using hit
      have ⟨small,cover⟩ := Bool.and_eq_true_iff.mp all
      obtain ⟨a,model⟩ := (XORSAT.solve_eq_true_iff F).mp possible
      have witness : Join.Satisfiable ts := ⟨a,fun t ht =>
        (covered_exact F t (of_decide_eq_true (List.all_eq_true.mp small t ht))).mp
          (List.all_eq_true.mp cover t ht) a model⟩
      simp [value,witness]
    · simp [finishWith,possible,all] at hit

theorem affine_decides (ts : Board) (small : narrow ts = true)
    (recognized : ∀ t ∈ ts, ∀ a, (learned t).Holds a → Join.Holds a t) :
    (finish ts).isSome = true := by
  have full : ts.all (fun t => covered (system ts,t)) = true := by
    apply List.all_eq_true.mpr
    intro t ht
    apply (covered_exact (system ts) t (of_decide_eq_true (List.all_eq_true.mp small t ht))).mpr
    intro a aff
    exact recognized t ht a (fun e he => aff e (List.mem_flatMap.mpr ⟨t,ht,he⟩))
  cases yes : XORSAT.solve (system ts) <;> simp [finish,finishWith,small,full,yes]

#print axioms system_sound
#print axioms round_models
#print axioms covered_exact
#print axioms finish_exact
#print axioms affine_decides

end CanonicalResidual.CNFPinHall.CofactorKeys.ScopePeel.AffineFeedback
