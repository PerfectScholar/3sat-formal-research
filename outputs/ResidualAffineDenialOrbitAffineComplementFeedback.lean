import ResidualAffineDenialOrbitAffineComplementLearningBounds
import ResidualPhaseAffineProjection

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.Feedback

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn Equations)
open Cofactor (Assignment)
open AffineRelativeBasis (holds_append)
open AffineClauseVolume (Covered)
open CollectiveCover (Fiber conditioned)
open PeriodQuotient (Good)

set_option maxRecDepth 20000
set_option maxHeartbeats 4900000

abbrev Input := Fiber × List Table
abbrev Board := Equations × List Table
abbrev State := Bool × Board
abbrev Notes := List (Option Equations × Table)

def bare (F : Equations) : Fiber := ((F,[]),[])

def origin (p : Input) : Board := (conditioned p.1,p.2)

def names (p : Input) : List Nat := XORSAT.labels ((origin p).1 ++ p.2.flatMap Prod.fst)

def canonical (ns : List Nat) (F : Equations) : Equations :=
  F.map (AffineRows.canonical ns)

def start (p : Input) : State := (false,(canonical (names p) (origin p).1,p.2))

def memo (s : Board) : Notes := s.2.map fun t => (learn (bare s.1,t),t)

def learnedRows (ns : Notes) : Equations := (ns.filterMap Prod.fst).flatten

def pending (ns : Notes) : List Table := (ns.filter fun item => item.1.isNone).map Prod.snd

def applyMemo (ns : List Nat) (F : Equations) (data : Notes) : Board :=
  (F ++ canonical ns (learnedRows data),pending data)

def advance (ns : List Nat) (s : Board) : Board := applyMemo ns s.1 (memo s)

def tick (ns : List Nat) (s : State) : State :=
  if s.1 then s else
    let next := advance ns s.2
    if next.2.length < s.2.2.length then (false,next) else (true,s.2)

def close (p : Input) : State := (tick (names p))^[p.2.length+1] (start p)

def verdict (s : Board) : Option Bool :=
  if XORSAT.solve s.1 then if s.2.isEmpty then some true else none else some false

def run (p : Input) : Option Bool := verdict (close p).2

def refutes (p : Input) : Bool := run p == some false

def Models (s : Board) (a : Assignment) : Prop :=
  s.1.Holds a ∧ ∀ t ∈ s.2,signature t.1 a ∉ t.2

def budget (ts : List Table) : Nat := (ts.map allowance).sum

def SizeInv (p : Input) (s : State) : Prop :=
  s.2.2.Sublist p.2 ∧
    s.2.1.length + budget s.2.2 ≤ (origin p).1.length + budget p.2 ∧
    ∀ e ∈ s.2.1,e.vars.Sublist (names p)

theorem names_board (p : Input) : Covered (names p).toFinset (origin p).1 :=
  fun e he _v hv => List.mem_toFinset.mpr (XORSAT.mem_labels.mpr ⟨e,List.mem_append_left _ he,hv⟩)

theorem names_chart {p : Input} {t : Table} (ht : t ∈ p.2) :
    Covered (names p).toFinset t.1 :=
  fun e he _v hv => List.mem_toFinset.mpr (XORSAT.mem_labels.mpr
    ⟨e,List.mem_append_right _ (List.mem_flatMap.mpr ⟨t,ht,he⟩),hv⟩)

theorem canonical_vars {ns : List Nat} {F : Equations} {e : Eqn} (he : e ∈ canonical ns F) :
    e.vars.Sublist ns := by
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  exact List.filter_sublist

theorem canonical_exact {ns : List Nat} (nd : ns.Nodup) {F : Equations}
    (available : Covered ns.toFinset F) (a : Assignment) :
    (canonical ns F).Holds a ↔ F.Holds a := by
  simp only [canonical,AffineSystem.Holds,List.forall_mem_map]
  exact forall₂_congr fun e he => AffineRows.canonical_eval e nd
    (fun v hv => List.mem_toFinset.mp (available e he v hv)) a

theorem mem_pending {s : Board} {t : Table} :
    t ∈ pending (memo s) ↔ t ∈ s.2 ∧ learn (bare s.1,t) = none := by
  simp [pending,memo,List.filter_map,List.map_map,Function.comp_def]

theorem pending_sublist (s : Board) : (pending (memo s)).Sublist s.2 := by
  have keep := (List.filter_sublist (l := memo s) (p := fun x => x.1.isNone)).map Prod.snd
  simpa [pending,memo,List.map_map,Function.comp_def] using keep

private theorem learned_scope {ns : List Nat} {s : Board}
    (scope : ∀ t ∈ s.2,Covered ns.toFinset t.1) :
    Covered ns.toFinset (learnedRows (memo s)) := by
  intro e he
  obtain ⟨r,hr,used⟩ := List.mem_flatten.mp he
  obtain ⟨item,present,hit⟩ := List.mem_filterMap.mp hr
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp present
  exact learn_scope (scope t ht) hit e used

private theorem learned_models {s : Board} {a : Assignment}
    (fit : s.1.Holds a) (shape : ∀ t ∈ s.2,Good t) :
    (learnedRows (memo s)).Holds a ↔
      ∀ t ∈ s.2, ∀ R : Equations, learn (bare s.1,t) = some R → signature t.1 a ∉ t.2 := by
  simp only [learnedRows,AffineSystem.Holds,List.forall_mem_flatten,List.mem_filterMap,memo,List.mem_map]
  constructor
  · intro rules t ht rows hit
    exact (learn_exact (p := bare s.1) rfl (shape t ht) (by simpa [bare,conditioned,TwoKernels.leftRegion,TwoKernels.pinned] using fit) hit).mp
      (rules rows ⟨(some rows,t),⟨t,ht,by rw [hit]⟩,rfl⟩)
  · rintro nohit rows ⟨item,⟨t,ht,rfl⟩,hit⟩
    exact (learn_exact (p := bare s.1) rfl (shape t ht) (by simpa [bare,conditioned,TwoKernels.leftRegion,TwoKernels.pinned] using fit) hit).mpr
      (nohit t ht rows hit)

theorem advance_exact {ns : List Nat} (nd : ns.Nodup) {s : Board}
    (shape : ∀ t ∈ s.2,Good t) (scope : ∀ t ∈ s.2,Covered ns.toFinset t.1)
    (a : Assignment) : Models (advance ns s) a ↔ Models s a := by
  unfold Models advance applyMemo
  dsimp only []
  rw [holds_append,canonical_exact nd (learned_scope scope)]
  constructor
  · rintro ⟨⟨fit,rows⟩,rest⟩
    refine ⟨fit,fun t ht => ?_⟩
    cases learned : learn (bare s.1,t) with
    | none => exact rest t (mem_pending.mpr ⟨ht,learned⟩)
    | some r => exact (learned_models fit shape).mp rows t ht r learned
  · rintro ⟨fit,all⟩
    exact ⟨⟨fit,(learned_models fit shape).mpr (fun t ht _ _ => all t ht)⟩,
      fun t ht => all t (mem_pending.mp ht).1⟩

theorem round_budget (s : Board) :
    (learnedRows (memo s)).length + budget (pending (memo s)) ≤ budget s.2 := by
  obtain ⟨F,ts⟩ := s
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have head : memo (F,t :: ts) = (learn (bare F,t),t) :: memo (F,ts) := rfl
    cases got : learn (bare F,t) with
    | none =>
      simp only [head,got,learnedRows,pending,List.filterMap_cons_none,Option.isNone_none,
        List.filter_cons_of_pos,List.map_cons,budget,List.sum_cons] at ih ⊢
      omega
    | some rs =>
      have cost := learn_length got
      have rows : learnedRows (memo (F,t :: ts)) = rs ++ learnedRows (memo (F,ts)) := by
        simp [head,got,learnedRows]
      have rest : pending (memo (F,t :: ts)) = pending (memo (F,ts)) := by
        simp [head,got,pending]
      rw [rows,rest,List.length_append]
      change rs.length + (learnedRows (memo (F,ts))).length + budget (pending (memo (F,ts))) ≤
        allowance t + budget ts
      change (learnedRows (memo (F,ts))).length + budget (pending (memo (F,ts))) ≤ budget ts at ih
      omega

theorem start_inv (p : Input) : SizeInv p (start p) := by
  refine ⟨List.Sublist.refl _,?_,fun _ => canonical_vars⟩
  simp [start,canonical]

theorem tick_inv {p : Input} {s : State} (bounds : SizeInv p s) : SizeInv p (tick (names p) s) := by
  unfold tick
  split
  · exact bounds
  · dsimp only []
    split
    · have cost := round_budget s.2
      refine ⟨(pending_sublist s.2).trans bounds.1,?_,?_⟩
      · have prior := bounds.2.1
        simp only [advance,applyMemo,List.length_append,canonical,List.length_map]
        omega
      · intro e he
        rcases List.mem_append.mp he with old | new
        · exact bounds.2.2 e old
        · exact canonical_vars new
    · exact bounds

private theorem tick_exact {p : Input} {s : State} (before : SizeInv p s)
    (good : ∀ t ∈ p.2,Good t) (a : Assignment) :
    Models (tick (names p) s).2 a ↔ Models s.2 a := by
  unfold tick
  split
  · rfl
  · dsimp only []
    split
    · exact advance_exact (XORSAT.nodup_labels _) (fun t ht => good t (before.1.subset ht))
        (fun t ht => names_chart (before.1.subset ht)) a
    · rfl

private theorem iterate_models (p : Input) (good : ∀ t ∈ p.2,Good t) (a : Assignment) (n : Nat) :
    SizeInv p (((tick (names p))^[n]) (start p)) ∧
      (Models (((tick (names p))^[n]) (start p)).2 a ↔ Models (origin p) a) := by
  induction n with
  | zero =>
    exact ⟨start_inv p,(canonical_exact (XORSAT.nodup_labels _) (names_board p) a).and Iff.rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨tick_inv ih.1,(tick_exact ih.1 good a).trans ih.2⟩

theorem close_models (p : Input) (good : ∀ t ∈ p.2,Good t) (a : Assignment) :
    Models (close p).2 a ↔ Models (origin p) a := (iterate_models p good a _).2

theorem helpful (s : Board) {t : Table} (ht : t ∈ s.2) (yes : learn (bare s.1,t) ≠ none) :
    (pending (memo s)).length < s.2.length := by
  have skip : ∃ item ∈ memo s, ¬ item.1.isNone = true :=
    ⟨(learn (bare s.1,t),t),List.mem_map_of_mem ht,by
      cases h : learn (bare s.1,t) <;> simp_all⟩
  have less := List.length_filter_lt_length_iff_exists.mpr skip
  simpa only [pending,List.length_map,memo] using less

def Stable (s : State) : Prop := s.1 = true ∧ ∀ t ∈ s.2.2, learn (bare s.2.1,t) = none

private theorem stable_after (ns : List Nat) (n : Nat) {s : Board} (fuel : s.2.length < n) :
    Stable (((tick ns)^[n]) (false,s)) := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    by_cases gain : (advance ns s).2.length < s.2.length
    · have proceed : tick ns (false,s) = (false,advance ns s) := by simp [tick,gain]
      rw [proceed]
      apply ih
      omega
    · have stop : tick ns (false,s) = (true,s) := by simp [tick,gain]
      have frozen : tick ns (true,s) = (true,s) := by simp [tick]
      rw [stop,Function.iterate_fixed frozen]
      exact ⟨rfl,fun t ht => not_not.mp (fun failed => gain (helpful s ht failed))⟩

theorem close_stable (p : Input) : Stable (close p) :=
  stable_after (names p) (p.2.length+1) (Nat.lt_succ_self _)

theorem run_exact {p : Input} {b : Bool} (good : ∀ t ∈ p.2,Good t) (hit : run p = some b) :
    b = true ↔ Survives p := by
  have all : (∃ a, Models (close p).2 a) ↔ Survives p := exists_congr (close_models p good)
  rw [← all]
  unfold run verdict at hit
  split at hit
  · rename_i sat
    split at hit
    · rename_i empty
      obtain rfl := (Option.some.inj hit).symm
      obtain ⟨a,fit⟩ := (XORSAT.solve_eq_true_iff _).mp sat
      exact ⟨fun _ => ⟨a,fit,by simp [List.isEmpty_iff.mp empty]⟩,fun _ => rfl⟩
    · contradiction
  · rename_i unsat
    obtain rfl := (Option.some.inj hit).symm
    refine ⟨fun h => (Bool.false_ne_true h).elim,?_⟩
    rintro ⟨a,fit,_⟩
    exact (unsat ((XORSAT.solve_eq_true_iff _).mpr ⟨a,fit⟩)).elim

theorem refutes_sound {p : Input} (good : ∀ t ∈ p.2,Good t) (hit : refutes p = true)
    {a : Assignment} (fit : (conditioned p.1).Holds a) : ∃ t ∈ p.2,signature t.1 a ∈ t.2 := by
  classical
  by_contra no
  push Not at no
  exact Bool.false_ne_true ((run_exact good (beq_iff_eq.mp hit)).mpr ⟨a,fit,no⟩)

#print axioms round_budget
#print axioms tick_inv
#print axioms close_models
#print axioms close_stable
#print axioms run_exact
end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.Feedback
