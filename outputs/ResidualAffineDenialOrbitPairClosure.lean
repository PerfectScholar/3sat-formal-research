import ResidualAffineDenialOrbitPairHullSweep
import ResidualAffineDenialOrbitPairEscape

/-! Repeat two-bank affine inference on the shared board. Keep only a fresh
equation, and obtain the next one by scanning banks until a pair yields it. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairClosure

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations Board)
open AffineRelativeBasis (holds_append)
open AffineClauseVolume (Covered)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.PairHalf (holds_cons)
open PeriodQuotient (Good)

set_option maxHeartbeats 5600000
set_option maxRecDepth 23000

abbrev State := Bool × Equations
abbrev Program := List Nat × List Table

def massData (p : PairHull.Input) : SparseHull.Input :=
  (p.1,if p.2.1 == p.2.2 then [p.2.1] else [p.2.1,p.2.2])

private theorem massData_base (p : PairHull.Input) : (massData p).1 = p.1 := rfl

private theorem massData_exact (p : PairHull.Input) (a : Assignment) :
    SparseHull.Models (massData p) a ↔ PairHull.Models p a := by
  unfold massData
  split
  · rename_i same
    have eq := beq_iff_eq.mp same
    simp [SparseHull.Models,PairHull.Models,← eq]
  · simp [SparseHull.Models,PairHull.Models]

def skips (p : PairHull.Input) : Bool :=
  if PairEscape.certifies p then true else SparseHull.light (SparseHull.pairCap p) (massData p)

theorem skips_affine_exact {p : PairHull.Input} (good : PairHull.GoodInput p) (skip : skips p = true)
    (G : Equations) :
    (∀ a, PairHull.Models p a → G.Holds a) ↔ ∀ a, p.1.Holds a → G.Holds a := by
  unfold skips at skip
  split at skip
  · rename_i byEscape
    exact PairEscape.affine_exact byEscape G
  · have shape (t : Table) (ht : t ∈ (massData p).2) : Good t ∧ t.1.length ≤ SparseHull.pairCap p := by
      have left : Good p.2.1 ∧ p.2.1.1.length ≤ SparseHull.pairCap p := ⟨good.1,Nat.le_add_right ..⟩
      have right : Good p.2.2 ∧ p.2.2.1.length ≤ SparseHull.pairCap p := ⟨good.2,Nat.le_add_left ..⟩
      unfold massData at ht
      dsimp only [] at ht
      split at ht
      · obtain rfl := List.mem_singleton.mp ht
        exact left
      · simp at ht
        rcases ht with rfl | rfl
        · exact left
        · exact right
    have equiv := SparseHull.sparse_exact shape skip G
    simpa only [massData_exact,massData_base] using equiv

def offer (ns : List Nat) (F : Equations) (l r : Table) : Option Eqn :=
  let pair : PairHull.Input := (F,(l,r))
  if skips pair then none
  else (SparseHull.hull (pair,ns)).find? fun e => !AffineWidthTwo.implies (F,e)

def firstFresh (program : Program) (F : Equations) : Option Eqn :=
  program.2.findSome? fun l => program.2.findSome? (offer program.1 F l)

private theorem offer_none_iff {ns : List Nat} {F : Equations} {l r : Table}
    (nd : ns.Nodup) (good : PairHull.GoodInput (F,(l,r))) :
    offer ns F l r = none ↔
      ∀ e ∈ SparseHull.hull ((F,(l,r)),ns), AffineWidthTwo.implies (F,e) = true := by
  unfold offer
  dsimp only []
  split
  · rename_i skip
    refine ⟨fun _ e he => ?_,fun _ => rfl⟩
    have closed (a : Assignment) (model : PairHull.Models (F,(l,r)) a) : AffineSystem.Holds ([e] : Equations) a := by
      rw [SparseHull.hull_eq good] at he
      exact (holds_cons ..).mpr
        ⟨PairHull.hull_sound (p := ((F,(l,r)),ns)) good nd model e he,by simp [AffineSystem.Holds]⟩
    exact (AffineWidthTwo.implies_exact ..).mpr fun a base =>
      ((skips_affine_exact good skip [e]).mp closed a base) e List.mem_cons_self
  · simp [List.find?_eq_none]

theorem no_fresh_iff {program : Program} {F : Equations}
    (nd : program.1.Nodup) (good : ∀ t ∈ program.2, Good t) :
    firstFresh program F = none ↔
      ∀ l ∈ program.2, ∀ r ∈ program.2, ∀ e ∈ SparseHull.hull ((F,(l,r)),program.1),
        AffineWidthTwo.implies (F,e) = true := by
  simp only [firstFresh,List.findSome?_eq_none_iff]
  exact forall₂_congr fun l hl => forall₂_congr fun r hr => offer_none_iff nd ⟨good l hl,good r hr⟩

private theorem fresh_data {program : Program} {F : Equations} {e : Eqn} (hit : firstFresh program F = some e) :
    e.vars.Sublist program.1 ∧ AffineWidthTwo.implies (F,e) = false ∧
      ∀ a, program.1.Nodup → (∀ t ∈ program.2, Good t) → Feedback.Models (F,program.2) a → e.Holds a := by
  obtain ⟨l,hl,found⟩ := List.exists_of_findSome?_eq_some hit
  obtain ⟨r,hr,source⟩ := List.exists_of_findSome?_eq_some found
  let req : PairHull.Request := ((F,(l,r)),program.1)
  have scan : (SparseHull.hull req).find? (fun e => !AffineWidthTwo.implies (F,e)) = some e := by
    unfold offer at source
    dsimp only [] at source
    split at source
    · contradiction
    · exact source
  have used : e ∈ SparseHull.hull req := List.mem_of_find?_eq_some scan
  have fresh := List.find?_some scan
  have separate : AffineWidthTwo.implies (F,e) = false := by
    cases bit : AffineWidthTwo.implies (F,e) <;> simp_all
  refine ⟨AffineOracleHull.hull_board _ _ e used,separate,?_⟩
  intro a nd good model
  have goodPair : PairHull.GoodInput req.1 := ⟨good l hl,good r hr⟩
  rw [SparseHull.hull_eq goodPair] at used
  exact PairHull.hull_sound (p := req) goodPair nd ⟨model.1,model.2 l hl,model.2 r hr⟩ e used

def program (p : Feedback.Input) : Program := (Feedback.names p,p.2)

def tick (code : Program) (s : State) : State :=
  if s.1 then s else (firstFresh code s.2).elim (true,s.2) fun e => (false,e :: s.2)

def start (p : Feedback.Input) : State := (false,(Feedback.start p).2.1)

def fuel (p : Feedback.Input) : Nat := (program p).1.length + 2

def close (p : Feedback.Input) : State := (tick (program p))^[fuel p] (start p)

noncomputable def level (p : Feedback.Input) (F : Equations) : Nat :=
  Partial.potential (program p).1.toFinset F

def capacity (p : Feedback.Input) : Nat := (Feedback.origin p).1.length + (program p).1.length + 1

noncomputable def Invariant (p : Feedback.Input) (s : State) : Prop :=
  Board (program p).1 s.2 ∧ s.2.length + level p s.2 ≤ capacity p

def Stable (code : Program) (s : State) : Prop := s.1 = true ∧ firstFresh code s.2 = none

theorem start_inv (p : Feedback.Input) : Invariant p (start p) := by
  have bound := (Partial.potential_bound (program p).1.toFinset (start p).2).trans
    (Nat.add_le_add_right (List.toFinset_card_le _) 1)
  have rows : (start p).2.length = (Feedback.origin p).1.length := by simp [start,Feedback.start,Feedback.canonical]
  have measure : level p (start p).2 ≤ (program p).1.length + 1 := bound
  refine ⟨fun _ used => Feedback.canonical_vars used,?_⟩
  unfold capacity
  omega

private theorem fresh_progress {p : Feedback.Input} {s : State} (inv : Invariant p s) {e : Eqn}
    (found : firstFresh (program p) s.2 = some e) : level p (e::s.2) < level p s.2 := by
  obtain ⟨scope,fresh,_⟩ := fresh_data found
  have live : XORSAT.solve s.2 = true := by
    by_contra dead
    have yes := (AffineWidthTwo.implies_exact s.2 e).mpr fun a on =>
      (dead ((XORSAT.solve_eq_true_iff _).mpr ⟨a,on⟩)).elim
    rw [fresh] at yes
    contradiction
  apply Partial.potential_strict
    (fun r hr v hv => List.mem_toFinset.mpr ((inv.1 r hr).subset hv)) _ live fresh
  intro r hr v hv
  obtain rfl := List.mem_singleton.mp hr
  exact List.mem_toFinset.mpr (scope.subset hv)

theorem tick_inv {p : Feedback.Input} {s : State} (inv : Invariant p s) :
    Invariant p (tick (program p) s) := by
  unfold tick
  split
  · exact inv
  · cases found : firstFresh (program p) s.2 with
    | none => exact inv
    | some e =>
      have less := fresh_progress inv found
      refine ⟨?_,?_⟩
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | rest
        · exact (fresh_data found).1
        · exact inv.1 r rest
      · have before := inv.2
        change s.2.length + 1 + level p (e :: s.2) ≤ capacity p
        omega

theorem tick_models (p : Feedback.Input) (good : ∀ t ∈ p.2, Good t) (s : State) (a : Assignment) :
    Feedback.Models ((tick (program p) s).2,p.2) a ↔ Feedback.Models (s.2,p.2) a := by
  unfold tick
  split
  · rfl
  · cases found : firstFresh (program p) s.2 with
    | none => rfl
    | some e =>
      have keeps := (fresh_data found).2.2 a (XORSAT.nodup_labels _) good
      constructor
      · intro fit
        exact ⟨((holds_cons ..).mp fit.1).2,fit.2⟩
      · intro fit
        exact ⟨(holds_cons ..).mpr ⟨keeps fit,fit.1⟩,fit.2⟩

theorem close_models (p : Feedback.Input) (good : ∀ t ∈ p.2, Good t) (a : Assignment) :
    Feedback.Models ((close p).2,p.2) a ↔ Feedback.Models (Feedback.origin p) a := by
  have loop (n : Nat) :
      Feedback.Models (((tick (program p))^[n] (start p)).2,p.2) a ↔ Feedback.Models (Feedback.origin p) a := by
    induction n with
    | zero => exact (Feedback.canonical_exact (XORSAT.nodup_labels _) (Feedback.names_board p) _).and Iff.rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (tick_models p good _ a).trans ih
  exact loop (fuel p)

private theorem stable_after (p : Feedback.Input) (n : Nat) {F : Equations}
    (inv : Invariant p (false,F)) (enough : level p F < n) :
    Stable (program p) (((tick (program p))^[n]) (false,F)) := by
  induction n generalizing F with
  | zero => omega
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    cases hit : firstFresh (program p) F with
    | none =>
      have step : tick (program p) (false,F) = (true,F) := by simp [tick,hit]
      have fixed : tick (program p) (true,F) = (true,F) := rfl
      rw [step,Function.iterate_fixed fixed]
      exact ⟨rfl,hit⟩
    | some e =>
      have step : tick (program p) (false,F) = (false,e::F) := by simp [tick,hit]
      have progress := fresh_progress (s := (false,F)) inv hit
      rw [step]
      exact ih (step ▸ tick_inv inv) (by change level p (e::F) < level p F at progress; omega)

theorem close_stable (p : Feedback.Input) : Stable (program p) (close p) := by
  apply stable_after p _ (start_inv p)
  have bound := (Partial.potential_bound (program p).1.toFinset (start p).2).trans
    (Nat.add_le_add_right (List.toFinset_card_le _) 1)
  change level p (start p).2 < fuel p
  unfold fuel
  change level p (start p).2 ≤ (program p).1.length + 1 at bound
  omega

theorem close_entails_pair {p : Feedback.Input} {l r : Table} (hl : l ∈ p.2) (hr : r ∈ p.2)
    (good : PairHull.GoodInput ((close p).2,(l,r))) {G : Equations}
    (consequence : AffineOracleHull.Covers (PairHull.Models ((close p).2,(l,r))) (program p).1 G)
    {a : Assignment} (base : (close p).2.Holds a) : G.Holds a := by
  let req : PairHull.Request := (((close p).2,(l,r)),(program p).1)
  refine (PairHull.hull_exact (p := req) good (XORSAT.nodup_labels _)).2 G consequence a ?_
  intro e he
  have inSparse : e ∈ SparseHull.hull req := by rwa [SparseHull.hull_eq good]
  have stable := (List.findSome?_eq_none_iff.mp (close_stable p).2) l hl
  have inactive := (List.findSome?_eq_none_iff.mp stable) r hr
  have covered := (offer_none_iff (XORSAT.nodup_labels _) good).mp inactive e inSparse
  exact (AffineWidthTwo.implies_exact ..).mp covered a base

def reduced (p : Feedback.Input) : Feedback.Input := (Feedback.bare (close p).2,p.2)

def run (p : Feedback.Input) : Option Bool := Partial.run (reduced p)

theorem run_exact {p : Feedback.Input} {b : Bool} (good : ∀ t ∈ p.2, Good t)
    (hit : run p = some b) : b = true ↔ Survives p := by
  refine (Partial.run_exact (p := reduced p) good hit).trans (exists_congr fun a => ?_)
  change Feedback.Models (Feedback.origin (reduced p)) a ↔ Feedback.Models (Feedback.origin p) a
  simpa only [Feedback.origin,reduced,PairHull.bare_conditioned] using close_models p good a

def refutes (p : Feedback.Input) : Bool := run p == some false

theorem refutes_sound {p : Feedback.Input} (good : ∀ t ∈ p.2, Good t) (hit : refutes p = true)
    {a : Assignment} (fit : (CollectiveCover.conditioned p.1).Holds a) :
     ∃ t ∈ p.2,signature t.1 a ∈ t.2 := by
  classical
  by_contra no
  push Not at no
  exact Bool.false_ne_true ((run_exact good (beq_iff_eq.mp hit)).mpr ⟨a,fit,no⟩)

#print axioms skips_affine_exact
#print axioms no_fresh_iff
#print axioms tick_inv
#print axioms close_models
#print axioms close_stable
#print axioms close_entails_pair
#print axioms run_exact

end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairClosure
