import ResidualHornSharedBinary
import ResidualAffinePhaseMaskGramHull

/-! Learn the affine hull of each shared trace by asking for a witness
against one candidate equation at a time. A successful witness removes a row. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedAffine

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations Board)
open SharedClosure (Blocks Job eligible eligible_exact ask ask_exact Trace shared boardModel glue localModel)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support
  (Pins read pin_agree adjoin adjoin_board adjoin_keeps adjoin_least adjoin_shrinks)

local notation "HullSeed" => AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support.seed
local notation "PinRows" => AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support.pins
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support
  (seed_board seed_holds seed_length)

set_option maxHeartbeats 2600000
set_option maxRecDepth 19500

def choose (test : Pins → Bool) (ps : Pins) (v : Nat) : Pins :=
  (v,!test ((v,false)::ps))::ps

def recover (test : Pins → Bool) (s : Names) : Pins := s.foldl (choose test) []

def PinTest (test : Pins → Bool) (R : Assignment → Prop) : Prop :=
  ∀ ps, test ps = true ↔ ∃ a, R a ∧ (PinRows ps).Holds a

private theorem choose_live {test : Pins → Bool} {R : Assignment → Prop} (exactTest : PinTest test R)
    {ps : Pins} (live : test ps = true) (v : Nat) : test (choose test ps v) = true := by
  by_cases no : test ((v,false)::ps) = true
  · simp [choose,no]
  · obtain ⟨a,ha,kept⟩ := (exactTest ps).mp live
    have put (bit : Bool) (hv : a v = bit) : (PinRows ((v,bit)::ps)).Holds a := by
      intro e he
      rcases List.mem_cons.mp he with rfl | rest
      · exact (AffineClauseVolume.pin_holds ..).mpr hv
      · exact kept e rest
    have yes : a v = true := Bool.eq_true_of_not_eq_false
      (fun h => no ((exactTest _).mpr ⟨a,ha,put false h⟩))
    have tried : test ((v,true)::ps) = true := (exactTest _).mpr ⟨a,ha,put true yes⟩
    simpa [choose,Bool.eq_false_iff.mpr no] using tried

theorem recover_exact {test : Pins → Bool} {R : Assignment → Prop} (exactTest : PinTest test R)
    (live : test [] = true) (s : Names) :
    ∃ a, R a ∧ ∀ v ∈ s,a v = read (recover test s) v := by
  have loop (todo : Names) (ps : Pins) (existsNow : test ps = true) :
      test (todo.foldl (choose test) ps) = true ∧
      (todo.foldl (choose test) ps).map Prod.fst = todo.reverse ++ ps.map Prod.fst := by
    induction todo generalizing ps with
    | nil => exact ⟨existsNow,by simp⟩
    | cons v tail ih =>
      obtain ⟨yes,labels⟩ := ih (choose test ps v) (choose_live exactTest existsNow v)
      exact ⟨yes,by simpa [choose,List.reverse_cons,List.append_assoc] using labels⟩
  obtain ⟨h,scope⟩ := loop s [] live
  obtain ⟨a,good,agrees⟩ := (exactTest _).mp h
  refine ⟨a,good,fun v hv => (pin_agree agrees (v := v) ?_).symm⟩
  rw [scope]
  simpa using hv

theorem ask_test {cap : Nat} {b : Mixed} (shape : eligible cap b = true) :
    PinTest (ask cap b) (MixedHolds b) := by
  intro ps
  rw [ask_exact shape]
  change (∃ a, MixedHolds b a ∧ ∀ l ∈ ps,a l.1 = l.2) ↔
    (∃ a, MixedHolds b a ∧ AffineSystem.Holds (ps.map AffineClauseLearning.pin) a)
  apply exists_congr
  intro a
  constructor
  · rintro ⟨model,h⟩
    refine ⟨model,fun e he => ?_⟩
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp he
    exact (AffineClauseVolume.pin_holds ..).mpr (h l hl)
  · rintro ⟨model,h⟩
    exact ⟨model,fun l hl => (AffineClauseVolume.pin_holds ..).mp (h _ (List.mem_map_of_mem hl))⟩

def withViolation (b : Mixed) (e : Eqn) : Mixed := (AffineWidthTwo.negate e :: b.1,b.2)

theorem withViolation_shape {cap : Nat} {b : Mixed} (h : eligible cap b = true) (e : Eqn) :
    eligible (cap+1) (withViolation b e) = true := by
  obtain ⟨count,horn⟩ := (eligible_exact ..).mp h
  exact (eligible_exact ..).mpr ⟨Nat.succ_le_succ count,horn⟩

theorem withViolation_exact (b : Mixed) (e : Eqn) (a : Assignment) :
    MixedHolds (withViolation b e) a ↔ MixedHolds b a ∧ ¬e.Holds a := by
  simp only [MixedHolds,PositiveDefects.OrientedHorn.Holds,withViolation,
    AffineSystem.Holds,List.forall_mem_cons,AffineWidthTwo.negate_exact]
  tauto

abbrev Request := Mixed × Names
abbrev Frame := Request × Equations

def Covers (p : Request) (F : Equations) : Prop := ∀ a, Trace p.1 p.2 a → F.Holds a

def Least (p : Request) (F : Equations) : Prop :=
  ∀ G : Equations, Covers p G → ∀ a, F.Holds a → G.Holds a

def escape (cap : Nat) (p : Frame) : Option Eqn :=
  p.2.find? (fun e => ask (cap+1) (withViolation p.1.1 e) [])

theorem escape_none {cap : Nat} {p : Frame} (shape : eligible cap p.1.1 = true)
    (board : Board p.1.2 p.2) : escape cap p = none ↔ Covers p.1 p.2 := by
  rw [escape,List.find?_eq_none]
  constructor
  · intro closed a ha e he
    obtain ⟨w,hw,agree⟩ := ha
    have atW : e.Holds w := by
      by_contra violation
      have good := (ask_test (withViolation_shape shape e) []).mpr
        ⟨w,(withViolation_exact ..).mpr ⟨hw,violation⟩,fun _ h => nomatch h⟩
      exact closed e he good
    change (e.vars.map a).sum = e.rhs
    rw [List.map_congr_left (fun v hv => (agree v ((board e he).subset hv)).symm)]
    exact atW
  · intro closed e he possible
    obtain ⟨w,hw,_⟩ := (ask_test (withViolation_shape shape e) []).mp possible
    obtain ⟨model,bad⟩ := (withViolation_exact ..).mp hw
    exact bad (closed w ⟨w,model,fun _ _ => rfl⟩ e he)

def point (cap : Nat) (p : Request) (e : Eqn) : Pins :=
  recover (ask (cap+1) (withViolation p.1 e)) p.2

theorem point_exact {cap : Nat} {p : Frame} {e : Eqn} (shape : eligible cap p.1.1 = true)
    (board : Board p.1.2 p.2) (hit : escape cap p = some e) :
    e ∈ p.2 ∧ Trace p.1.1 p.1.2 (read (point cap p.1 e)) ∧ ¬e.Holds (read (point cap p.1 e)) := by
  have used := List.mem_of_find?_eq_some hit
  obtain ⟨w,hw,agree⟩ := recover_exact (ask_test (withViolation_shape shape e))
    (List.find?_some (p := fun e => ask (cap+1) (withViolation p.1.1 e) []) hit) p.1.2
  obtain ⟨on,bad⟩ := (withViolation_exact ..).mp hw
  refine ⟨used,⟨w,on,agree⟩,fun model => bad ?_⟩
  change (e.vars.map w).sum = e.rhs
  rw [List.map_congr_left (fun v hv => agree v ((board e used).subset hv))]
  exact model

def advance (cap : Nat) (p : Request) (F : Equations) : Equations :=
  match escape cap (p,F) with
  | none => F
  | some e => adjoin ((p.2,F),(point cap p e,e))

theorem advance_bounds (cap : Nat) (p : Request) (F : Equations) (board : Board p.2 F) :
    Board p.2 (advance cap p F) ∧ (advance cap p F).length ≤ F.length := by
  cases h : escape cap (p,F) with
  | none => simpa [advance,h] using board
  | some e =>
    have used : e ∈ F := List.mem_of_find?_eq_some h
    exact ⟨by simpa [advance,h] using adjoin_board ((p.2,F),(point cap p e,e)),
      by simpa [advance,h] using (adjoin_shrinks (p := ((p.2,F),(point cap p e,e))) used).le⟩

theorem iterate_bounds (cap : Nat) (p : Request) (n : Nat) (F : Equations) (board : Board p.2 F) :
    Board p.2 ((advance cap p)^[n] F) ∧ ((advance cap p)^[n] F).length ≤ F.length := by
  induction n with
  | zero => exact ⟨board,le_rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨scope,smaller⟩ := advance_bounds cap p _ ih.1
    exact ⟨scope,smaller.trans ih.2⟩

theorem iterate_correct {cap : Nat} {p : Request} (shape : eligible cap p.1 = true)
    (distinct : p.2.Nodup) (fuel : Nat) (F : Equations) (board : Board p.2 F) (enough : F.length ≤ fuel)
    {a₀ : Assignment} (anchor : F.Holds a₀) (least : Least p F) :
    Covers p ((advance cap p)^[fuel] F) ∧ Least p ((advance cap p)^[fuel] F) := by
  induction fuel generalizing F with
  | zero =>
    have empty : F = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero enough)
    exact ⟨by simp [empty,Covers,AffineSystem.Holds],least⟩
  | succ fuel ih =>
    cases h : escape cap (p,F) with
    | none =>
      rw [Function.iterate_fixed (show advance cap p F = F by simp [advance,h])]
      exact ⟨(escape_none shape board).mp h,least⟩
    | some e =>
      obtain ⟨used,trace,miss⟩ := point_exact shape board h
      let next := adjoin ((p.2,F),(point cap p e,e))
      have less : next.length < F.length := adjoin_shrinks used
      have num : next.length ≤ fuel := by omega
      have keeps : next.Holds a₀ := adjoin_keeps distinct board used miss anchor
      have smallest : Least p next := fun G covers a on =>
        adjoin_least distinct board used miss anchor (least G covers) (covers _ trace) on
      rw [Function.iterate_succ_apply,show advance cap p F = next by simp [advance,h,next]]
      exact ih next (adjoin_board _) num keeps smallest

def grow (cap : Nat) (p : Request) (w : Pins) : Equations :=
  (advance cap p)^[p.2.length] (HullSeed (p.2,w))

def impossible : Equations := [⟨[],true⟩]

def hull (cap : Nat) (p : Request) : Equations :=
  if ask cap p.1 [] then grow cap p (recover (ask cap p.1) p.2) else impossible

theorem impossible_false (a : Assignment) : ¬ impossible.Holds a := by
  intro h
  have bad := h ⟨[],true⟩ (by simp [impossible])
  change false = true at bad
  contradiction

theorem hull_exact {cap : Nat} {p : Request} (shape : eligible cap p.1 = true)
    (distinct : p.2.Nodup) : Covers p (hull cap p) ∧ Least p (hull cap p) := by
  by_cases live : ask cap p.1 [] = true
  · let w := recover (ask cap p.1) p.2
    obtain ⟨a,ha,agree⟩ := recover_exact (ask_test shape) live p.2
    have least : Least p (HullSeed (p.2,w)) := by
      intro G covers x on
      apply covers x
      refine ⟨a,ha,fun v hv => (agree v hv).trans ?_⟩
      exact ((AffineClauseVolume.pin_holds ..).mp (on _ (List.mem_map_of_mem hv))).symm
    simpa only [hull,live,ite_true,grow,w] using iterate_correct shape distinct p.2.length
      (HullSeed (p.2,w)) (seed_board _) (seed_length _).le (seed_holds _) least
  · have absent (a : Assignment) (trace : Trace p.1 p.2 a) : False := by
      obtain ⟨w,hw,_⟩ := trace
      apply live
      exact (ask_test shape []).mpr ⟨w,hw,fun _ h => nomatch h⟩
    rw [hull,ite_eq_right live]
    exact ⟨fun a trace => (absent a trace).elim,fun _ _ a on => (impossible_false a on).elim⟩

theorem hull_board (cap : Nat) (p : Request) : Board p.2 (hull cap p) := by
  unfold hull
  split
  · exact (iterate_bounds cap p p.2.length _ (seed_board _)).1
  · intro e he
    obtain rfl := List.mem_singleton.mp he
    exact List.nil_sublist _

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedAffine
