import ResidualHornSharedAffine

namespace CanonicalResidual.PhaseJoin.AffineOracleHull

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations Board)
open AffineObservationRank.HornMinimumSamples.SharedAffine (PinTest recover recover_exact)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support
  (Pins read pins seed seed_board seed_holds seed_length adjoin adjoin_board adjoin_keeps adjoin_least adjoin_shrinks)

set_option maxHeartbeats 3000000
set_option maxRecDepth 19500

abbrev Oracle := Equations → Pins → Bool

def Exact (ask : Oracle) (R : Assignment → Prop) : Prop :=
  ∀ extra, PinTest (ask extra) (fun a => R a ∧ extra.Holds a)

def Trace (R : Assignment → Prop) (ns : List Nat) (a : Assignment) : Prop :=
  ∃ w, R w ∧ ∀ v ∈ ns, w v = a v

def Covers (R : Assignment → Prop) (ns : List Nat) (F : Equations) : Prop :=
  ∀ a, Trace R ns a → F.Holds a

def Least (R : Assignment → Prop) (ns : List Nat) (F : Equations) : Prop :=
  ∀ G : Equations, Covers R ns G → ∀ a, F.Holds a → G.Holds a

def escape (ask : Oracle) (F : Equations) : Option Eqn :=
  F.find? fun e => ask [AffineWidthTwo.negate e] []

private theorem violation {e : Eqn} {a : Assignment} :
    (show Equations from [AffineWidthTwo.negate e]).Holds a ↔ ¬e.Holds a := by
  simp only [AffineSystem.Holds,List.forall_mem_singleton,AffineWidthTwo.negate_exact]

theorem escape_none {ask : Oracle} {R : Assignment → Prop} {ns : List Nat} {F : Equations}
    (accurate : Exact ask R) (board : Board ns F) : escape ask F = none ↔ Covers R ns F := by
  rw [escape,List.find?_eq_none]
  constructor
  · intro closed a ha e he
    obtain ⟨w,hw,agree⟩ := ha
    have atW : e.Holds w := by
      by_contra bad
      exact closed e he ((accurate _ []).mpr ⟨w,⟨hw,violation.mpr bad⟩,by simp [pins,AffineSystem.Holds]⟩)
    change (e.vars.map a).sum = e.rhs
    rw [List.map_congr_left (fun v hv => (agree v ((board e he).subset hv)).symm)]
    exact atW
  · intro closed e he possible
    obtain ⟨w,⟨hw,bad⟩,_⟩ := (accurate _ []).mp possible
    exact (violation.mp bad) (closed w ⟨w,hw,fun _ _ => rfl⟩ e he)

def point (ask : Oracle) (ns : List Nat) (e : Eqn) : Pins :=
  recover (ask [AffineWidthTwo.negate e]) ns

theorem point_exact {ask : Oracle} {R : Assignment → Prop} {ns : List Nat} {F : Equations}
    {e : Eqn} (accurate : Exact ask R) (board : Board ns F) (hit : escape ask F = some e) :
    e ∈ F ∧ Trace R ns (read (point ask ns e)) ∧ ¬e.Holds (read (point ask ns e)) := by
  have used := List.mem_of_find?_eq_some hit
  obtain ⟨w,⟨hw,bad⟩,agree⟩ := recover_exact (accurate [AffineWidthTwo.negate e])
    (List.find?_some (p := fun e => ask [AffineWidthTwo.negate e] []) hit) ns
  refine ⟨used,⟨w,hw,agree⟩,fun model => (violation.mp bad) ?_⟩
  change (e.vars.map w).sum = e.rhs
  rw [List.map_congr_left (fun v hv => agree v ((board e used).subset hv))]
  exact model

def advance (ask : Oracle) (ns : List Nat) (F : Equations) : Equations :=
  match escape ask F with
  | none => F
  | some e => adjoin ((ns,F),(point ask ns e,e))

theorem advance_bounds (ask : Oracle) (ns : List Nat) (F : Equations) (board : Board ns F) :
    Board ns (advance ask ns F) ∧ (advance ask ns F).length ≤ F.length := by
  cases h : escape ask F with
  | none => simpa [advance,h] using board
  | some e =>
    have used : e ∈ F := List.mem_of_find?_eq_some h
    exact ⟨by simpa [advance,h] using adjoin_board ((ns,F),(point ask ns e,e)),
      by simpa [advance,h] using (adjoin_shrinks (p := ((ns,F),(point ask ns e,e))) used).le⟩

theorem iterate_bounds (ask : Oracle) (ns : List Nat) (n : Nat) (F : Equations) (board : Board ns F) :
    Board ns ((advance ask ns)^[n] F) ∧ ((advance ask ns)^[n] F).length ≤ F.length := by
  induction n with
  | zero => exact ⟨board,le_rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨scope,smaller⟩ := advance_bounds ask ns _ ih.1
    exact ⟨scope,smaller.trans ih.2⟩

theorem iterate_correct {ask : Oracle} {R : Assignment → Prop} {ns : List Nat}
    (accurate : Exact ask R) (distinct : ns.Nodup) (fuel : Nat) (F : Equations)
    (board : Board ns F) (enough : F.length ≤ fuel) {a₀ : Assignment} (anchor : F.Holds a₀)
    (least : Least R ns F) :
    Covers R ns ((advance ask ns)^[fuel] F) ∧ Least R ns ((advance ask ns)^[fuel] F) := by
  induction fuel generalizing F with
  | zero =>
    have empty : F = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero enough)
    exact ⟨by simp [empty,Covers,AffineSystem.Holds],least⟩
  | succ fuel ih =>
    cases h : escape ask F with
    | none =>
      rw [Function.iterate_fixed (show advance ask ns F = F by simp [advance,h])]
      exact ⟨(escape_none accurate board).mp h,least⟩
    | some e =>
      obtain ⟨used,trace,miss⟩ := point_exact accurate board h
      let next := adjoin ((ns,F),(point ask ns e,e))
      have less : next.length < F.length := adjoin_shrinks used
      have num : next.length ≤ fuel := by omega
      have keeps : next.Holds a₀ := adjoin_keeps distinct board used miss anchor
      have smallest : Least R ns next := fun G covers a on =>
        adjoin_least distinct board used miss anchor (least G covers) (covers _ trace) on
      rw [Function.iterate_succ_apply,show advance ask ns F = next by simp [advance,h,next]]
      exact ih next (adjoin_board _) num keeps smallest

def grow (ask : Oracle) (ns : List Nat) (w : Pins) : Equations :=
  (advance ask ns)^[ns.length] (seed (ns,w))

def impossible : Equations := [⟨[],true⟩]

def hull (ask : Oracle) (ns : List Nat) : Equations :=
  if ask [] [] then grow ask ns (recover (ask []) ns) else impossible

theorem impossible_false (a : Assignment) : ¬ impossible.Holds a := by
  intro h
  have bad := h ⟨[],true⟩ (by simp [impossible])
  change false = true at bad
  contradiction

theorem hull_exact {ask : Oracle} {R : Assignment → Prop} {ns : List Nat}
    (accurate : Exact ask R) (distinct : ns.Nodup) :
    Covers R ns (hull ask ns) ∧ Least R ns (hull ask ns) := by
  by_cases live : ask [] [] = true
  · let w := recover (ask []) ns
    obtain ⟨a,⟨ha,_⟩,agree⟩ := recover_exact (accurate []) live ns
    have least : Least R ns (seed (ns,w)) := by
      intro G covers x on
      apply covers x
      refine ⟨a,ha,fun v hv => (agree v hv).trans ?_⟩
      exact ((AffineClauseVolume.pin_holds ..).mp (on _ (List.mem_map_of_mem hv))).symm
    simpa only [hull,live,ite_true,grow,w] using iterate_correct accurate distinct ns.length
      (seed (ns,w)) (seed_board _) (seed_length _).le (seed_holds _) least
  · have absent (a : Assignment) (trace : Trace R ns a) : False := by
      obtain ⟨w,hw,_⟩ := trace
      exact live ((accurate [] []).mpr ⟨w,⟨hw,by simp [AffineSystem.Holds]⟩,by simp [pins,AffineSystem.Holds]⟩)
    rw [hull,ite_eq_right live]
    exact ⟨fun a trace => (absent a trace).elim,fun _ _ a on => (impossible_false a on).elim⟩

theorem hull_board (ask : Oracle) (ns : List Nat) : Board ns (hull ask ns) := by
  unfold hull
  split
  · exact (iterate_bounds ask ns ns.length _ (seed_board _)).1
  · intro e he
    obtain rfl := List.mem_singleton.mp he
    exact List.nil_sublist _

end CanonicalResidual.PhaseJoin.AffineOracleHull
