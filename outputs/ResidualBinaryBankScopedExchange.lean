import ResidualBinaryBankScopedAffine
import ResidualSharedAffineDenialReplayNative
import ResidualAffineFrameHullExact

namespace CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial.Affine.Exchange

open Cslib.Logic.PL Cslib.Complexity
open SharedAffineDenialReplay (build condition survives)
open AffineRelativeBasis (holds_append)

set_option maxHeartbeats 1200000
set_option maxRecDepth 12500

abbrev Interface := XORSAT.System × CNF Nat
abbrev Plan := Interface × CNF Nat

def zeroLabel (v : Nat) : AffineEquation Nat := ⟨[v,v],false⟩

def prepare (sys : XORSAT.System) (pool : CNF Nat) : Interface :=
  (sys ++ pool.distinctVars.map zeroLabel,pool)

def board (p : Plan) (known : CNF Nat) : XORSAT.System :=
  p.1.1 ++ AffineFrameConsequences.hull (p.2 ++ known)

def step (p : Plan) (known : CNF Nat) : CNF Nat :=
  let replay := build (board p known)
  let start := condition replay []
  p.1.2.filter fun r => known.contains r || !survives replay start r

def rounds (p : Plan) (n : Nat) : CNF Nat := (step p)^[n] []

def close (p : Plan) : CNF Nat := rounds p p.1.2.length

def refutes (p : Plan) : Bool := (close p).contains []

def Covered (p : Interface) : Prop := ∀ r ∈ p.2,SharedAffineDenialReplay.Covers p.1 r

theorem zeroLabel_holds (v : Nat) (a : Nat → Bool) : (zeroLabel v).Holds a := by
  cases value : a v <;> simp [zeroLabel,AffineEquation.Holds,value,Bool.add_eq_xor]

theorem prepare_holds (sys : XORSAT.System) (pool : CNF Nat) (a : Nat → Bool) :
    (prepare sys pool).1.Holds a ↔ sys.Holds a := by
  rw [prepare,holds_append]
  exact ⟨And.left,fun h => ⟨h,fun _ used => by
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp used
    exact zeroLabel_holds v a⟩⟩

theorem prepare_covered (sys : XORSAT.System) (pool : CNF Nat) : Covered (prepare sys pool) := by
  intro r offered l used
  have v : l.1 ∈ pool.distinctVars := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,offered,l.2,used⟩)
  exact XORSAT.mem_labels.mpr ⟨zeroLabel l.1,List.mem_append_right _ (List.mem_map_of_mem v),by simp [zeroLabel]⟩

theorem step_characterization {p : Plan} (covered : Covered p.1) {known : CNF Nat} {r : Clause Nat} :
    r ∈ step p known ↔ r ∈ p.1.2 ∧ (r ∈ known ∨ ∀ a, (board p known).Holds a → r.eval a = true) := by
  have lifts (used : r ∈ p.1.2) : SharedAffineDenialReplay.Covers (board p known) r := by
    intro l hl
    obtain ⟨e,he,position⟩ := XORSAT.mem_labels.mp (covered r used l hl)
    exact XORSAT.mem_labels.mpr ⟨e,List.mem_append_left _ he,position⟩
  simp only [step,List.mem_filter,Bool.or_eq_true_iff,List.contains_iff_mem]
  apply and_congr_right
  intro used
  apply or_congr_right
  have exactDenial := SharedAffineDenialReplay.survives_exact (board p known)
    (r := []) (q := r) (by simp [SharedAffineDenialReplay.Covers]) (lifts used)
  simp only [Bool.not_eq_true',Bool.eq_false_iff,Ne,exactDenial,Clause.eval_nil,true_and]
  constructor
  · intro impossible a sat
    cases h : r.eval a
    · exact (impossible ⟨a,sat,by simp [h]⟩).elim
    · rfl
  · rintro law ⟨a,sat,h⟩
    exact h (law a sat)

theorem step_bounded (p : Plan) (known : CNF Nat) : (step p known).Sublist p.1.2 := List.filter_sublist

theorem step_grows {p : Plan} {known : CNF Nat} (sub : known.Sublist p.1.2) : known.Sublist (step p known) := by
  apply List.sublist_filter_iff.mpr
  exact ⟨known,sub,(List.filter_eq_self.mpr fun r used => by simp [used]).symm⟩

theorem rounds_bounded (p : Plan) (n : Nat) : (rounds p n).Sublist p.1.2 := by
  cases n with
  | zero => exact List.nil_sublist _
  | succ n => rw [rounds,Function.iterate_succ_apply']; exact step_bounded ..

theorem rounds_grow (p : Plan) {n m : Nat} (bound : n ≤ m) : (rounds p n).Sublist (rounds p m) := by
  induction bound with
  | refl => exact List.Sublist.refl _
  | @step m _ ih =>
    apply ih.trans
    change (rounds p m).Sublist ((step p)^[m+1] [])
    rw [Function.iterate_succ_apply']
    exact step_grows (rounds_bounded p m)

private theorem fixed_after (p : Plan) (n : Nat) (g : CNF Nat) (sub : g.Sublist p.1.2)
    (fuel : p.1.2.length ≤ g.length+n) : step p ((step p)^[n] g) = (step p)^[n] g := by
  induction n generalizing g with
  | zero =>
    change step p g = g
    have grows := step_grows (p := p) sub
    have bound := (step_bounded p g).length_le
    exact (grows.eq_of_length (by have := grows.length_le; omega)).symm
  | succ n ih =>
    by_cases fixed : step p g = g
    · rwa [Function.iterate_fixed fixed]
    · have grows := step_grows (p := p) sub
      have rise : g.length < (step p g).length := lt_of_le_of_ne grows.length_le
        (fun same => fixed (grows.eq_of_length same).symm)
      rw [Function.iterate_succ_apply]
      exact ih _ (step_bounded ..) (by omega)

theorem close_fixed (p : Plan) : step p (close p) = close p :=
  fixed_after p _ _ (List.nil_sublist _) (by simp)

theorem close_saturated {p : Plan} (covered : Covered p.1) {r : Clause Nat} (offered : r ∈ p.1.2)
    (entailed : ∀ a, (board p (close p)).Holds a → r.eval a = true) : r ∈ close p := by
  rw [← close_fixed p]
  exact (step_characterization covered).mpr ⟨offered,Or.inr entailed⟩

theorem rounds_sound {p : Plan} (covered : Covered p.1) (thin : ∀ r ∈ p.2,r.length ≤ 2)
    (short : ∀ r ∈ p.1.2,r.length ≤ 2) {a : Nat → Bool}
    (affine : p.1.1.Holds a) (binary : p.2.eval a = true) (n : Nat) : (rounds p n).eval a = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((step p)^[n+1] []).eval a = true
    rw [Function.iterate_succ_apply']
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    rcases ((step_characterization covered).mp hr).2 with old | learned
    · exact (CNF.eval_eq_true_iff ..).mp ih r old
    · have width : ∀ c ∈ p.2 ++ rounds p n,c.length ≤ 2 := by
        intro c used
        exact (List.mem_append.mp used).elim (thin c) (fun h => short c ((rounds_bounded p n).subset h))
      have joined : (p.2 ++ rounds p n).eval a = true := by simp [CNF.eval_append,binary,ih]
      exact learned a ((holds_append ..).mpr ⟨affine,AffineFrameConsequences.hull_holds width joined⟩)

theorem refutes_sound {p : Plan} (covered : Covered p.1) (thin : ∀ r ∈ p.2,r.length ≤ 2)
    (short : ∀ r ∈ p.1.2,r.length ≤ 2) (rejected : refutes p = true) :
    ¬ ∃ a, p.1.1.Holds a ∧ p.2.eval a = true := by
  rintro ⟨a,affine,binary⟩
  have live := rounds_sound covered thin short affine binary p.1.2.length
  exact Bool.false_ne_true ((CNF.eval_eq_true_iff ..).mp live [] (List.contains_iff_mem.mp rejected))

theorem refutes_of_closed_board {p : Plan} (covered : Covered p.1) (offered : [] ∈ p.1.2)
    (no : ¬ XORSAT.Satisfiable (board p (close p))) : refutes p = true :=
  List.contains_iff_mem.mpr (close_saturated covered offered fun a sat => (no ⟨a,sat⟩).elim)

theorem refutes_from_first_board {p : Plan} (covered : Covered p.1) (offered : [] ∈ p.1.2)
    (no : ¬ XORSAT.Satisfiable (board p [])) : refutes p = true := by
  have h : [] ∈ rounds p 1 := (step_characterization covered).mpr ⟨offered,Or.inr fun a sat => (no ⟨a,sat⟩).elim⟩
  have nonzero : 1 ≤ p.1.2.length := List.length_pos_of_mem offered
  exact List.contains_iff_mem.mpr ((rounds_grow p nonzero).subset h)

end CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial.Affine.Exchange
