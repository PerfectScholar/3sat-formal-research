import ResidualAffinePhaseMaskGramHullNative

/-! For nonnegative signed representations, a conditional first moment
detects support. There is no need to square the table. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support.Nonnegative

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations Eqn Board)
open Cofactor (Assignment)
open AffineClauseVolume (Covered Bits extend)
open scoped BigOperators

set_option maxHeartbeats 2400000
set_option maxRecDepth 13000

def NonnegativeValues (ts : Table) : Prop := ∀ a : Assignment,0 ≤ value a ts

theorem total_zero_iff {ts : Table} (nonnegative : NonnegativeValues ts) :
    total ts = 0 ↔ ∀ a : Assignment,value a ts = 0 := by
  classical
  let nameset := (names ts).toFinset
  have scope : ∀ t ∈ ts,Covered nameset t.1 := by
    intro t ht e he v hv
    exact List.mem_toFinset.mpr (names_scope ht e he hv)
  constructor
  · intro zero a
    have law := total_exact scope
    rw [zero,zero_mul] at law
    have sum : (∑ x : Bits nameset,value (extend nameset x) ts) = 0 :=
      (mul_eq_zero.mp law.symm).resolve_left (by positivity)
    have each := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => nonnegative (extend nameset x))).mp sum
    let bit : Bits nameset := fun v => a v
    have agrees (v : Nat) (hv : v ∈ names ts) : extend nameset bit v = a v := by
      have h : v ∈ nameset := List.mem_toFinset.mpr hv
      simp [extend,h,bit]
    exact (value_agree (fun _ h => h) agrees).symm.trans (each bit (Finset.mem_univ _))
  · intro vanish
    have law := total_exact scope
    simp only [vanish,Finset.sum_const_zero,mul_zero] at law
    have live : (0 : Int) < (AffineClauseVolume.worlds nameset []).card := by
      exact_mod_cast (Finset.card_pos.mpr ((AffineClauseVolume.nonempty_worlds
        (s := nameset) (F := []) (by simp [Covered])).mpr ⟨fun _ => false,by simp [AffineSystem.Holds]⟩))
    exact (mul_eq_zero.mp law).resolve_right (ne_of_gt live)

def occurs (p : Table × Equations) : Bool := decide (total (masked p) ≠ 0)

theorem occurs_eq {ts : Table} (nonnegative : NonnegativeValues ts) (F : Equations) :
    occurs (ts,F) = Support.occurs (ts,F) := by
  have maskNonnegative : NonnegativeValues (masked (ts,F)) := by
    intro a
    rw [masked_value]
    exact mul_nonneg (nonnegative a) (by classical simp [indicator]; split <;> omega)
  change decide (total (masked (ts,F)) ≠ 0) = decide (energy (masked (ts,F)) ≠ 0)
  apply Bool.eq_iff_iff.mpr
  simpa only [decide_eq_true_eq] using
    not_congr ((total_zero_iff maskNonnegative).trans (energy_exact _).symm)

def choose (p : Table × Equations) (ps : Pins) (v : Nat) : Pins :=
  let no := (v,false)::ps
  if occurs (p.1,pins no ++ p.2) then no else (v,true)::ps

private theorem choose_eq (p : Table × Equations) (nonnegative : NonnegativeValues p.1) :
    choose p = Support.choose p := by
  ext ps v
  simp only [choose,Support.choose,occurs_eq nonnegative]

def witness (p : Search) : Option Pins :=
  if occurs p.1 then some (p.2.foldl (choose p.1) []) else none

theorem witness_eq (p : Search) (nonnegative : NonnegativeValues p.1.1) :
    witness p = Support.witness p := by
  simp only [witness,Support.witness,choose_eq p.1 nonnegative]
  obtain ⟨⟨t,g⟩,ns⟩ := p
  rw [occurs_eq nonnegative]

def escape (p : Table × Equations) : Option Eqn :=
  p.2.find? fun e => occurs (p.1,[AffineWidthTwo.negate e])

private theorem escape_eq (p : Table × Equations) (nonnegative : NonnegativeValues p.1) :
    escape p = Support.escape p := by
  simp only [escape,Support.escape,occurs_eq nonnegative]

def escapePoint (p : Frame) : Option (Pins × Eqn) :=
  (escape (p.1.1,p.2)).bind fun e =>
    (witness ((p.1.1,[AffineWidthTwo.negate e]),p.1.2)).map fun w => (w,e)

private theorem escapePoint_eq (p : Frame) (nonnegative : NonnegativeValues p.1.1) :
    escapePoint p = Support.escapePoint p := by
  have step (e : Eqn) := witness_eq ((p.1.1,[AffineWidthTwo.negate e]),p.1.2) nonnegative
  simp only [escapePoint,Support.escapePoint,escape_eq (p.1.1,p.2) nonnegative,step]

def extendHull (p : Frame) : Equations :=
  (escapePoint p).elim p.2 (fun w => adjoin ((p.1.2,p.2),w))

theorem extend_board_length {p : Frame} (b : Board p.1.2 p.2) :
    Board p.1.2 (extendHull p) ∧ (extendHull p).length ≤ p.2.length := by
  cases found : escapePoint p with
  | none => simpa [extendHull,found] using b
  | some pair =>
    obtain ⟨w,e⟩ := pair
    have member : e ∈ p.2 := by
      unfold escapePoint at found
      cases picked : escape (p.1.1,p.2) with
      | none => simp [picked] at found
      | some r =>
        have atList := List.mem_of_find?_eq_some
          (show p.2.find? (fun r => occurs (p.1.1,[AffineWidthTwo.negate r])) = some r from picked)
        rw [picked,Option.bind_some] at found
        obtain ⟨w',_,eq⟩ := Option.map_eq_some_iff.mp found
        exact (show r = e from congrArg Prod.snd eq) ▸ atList
    exact ⟨by simpa only [extendHull,found,Option.elim_some] using adjoin_board ((p.1.2,p.2),(w,e)),
      by simpa only [extendHull,found,Option.elim_some] using (adjoin_shrinks (p := ((p.1.2,p.2),(w,e))) member).le⟩

def grow (p : Table × Names) (F : Equations) : Equations :=
  p.2.foldl (fun board _ => extendHull (p,board)) F

private theorem grow_eq (p : Table × Names) (nonnegative : NonnegativeValues p.1) (F : Equations) :
    grow p F = Support.grow p F := by
  have step (g : Equations) : extendHull (p,g) = Support.extendHull (p,g) := by
    simp only [extendHull,Support.extendHull,escapePoint_eq (p,g) nonnegative]
  simp only [grow,Support.grow,step]

def hull (ts : Table) : Option Equations :=
  let ns := names ts
  (witness ((ts,[]),ns)).map fun w => grow (ts,ns) (seed (ns,w))

theorem hull_eq {ts : Table} (nonnegative : NonnegativeValues ts) :
    hull ts = Support.hull ts := by
  simp only [hull,Support.hull,witness_eq ((ts,[]),names ts) nonnegative,grow_eq (ts,names ts) nonnegative]

#print axioms total_zero_iff
#print axioms occurs_eq
#print axioms witness_eq
#print axioms extend_board_length
#print axioms hull_eq

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support.Nonnegative
