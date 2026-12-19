import ResidualAffineCoverGuardRankFourPair

namespace CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineRelativeBasis (holds_append select_length)
open Linear (Pins pin_row)
open CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family (relative)

set_option maxRecDepth 11800
set_option maxHeartbeats 2300000

def interpolateRow (p v : Nat) (x : Bool) (a b : Bool) : Eqn :=
  if a = b then ⟨[0,v],a⟩ else ⟨[p,v],x + a⟩

def interpolate (names : List Nat) (p : Nat) (a b : Assignment) : Equations :=
  (names.filter (· != p)).map fun v => interpolateRow p v (a p) (a v) (b v)

private theorem parity_rel (p v : Nat) (rhs : Bool) (t : Assignment) :
    (⟨[p,v],rhs⟩ : Eqn).Holds t ↔ relative t p + relative t v = rhs := by
  have cancel : ∀ x y g : Bool, (x ^^ g) + (y ^^ g) = x + y := by decide
  unfold relative
  rw [cancel]
  simp [AffineEquation.Holds,Bool.add_eq_xor,Bool.zero_eq_false]

theorem interpolateRow_exact (p v : Nat) (ap bp av bv : Bool) {t : Assignment}
    (diff : ap ≠ bp) :
    (interpolateRow p v ap av bv).Holds t ↔
      (relative t p = ap → relative t v = av) ∧ (relative t p = bp → relative t v = bv) := by
  have patterns : ∀ x y ap bp av bv : Bool, ap ≠ bp →
      ((if av = bv then y = av else x + y = ap + av) ↔
        (x = ap → y = av) ∧ (x = bp → y = bv)) := by decide
  have test := patterns (relative t p) (relative t v) ap bp av bv diff
  by_cases eq : av = bv
  · simpa only [interpolateRow,eq,ite_true,pin_row] using test
  · simpa only [interpolateRow,eq,ite_false,parity_rel] using test

theorem interpolate_exact {names : List Nat} {p : Nat} {a b : Assignment}
    (used : p ∈ names) (diff : a p ≠ b p) (t : Assignment) :
    (interpolate names p a b).Holds t ↔ Pins names.toFinset a t ∨ Pins names.toFinset b t := by
  constructor
  · intro on
    have localRow (v : Nat) (hv : v ∈ names) (away : v ≠ p) :=
      (interpolateRow_exact p v (a p) (b p) (a v) (b v) diff).mp
        (on _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hv,by simp [away]⟩)))
    by_cases ap : relative t p = a p
    · apply Or.inl
      intro v used
      by_cases equal : v = p
      · simpa [equal] using ap
      · exact (localRow v (List.mem_toFinset.mp used) equal).1 ap
    · have either : ∀ x a b : Bool, a ≠ b → x ≠ a → x = b := by decide
      have bp := either _ _ _ diff ap
      apply Or.inr
      intro v used
      by_cases equal : v = p
      · simpa [equal] using bp
      · exact (localRow v (List.mem_toFinset.mp used) equal).2 bp
  · intro pins r hr
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hr
    have scope : v ∈ names.toFinset := List.mem_toFinset.mpr (List.mem_filter.mp hv).1
    have pivot : p ∈ names.toFinset := List.mem_toFinset.mpr used
    apply (interpolateRow_exact p v (a p) (b p) (a v) (b v) diff).mpr
    rcases pins with first | second
    · exact ⟨fun _ => first v scope,fun bp => (diff ((first p pivot).symm.trans bp)).elim⟩
    · exact ⟨fun ap => (diff (ap.symm.trans (second p pivot))).elim,fun _ => second v scope⟩

theorem interpolate_rank {names : List Nat} {p : Nat} {a b : Assignment}
    (used : p ∈ names) (unique : names.Nodup) (nz : 0 ∉ names)
    (diff : relative a p ≠ relative b p) :
    rank [] (interpolate names p (relative a) (relative b)) + 1 = names.length := by
  let board := interpolate names p (relative a) (relative b)
  let r : Eqn := ⟨[0,p],relative a p⟩
  have law (t : Assignment) : (board ++ [r]).Holds t ↔ (pinList names a).Holds t := by
    rw [holds_append,interpolate_exact used diff,pinList_exact]
    constructor
    · rintro ⟨choices,pin⟩
      have hits := (pin_row ..).mp (pin r (by simp))
      exact choices.elim id (fun other => (diff (hits.symm.trans (other p (List.mem_toFinset.mpr used)))).elim)
    · intro pins
      exact ⟨Or.inl pins,by simpa [AffineSystem.Holds,r,pin_row] using pins p (List.mem_toFinset.mpr used)⟩
  have live : XORSAT.Satisfiable (board ++ [r]) := ⟨a,(law a).mpr ((pinList_exact ..).mpr (fun _ _ => rfl))⟩
  have full := rank_equivalent live law
  rw [pinList_rank names a unique nz,absolute_append] at full
  have one : rank board [r] ≤ 1 := select_length _ _
  have upper : rank [] board ≤ names.length-1 := by
    have first := select_length [] board
    have count : board.length = names.length-1 := by
      change ((names.filter (· != p)).map _).length = _
      rw [List.length_map,← unique.erase_eq_filter,List.length_erase_of_mem used]
    exact first.trans_eq count
  have atLeast : 0 < names.length := List.length_pos_of_mem used
  change rank [] board + 1 = names.length
  omega

end CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction
