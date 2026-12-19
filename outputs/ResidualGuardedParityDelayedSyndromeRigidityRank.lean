import ResidualGuardedParityDelayedSyndromeRigidity

/-! Independent guard coordinates cannot shrink under an equivalent affine presentation. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome

open Cofactor (Assignment)
open AffineRows (Equations Eqn)
open Periods (linear)
open Cslib.Logic.PL

def evaluations (G : Equations) (a : Assignment) : Bits := G.map (fun e => linear e.vars a)

private theorem zero_linear (vs : List Nat) : linear vs (fun _ => 0) = 0 := by
  simp [linear]

theorem equal_evaluations (G : Equations) (zero : G.Holds (fun _ => 0)) (a b : Assignment) :
    evaluations G a = evaluations G b ↔ G.Holds (Quotient.shift a b) := by
  induction G with
  | nil => simp [evaluations,AffineSystem.Holds]
  | cons e G ih =>
    have rhs : e.rhs = 0 := by
      exact (zero e List.mem_cons_self).symm.trans (zero_linear _)
    have hzero : AffineSystem.Holds G (fun _ => 0) := fun r hr => zero r (List.mem_cons_of_mem _ hr)
    have law (x y : Bool) : x=y ↔ x+y=0 := by cases x <;> cases y <;> decide
    simp only [evaluations,List.map_cons,List.cons.injEq,AffineSystem.Holds,List.forall_mem_cons]
    refine and_congr ?_ (ih hzero)
    change linear e.vars a = linear e.vars b ↔ linear e.vars (Quotient.shift a b) = e.rhs
    rw [Quotient.linear_shift,rhs,law]

theorem rows_ge_of_eval_probe (H : Equations) {n : Nat}
    (probe : (Fin n → Bool) → Assignment) (injective : Function.Injective (evaluations H ∘ probe)) :
    n ≤ H.length := by
  let encode (x : Fin n → Bool) (i : Fin H.length) : Bool := (evaluations H (probe x))[i.val]?.getD false
  have lossless : Function.Injective encode := by
    intro x y eq
    apply injective
    apply List.ext_getElem
    · simp [evaluations]
    · intro i hx hy
      have hi : i < H.length := by simpa [evaluations,Function.comp_apply] using hx
      have h := congrFun eq (⟨i,hi⟩ : Fin H.length)
      change (evaluations H (probe x))[i]?.getD false = (evaluations H (probe y))[i]?.getD false at h
      change (evaluations H (probe x))[i] = (evaluations H (probe y))[i]
      have lx : i < (evaluations H (probe x)).length := hx
      have ly : i < (evaluations H (probe y)).length := hy
      rw [List.getElem?_eq_getElem lx,List.getElem?_eq_getElem ly] at h
      exact h
  have sizes := Fintype.card_le_of_injective encode lossless
  simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at sizes
  by_contra short
  exact (Nat.not_le_of_gt (Nat.pow_lt_pow_right (by decide) (Nat.lt_of_not_ge short))) sizes

theorem rowMinimal_of_injective (G : Equations) (zero : G.Holds (fun _ => 0))
    (probe : (Fin G.length → Bool) → Assignment) (injective : Function.Injective (evaluations G ∘ probe)) :
    RowMinimal G := by
  intro H same
  have hzero := (same _).mpr zero
  apply rows_ge_of_eval_probe H probe
  intro x y eq
  apply injective
  exact (equal_evaluations G zero ..).mpr ((same _).mp ((equal_evaluations H hzero ..).mp eq))

/-- A linear encoding that recovers existing guard constraints cannot use fewer rows. -/
theorem rows_ge_of_linear_pullback {G H : Equations} {n : Nat}
    (zeroG : G.Holds (fun _ => 0)) (zeroH : H.Holds (fun _ => 0))
    (probe : (Fin n → Bool) → Assignment) (injective : Function.Injective (evaluations G ∘ probe))
    (chart : Assignment → Assignment)
    (linearChart : ∀ a b, chart (Quotient.shift a b) = Quotient.shift (chart a) (chart b))
    (recovers : ∀ a, H.Holds (chart a) → G.Holds a) : n ≤ H.length := by
  apply rows_ge_of_eval_probe H (chart ∘ probe)
  intro x y same
  apply injective
  apply (equal_evaluations G zeroG ..).mpr
  apply recovers
  rw [linearChart]
  exact (equal_evaluations H zeroH ..).mp same

namespace SignatureImage

theorem compiled_minimal (G : Equations) (fs : Body) (zero : G.Holds (fun _ => 0)) :
    RowMinimal (compile G fs).1 := by
  let gt := guard G (complete G fs)
  have zero' : gt.Holds (fun _ => 0) := by
    have allZero (e : Eqn) (he : e ∈ G) : e.rhs = 0 := by
      exact (zero e he).symm.trans (zero_linear _)
    intro e he
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he
    exact (zero_linear _).trans (allZero q.1 (List.fst_mem_of_mem_zipIdx hq)).symm
  let probe (x : Fin gt.length → Bool) : Assignment := fun v =>
    let key := Nat.unpair (v/2)
    if inside : key.1 = 0 ∧ key.2 < gt.length then x ⟨key.2,inside.2⟩ else false
  apply rowMinimal_of_injective gt zero' probe
  intro x y eq
  funext j
  have index : j.val < G.length := by simpa only [gt,guard_length] using j.isLt
  have read (u : Fin gt.length → Bool) (i k : Nat) (ok : k < gt.length) :
      probe u (coordinate i k) = if i=0 then u ⟨k,ok⟩ else false := by
    have pair : coordinate i k / 2 = Nat.pair i k := by unfold coordinate; omega
    simp only [probe,pair,Nat.unpair_pair]
    by_cases first : i=0 <;> simp [first,ok]
  have sum (u : Fin gt.length → Bool) (ls : Body) (base : Nat) (positive : 0 < base) :
      ((ls.zipIdx base).map (fun p => probe u (coordinate p.2 j.val))).sum = 0 := by
    rw [List.map_congr_left (show ∀ p ∈ ls.zipIdx base, probe u (coordinate p.2 j.val) = 0 by
      intro p hp
      rw [read u _ _ j.isLt,ite_eq_right (by have h := List.le_snd_of_mem_zipIdx hp; omega)]
      rfl)]
    simp
  have signal (u : Fin gt.length → Bool) :
      ((complete G fs).zipIdx.map (fun p => probe u (coordinate p.2 j.val))).sum = u j := by
    cases fs with
    | nil => simp [complete,read u _ _ j.isLt]
    | cons f tail =>
      change probe u (coordinate 0 j.val) + (((tail++[free G (f::tail)]).zipIdx 1).map
        (fun p => probe u (coordinate p.2 j.val))).sum = u j
      rw [sum u _ 1 (by decide),add_zero,read u _ _ j.isLt]
      rfl
  have selected (u : Fin gt.length → Bool) : (evaluations gt (probe u))[j.val]? = some (u j) := by
    unfold evaluations gt guard
    simp only [List.getElem?_map,List.getElem?_zipIdx,List.getElem?_eq_getElem index,Nat.zero_add,
      Option.map_some,linear,List.map_map,Function.comp_apply]
    exact congrArg some (signal u)
  have seen := congrArg (fun s : Bits => s[j.val]?) eq
  change (evaluations gt (probe x))[j.val]? = (evaluations gt (probe y))[j.val]? at seen
  rw [selected x,selected y] at seen
  exact Option.some.inj seen

end SignatureImage

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.rowMinimal_of_injective
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.SignatureImage.compiled_minimal
