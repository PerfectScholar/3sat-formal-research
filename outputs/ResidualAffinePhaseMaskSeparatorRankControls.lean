import ResidualAffinePhaseMaskSeparatorRectangles

/-! A rank-unbounded family whose unit restrictions are decided by affine elimination. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Separator.RankControls

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn Equations)
open Cofactor (Assignment)
open TwoTerminal (Names)
open AffineClauseVolume (Satisfiable)

private def link {n : Nat} (i : Fin n) : Eqn := ⟨[2*i.val,2*i.val+1],false⟩

def pairs (n : Nat) : Equations := List.ofFn (@link n)

def evenNames (n : Nat) : Names := List.ofFn fun i : Fin n => 2*i.val

def paint {n : Nat} (w : Fin n → Bool) (v : Nat) : Bool :=
  if i : v/2 < n then w ⟨v/2,i⟩ else false

private theorem paint_even {n : Nat} (w : Fin n → Bool) (i : Fin n) :
    paint w (2*i.val) = w i := by
  simp [paint,show 2*i.val/2 = i.val by omega,i.isLt]

private theorem paint_odd {n : Nat} (w : Fin n → Bool) (i : Fin n) :
    paint w (2*i.val+1) = w i := by
  simp [paint,show (2*i.val+1)/2 = i.val by omega,i.isLt]

private theorem even_mem {n : Nat} (i : Fin n) : 2*i.val ∈ evenNames n := List.mem_ofFn.mpr ⟨i,rfl⟩

private theorem odd_away {n : Nat} (i : Fin n) : 2*i.val+1 ∉ evenNames n := by
  intro listed
  obtain ⟨j,eq⟩ := List.mem_ofFn.mp listed
  change 2*j.val = 2*i.val+1 at eq
  omega

private theorem link_exact {n : Nat} (i : Fin n) (a : Assignment) :
    (link i).Holds a ↔ a (2*i.val) = a (2*i.val+1) := by
  change a (2*i.val) + (a (2*i.val+1) + 0) = false ↔ _
  rw [add_zero]
  cases a (2*i.val) <;> cases a (2*i.val+1) <;> decide

theorem painted_model {n : Nat} (w : Fin n → Bool) : (pairs n).Holds (paint w) := by
  intro e used
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp used
  exact (link_exact ..).mpr ((paint_even w i).trans (paint_odd w i).symm)

theorem painted_splice {n : Nat} (x y : Fin n → Bool) :
    (pairs n).Holds (merge (evenNames n) (paint y) (paint x)) ↔ x = y := by
  have row (i : Fin n) : (link i).Holds (merge (evenNames n) (paint y) (paint x)) ↔ x i = y i := by
    simp [link_exact,merge,even_mem i,odd_away i,paint_even,paint_odd]
  constructor
  · intro live
    exact funext fun i => (row i).mp (live _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
  · intro eq e used
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp used
    exact (row i).mpr (congrFun eq i)

theorem pairs_rank (n : Nat) : (bridge (pairs n) (evenNames n)).length = n := by
  let cut := evenNames n
  let read (w : Fin n → Bool) := readWord cut (bridge (pairs n) cut) (paint w)
  have injective : Function.Injective read := by
    intro x y equal
    exact (painted_splice x y).mp ((merge_iff_signature cut (painted_model x) (painted_model y)).mpr
      (list_signature_eq.mpr equal))
  have count := Nat.card_le_card_of_injective read injective
  rw [word_card,Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at count
  have upper := AffineRelativeBasis.select_length (background (pairs n) cut) (pairs n)
  have nRows : (pairs n).length = n := List.length_ofFn
  exact Nat.le_antisymm (upper.trans_eq nRows) ((Nat.pow_le_pow_iff_right (by decide)).mp count)

theorem pairs_unit_rectangles {K : Type} [Finite K] (n : Nat) (left right : K → CNF Nat → Prop)
    (correct : ∀ a b : BoardModel (pairs n),
      Satisfiable (unitQuery (pairs n) (evenNames n) a.val b.val) ↔
        ∃ k, left k (leftUnits (pairs n) (evenNames n) a.val) ∧
          right k (rightUnits (pairs n) (evenNames n) b.val)) :
    2^n ≤ Nat.card K := by
  rw [← pairs_rank n]
  exact unit_rectangles_minimum (evenNames n) ⟨paint (fun _ => false),painted_model _⟩ left right correct

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

theorem unit_controls :
    let x : Fin 3 → Bool := fun i => i.val = 1
    let y : Fin 3 → Bool := fun i => i.val ≠ 2
    let run := Cofactor.AffineHorn.JointParity.solve
    run (unitQuery (pairs 3) (evenNames 3) (paint x) (paint x)) = some true ∧
      run (unitQuery (pairs 3) (evenNames 3) (paint x) (paint y)) = some false := by
  decide +kernel

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Separator.RankControls
