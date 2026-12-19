import ResidualAffinePrivateBranchBanks
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card

/-! Exact one-bit projection can require a quadratic number of affine denials
when the result is required to be a flat union of affine systems. -/
namespace CanonicalResidual.AffinePrivateDenialPair.BranchBanks.Lower

open Cslib.Logic.PL Cslib.Complexity
open AffineDenialHullFeedback (Denials)
open PhaseJoin
open PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors

set_option maxHeartbeats 4200000

def slot {n : Nat} (side : Bool) (i : Fin n) : Nat :=
  2 * i.val + (if side then 2 else 1)

private theorem slot_pos {n : Nat} (side : Bool) (i : Fin n) : slot side i ≠ 0 := by
  cases side <;> unfold slot <;> simp

@[local simp] private theorem same_slot {n : Nat} (s : Bool) (i j : Fin n) :
    slot s i = slot s j ↔ i = j := by
  constructor
  · intro h
    apply Fin.ext
    cases s <;> simp only [slot,Bool.false_eq_true,ite_false,ite_true] at h <;> omega
  · rintro rfl
    rfl

@[local simp] private theorem left_ne_right {n : Nat} (i j : Fin n) :
    slot false i ≠ slot true j := by
  simp only [slot,Bool.false_eq_true,ite_false,ite_true]
  omega

@[local simp] private theorem right_ne_left {n : Nat} (i j : Fin n) :
    slot true i ≠ slot false j := Ne.symm (left_ne_right j i)

def unit (v : Nat) (b : Bool) : AffineEquation Nat := ⟨[v],b⟩

private theorem unit_exact (v : Nat) (b : Bool) (a : Nat → Bool) :
    (unit v b).Holds a ↔ a v = b := by
  simp [unit,AffineEquation.Holds]

def menu {n : Nat} (side : Bool) (i : Fin n) : XORSAT.System :=
  (List.finRange n).map (fun j => unit (slot side j) (Decidable.decide (j = i)))

def oneHot {n : Nat} (side : Bool) (i : Fin n) (a : Nat → Bool) : Prop :=
  ∀ j : Fin n, a (slot side j) = Decidable.decide (j = i)

private theorem menu_exact {n : Nat} (side : Bool) (i : Fin n) (a : Nat → Bool) :
    (menu side i).Holds a ↔ oneHot side i a := by
  simp [menu,oneHot,AffineSystem.Holds,unit_exact]

def guarded {n : Nat} (side : Bool) (i : Fin n) : XORSAT.System :=
  unit 0 side :: menu side i

private theorem guarded_exact {n : Nat} (s b : Bool) (i : Fin n) (a : Nat → Bool) :
    (guarded s i).Holds (Function.update a 0 b) ↔ b = s ∧ oneHot s i a := by
  have away : ∀ e ∈ menu s i, 0 ∉ e.vars := by
    intro e used
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp used
    intro h
    have eq : 0 = slot s j := by simpa only [unit,List.mem_singleton] using h
    exact slot_pos s j eq.symm
  rw [guarded,PairHalf.holds_cons,unit_exact,Function.update_self,system_update away,menu_exact]

def source (n : Nat) : Denials :=
  (List.finRange n).map (guarded false) ++ (List.finRange n).map (guarded true)

theorem source_count (n : Nat) : (source n).length = 2 * n := by
  simp [source,Nat.two_mul]

private theorem branch_exact (n : Nat) (b : Bool) (a : Nat → Bool) :
    blocked (source n) (Function.update a 0 b) ↔ ∃ i : Fin n,oneHot b i a := by
  constructor
  · rintro ⟨d,used,model⟩
    rcases List.mem_append.mp used with left | right
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp left
      obtain ⟨rfl,one⟩ := (guarded_exact false b i a).mp model
      exact ⟨i,one⟩
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp right
      obtain ⟨rfl,one⟩ := (guarded_exact true b i a).mp model
      exact ⟨i,one⟩
  · rintro ⟨i,works⟩
    have used : guarded b i ∈ source n := by
      cases b
      · exact List.mem_append_left _ (List.mem_map_of_mem (by simp))
      · exact List.mem_append_right _ (List.mem_map_of_mem (by simp))
    exact ⟨guarded b i,used,(guarded_exact b b i a).mpr ⟨rfl,works⟩⟩

theorem source_projects (n : Nat) (a : Nat → Bool) :
    rejects (project 0 (source n)) a ↔
      (∃ i : Fin n, oneHot false i a) ∧ (∃ j : Fin n, oneHot true j a) := by
  simp only [project_exact,Bool.forall_bool,branch_exact]

abbrev Positions (n : Nat) := Fin n × Fin n

def index {n : Nat} (s : Bool) (p : Positions n) : Fin n := if s then p.2 else p.1

def pattern {n : Nat} (p : Positions n) : Nat → Bool :=
  fun v => v == slot false p.1 || v == slot true p.2

private theorem pattern_at {n : Nat} (p : Positions n) (s : Bool) (j : Fin n) :
    pattern p (slot s j) = Decidable.decide (j = index s p) := by
  cases s
  · by_cases h : j = p.1 <;> simp [pattern,index,h]
  · by_cases h : j = p.2 <;> simp [pattern,index,h]

private theorem pattern_rejected {n : Nat} (p : Positions n) :
    rejects (project 0 (source n)) (pattern p) := by
  apply (source_projects n (pattern p)).mpr
  exact ⟨⟨p.1,fun i => pattern_at p false i⟩,p.2,fun j => pattern_at p true j⟩

def points (n : Nat) (d : XORSAT.System) : Finset (Positions n) :=
  Finset.univ.filter (fun p => AffineRows.test d (pattern p) = true)

private theorem points_exact {n : Nat} {d : XORSAT.System} {p : Positions n} :
    p ∈ points n d ↔ d.Holds (pattern p) := by
  simp [points,AffineRows.test_exact]

private theorem projection_small {n : Nat} {d : XORSAT.System} (side : Bool)
    (inside : ∀ a, d.Holds a → rejects (project 0 (source n)) a) :
    ((points n d).image (index side)).card ≤ 2 := by
  by_contra! more
  obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ := Finset.two_lt_card.mp more
  obtain ⟨p,hp,pi⟩ := Finset.mem_image.mp hi
  obtain ⟨q,hq,qj⟩ := Finset.mem_image.mp hj
  obtain ⟨r,hr,rk⟩ := Finset.mem_image.mp hk
  let mixed : Nat → Bool := fun v => pattern p v + pattern q v + pattern r v
  have held : d.Holds mixed :=
    AffineWidthTwo.mix3 (points_exact.mp hp) (points_exact.mp hq) (points_exact.mp hr)
  have rejected := (source_projects n mixed).mp (inside mixed held)
  have somewhere : ∃ t : Fin n, oneHot side t mixed := by
    cases side
    · exact rejected.1
    · exact rejected.2
  obtain ⟨t,whereOne⟩ := somewhere
  have atI : mixed (slot side i) = true := by
    (simp [mixed,pattern_at,pi,qj,rk,ij,ik]; rfl)
  have atJ : mixed (slot side j) = true := by
    (simp [mixed,pattern_at,pi,qj,rk,ij.symm,jk]; rfl)
  have it : i = t := of_decide_eq_true ((whereOne i).symm.trans atI)
  have jt : j = t := of_decide_eq_true ((whereOne j).symm.trans atJ)
  exact ij (it.trans jt.symm)

theorem points_bound {n : Nat} {d : XORSAT.System}
    (inside : ∀ a, d.Holds a → rejects (project 0 (source n)) a) :
    (points n d).card ≤ 4 := by
  let s := points n d
  have included : s ⊆ (s.image Prod.fst).product (s.image Prod.snd) := by
    intro p used
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ used,Finset.mem_image_of_mem _ used⟩
  have left : (s.image Prod.fst).card ≤ 2 := projection_small false inside
  have right : (s.image Prod.snd).card ≤ 2 := projection_small true inside
  have size := Nat.mul_le_mul left right
  exact (Finset.card_le_card included).trans (Eq.trans_le (Finset.card_product _ _) size)

theorem flat_quadratic_lower (n : Nat) (out : Denials)
    (correct : ∀ a, blocked out a ↔ rejects (project 0 (source n)) a) :
    n * n ≤ out.length * 4 := by
  classical
  have cover : (Finset.univ : Finset (Positions n)) ⊆ out.toFinset.biUnion (points n) := by
    intro p _
    obtain ⟨d,used,held⟩ := (correct (pattern p)).mpr (pattern_rejected p)
    exact Finset.mem_biUnion.mpr ⟨d,List.mem_toFinset.mpr used,points_exact.mpr held⟩
  have upper (d : XORSAT.System) (used : d ∈ out.toFinset) : (points n d).card ≤ 4 :=
    points_bound (fun a ha => (correct a).mp ⟨d,List.mem_toFinset.mp used,ha⟩)
  have count := (Finset.card_le_card cover).trans ((Finset.card_biUnion_le_card_mul _ _ _ upper).trans
    (Nat.mul_le_mul_right _ (List.toFinset_card_le out)))
  simpa using count

#print axioms source_count
#print axioms source_projects
#print axioms points_bound
#print axioms flat_quadratic_lower

end CanonicalResidual.AffinePrivateDenialPair.BranchBanks.Lower
