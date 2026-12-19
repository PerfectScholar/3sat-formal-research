import ResidualColourNeighbourhoodBoundaryNAEAffineGuideRankSearch
import Mathlib.Data.Fintype.Pi

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.RankSearch

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.AffineClauseLearning (pin pin_exact)

set_option maxRecDepth 21500
set_option maxHeartbeats 5800000

def leftName (i : Nat) : Nat := 2*i+1
def rightName (i : Nat) : Nat := 2*i+2

def triple (i : Nat) : Row := [(leftName i,true),(rightName i,true),(0,true)]
def tie (i : Nat) : Row := [(leftName i,true),(rightName i,false)]

def linked (n : Nat) : Formula := (List.range n).flatMap (fun i => [triple i,tie i])

def liftBits (bits : Nat → Bool) (x : Nat) : Bool := if x = 0 then false else bits ((x-1)/2)

theorem lift_left (bits : Nat → Bool) (i : Nat) : liftBits bits (leftName i) = bits i := by
  have live : leftName i ≠ 0 := by unfold leftName; omega
  have index : (leftName i-1)/2 = i := by unfold leftName; omega
  simp [liftBits,live,index]

theorem lift_right (bits : Nat → Bool) (i : Nat) : liftBits bits (rightName i) = bits i := by
  have live : rightName i ≠ 0 := by unfold rightName; omega
  have index : (rightName i-1)/2 = i := by unfold rightName; omega
  simp [liftBits,live,index]

private theorem triple_live {n i : Nat} (hi : i < n) : triple i ∈ linked n :=
  List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,by simp⟩

private theorem tie_live {n i : Nat} (hi : i < n) : tie i ∈ linked n :=
  List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,by simp⟩

private theorem binary_same (a : Assignment) (i : Nat) :
    Mix a (tie i) ↔ a (leftName i) = a (rightName i) := by
  cases l : a (leftName i) <;> cases r : a (rightName i) <;>
    simp [tie,Mix,Clause.eval_cons,Clause.eval_nil,Literal.eval,l,r]

private theorem triple_even (a : Assignment) (i : Nat) :
    (rowEquation (triple i)).Holds a ↔ a (leftName i) + a (rightName i) + a 0 = false := by
  unfold triple
  rw [ternary_chart]
  rfl

theorem linked_chart (n : Nat) (bits : Nat → Bool) : (chart (linked n)).Holds (liftBits bits) := by
  intro e used
  obtain ⟨r,raw,rfl⟩ := List.mem_map.mp used
  obtain ⟨i,_,listed⟩ := List.mem_flatMap.mp raw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl
  · apply (triple_even ..).mpr
    rw [lift_left,lift_right]
    cases bits i <;> simp [liftBits,Bool.add_eq_xor]
  · exact (binary_chart ..).mpr ((binary_same ..).mpr ((lift_left ..).trans (lift_right ..).symm))

theorem linked_short (n : Nat) : ∀ r ∈ linked n, r.length ≤ 3 := by
  intro r used
  obtain ⟨i,_,listed⟩ := List.mem_flatMap.mp used
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl <;> simp [triple,tie]

theorem linked_root_neighbour {n x : Nat} (live : x ∈ (linked n).vars) :
    ∃ r ∈ linked n, (0,true) ∈ r ∧ x ∈ r.map Prod.fst := by
  obtain ⟨r,used,sign,atRow⟩ := CNF.mem_vars.mp live
  obtain ⟨i,index,listed⟩ := List.mem_flatMap.mp used
  have here := List.mem_map_of_mem (f := Prod.fst) atRow
  have hi := List.mem_range.mp index
  refine ⟨triple i,triple_live hi,by simp [triple],?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl | rfl
  · exact here
  · simp only [tie,triple,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at here ⊢
    exact here.elim Or.inl (fun right => .inr (.inl right))

private theorem block_model {n i : Nat} {a : Assignment} (hi : i < n)
    (base : (chart (linked n)).Holds a) (yes : (linked n).evalNAE a = true) :
    a (leftName i) = true := by
  have even := (triple_even a i).mp (base _ (List.mem_map_of_mem (triple_live hi)))
  have equal := (binary_same a i).mp ((binary_chart ..).mp
    (base _ (List.mem_map_of_mem (tie_live hi))))
  have mixed := (models_iff ..).mp yes _ (triple_live hi)
  cases x : a (leftName i) <;> cases y : a (rightName i) <;> cases z : a 0 <;>
    simp_all [triple,Mix,Clause.eval_cons,Clause.eval_nil,Literal.eval,Bool.add_eq_xor]

def pins (n : Nat) : System := (List.range n).map (fun i => pin (leftName i,true))

theorem linked_upper (n : Nat) : Covers (pins n ++ chart (linked n)) (linked n) := by
  refine ⟨⟨liftBits (fun _ => true),(append_holds ..).mpr ⟨?_,linked_chart n _⟩⟩,?_⟩
  · intro d used
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp used
    apply (pin_exact ..).mpr
    change liftBits (fun _ => true) (leftName i) = true
    exact lift_left (fun _ => true) i
  · intro a model
    obtain ⟨seed,base⟩ := (append_holds ..).mp model
    apply (models_iff ..).mpr
    intro r used
    obtain ⟨i,index,listed⟩ := List.mem_flatMap.mp used
    have hi := List.mem_range.mp index
    simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
    rcases listed with rfl | rfl
    · have first : a (leftName i) = true :=
        (pin_exact ..).mp (seed _ (List.mem_map_of_mem index))
      have equal := (binary_same a i).mp ((binary_chart ..).mp
        (base _ (List.mem_map_of_mem (tie_live hi))))
      have right : a (rightName i) = true := equal.symm.trans first
      have even := (triple_even ..).mp (base _ (List.mem_map_of_mem (triple_live hi)))
      have zero : a 0 = false := by simpa [first,right,Bool.add_eq_xor] using even
      simp [triple,Mix,Clause.eval_cons,Clause.eval_nil,Literal.eval,first,right,zero]
    · exact (binary_chart ..).mp (base _ (List.mem_map_of_mem (tie_live hi)))

private def realize {n : Nat} (bits : Fin n → Bool) : Assignment :=
  liftBits (fun i => if h : i < n then bits ⟨i,h⟩ else false)

private theorem realize_left {n : Nat} (bits : Fin n → Bool) (i : Fin n) :
    realize bits (leftName i) = bits i := by
  rw [realize,lift_left,dite_eq_left i.isLt]

/-- The raw formula is connected through name zero. Its parity chart leaves
    one independent Boolean choice per block, so each needs one extra equation. -/
theorem linked_lower {n : Nat} {es : System} (cover : Covers (es ++ chart (linked n)) (linked n)) :
    n ≤ es.length := by
  classical
  obtain ⟨⟨g,valid⟩,all⟩ := cover
  obtain ⟨extraG,baseG⟩ := (append_holds ..).mp valid
  let signature (bits : Fin n → Bool) (j : Fin es.length) : Bool := phase (es[j.val]'j.isLt) (realize bits)
  have injective : Function.Injective signature := by
    intro f h same
    funext i
    let z := g + realize f + realize h
    have baseZ : (chart (linked n)).Holds z :=
      (isPolymorphism_parity_iff.mp (chart (linked n)).isPolymorphism_parity)
        _ baseG _ (linked_chart n _) _ (linked_chart n _)
    have extraZ : es.Holds z := by
      intro e used
      obtain ⟨j,bound,atJ⟩ := List.mem_iff_getElem.mp used
      have phases : phase e (realize f) = phase e (realize h) := by
        have hit := congrFun same (⟨j,bound⟩ : Fin es.length)
        change phase (es[j]'bound) (realize f) = phase (es[j]'bound) (realize h) at hit
        simpa only [atJ] using hit
      apply (phase_exact ..).mp
      exact (phase_cancel (a := g) phases).trans ((phase_exact ..).mpr (extraG e used))
    have gOne := block_model i.isLt baseG (all g valid)
    have zOne := block_model i.isLt baseZ (all z ((append_holds ..).mpr ⟨extraZ,baseZ⟩))
    change g (leftName i) + realize f (leftName i) + realize h (leftName i) = true at zOne
    rw [gOne,realize_left,realize_left] at zOne
    cases b : f i <;> cases c : h i <;> simp_all [Bool.add_eq_xor]
  have cardinal := Fintype.card_le_of_injective signature injective
  have count : 2^n ≤ 2^es.length := by simpa [Fintype.card_fun] using cardinal
  by_contra! smaller
  exact (Nat.not_le_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) smaller)) count

theorem linked_budget_exact (n k : Nat) : accepts k (linked n) = true ↔ n ≤ k := by
  rw [accepts_exact k (linked n) (linked_short n)]
  constructor
  · rintro ⟨es,small,cover⟩
    exact (linked_lower cover).trans small
  · intro enough
    exact ⟨pins n,by simpa [pins] using enough,linked_upper n⟩

#print axioms linked_root_neighbour
#print axioms linked_upper
#print axioms linked_lower
#print axioms linked_budget_exact

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.RankSearch
