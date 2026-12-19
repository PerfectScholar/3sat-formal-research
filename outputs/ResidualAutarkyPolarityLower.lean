import ResidualPolarityChange
import AutarkyPadding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends

/-! Padding that defeats every bounded deviation from one uniform polarity. -/
namespace CanonicalResidual.AutarkyProfile

open Cslib.Logic.PL ScopePadding AutarkyWidth
open SignedPropagationSubstitution (signedValue)

def parityMask (v : Nat) : Bool := decide (v % 2 = 0)

def parityImage (n : Nat) (f : CNF Nat) : CNF Nat :=
  PolarityChange.formula parityMask (autarkyPad (2*n) f)

theorem parity_tests (n : Nat) (f : CNF Nat) (v : Nat)
    (used : v ∈ (parityImage n f).vars) (b : Bool) :
    ∃ p q : Fin n → Nat,
      (∀ i, [(v,b),(p i,b),(q i,b)] ∈ parityImage n f) ∧
      (∀ ⦃i j⦄, i ≠ j → Disjoint ({p i,q i} : Finset Nat) {p j,q j}) := by
  let phase := signedValue b (parityMask v)
  let start := if phase then 2*n else 0
  let delta := if b then 0 else 1
  let index (i : Fin n) := start + 2*i.val + delta
  let offset := if v = 0 ∨ 4*(2*n) < v then 0 else 4*(2*n)
  let p (i : Fin n) := offset + index i + 1
  let q (i : Fin n) := offset + (2*(2*n) + index i) + 1
  have vars : v ∈ (autarkyPad (2*n) f).vars := by
    simpa only [parityImage,PolarityChange.vars_formula] using used
  have bounds (i : Fin n) : index i < 2*(2*n) ∧ decide (2*n ≤ index i) = phase := by
    have hi := i.isLt
    cases hp : phase <;> cases b <;> simp [index,start,delta,hp] <;> omega
  have offsetEven : offset % 2 = 0 := by dsimp [offset]; split <;> omega
  have startEven : start % 2 = 0 := by dsimp [start]; split <;> omega
  refine ⟨p,q,?_,?_⟩
  · intro i
    have test : [(v,decide (2*n ≤ index i)),(p i,true),(q i,true)] ∈ autarkyPad (2*n) f :=
      autarkyPad_test_row (2*n) f vars (bounds i).1
    have root : signedValue (decide (2*n ≤ index i)) (parityMask v) = b := by
      rw [(bounds i).2]
      cases h : parityMask v <;> simp [phase,signedValue,h]
    have pbit : signedValue true (parityMask (p i)) = b := by
      cases b <;> simp [signedValue,parityMask,p,index,delta] <;> omega
    have qbit : signedValue true (parityMask (q i)) = b := by
      cases b <;> simp [signedValue,parityMask,q,index,delta] <;> omega
    have mapped := List.mem_map_of_mem (f := PolarityChange.row parityMask) test
    simpa only [parityImage,PolarityChange.formula,PolarityChange.row,List.map_cons,List.map_nil,
      PolarityChange.lit,root,pbit,qbit] using mapped
  · intro i j different
    apply Finset.disjoint_left.mpr
    intro w wi wj
    have hi := (bounds i).1
    have hj := (bounds j).1
    have distinct : i.val ≠ j.val := fun same => different (Fin.ext same)
    simp only [Finset.mem_insert,Finset.mem_singleton] at wi wj
    rcases wi with wi | wi <;> rcases wj with wj | wj <;>
      dsimp [p,q,index] at wi wj hi hj <;> omega

/-- Each sign occurs on at least n selected names of any nonempty autarky. -/
theorem parity_sign_lower (n : Nat) (positive : 0 < n) (f : CNF Nat)
    {a : Finset Nat} {value : Nat → Bool} (inside : a ⊆ (parityImage n f).vars.toFinset)
    (selected : a.Nonempty) (safe : Autarky (parityImage n f) a value) (b : Bool) :
    n ≤ (a.filter fun v => value v = b).card := by
  have opposite : ∃ v ∈ a, value v = !b := by
    obtain ⟨w,hw⟩ := selected
    obtain ⟨p,q,rows,_⟩ := parity_tests n f w (List.mem_toFinset.mp (inside hw)) (!b)
    let i : Fin n := ⟨0,positive⟩
    obtain ⟨l,hl,marked,hit⟩ := safe _ (rows i) ⟨(w,!b),by simp,hw⟩
    have sign : l.2 = !b := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
      rcases hl with rfl | rfl | rfl <;> rfl
    exact ⟨l.1,marked,hit.trans sign⟩
  obtain ⟨v,hv,bit⟩ := opposite
  obtain ⟨p,q,rows,disjoint⟩ := parity_tests n f v (List.mem_toFinset.mp (inside hv)) b
  have partners (i : Fin n) : ∃ w ∈ a.filter (fun u => value u = b),
      w ∈ ({p i,q i} : Finset Nat) := by
    obtain ⟨l,hl,marked,hit⟩ := safe _ (rows i) ⟨(v,b),by simp,hv⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl | rfl
    · rw [bit] at hit
      cases b <;> contradiction
    · exact ⟨p i,Finset.mem_filter.mpr ⟨marked,hit⟩,by simp⟩
    · exact ⟨q i,Finset.mem_filter.mpr ⟨marked,hit⟩,by simp⟩
  choose partner member inPair using partners
  let index (i : Fin n) : ↑(a.filter fun v => value v = b) := ⟨partner i,member i⟩
  have unique : Function.Injective index := by
    intro i j eq
    by_contra different
    have same : partner i = partner j := congrArg Subtype.val eq
    exact Finset.disjoint_left.mp (disjoint different) (inPair i) (by simpa [same] using inPair j)
  simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective index unique

theorem parity_image_sat (n : Nat) (f : CNF Nat) : (parityImage n f).Satisfiable ↔ f.Satisfiable :=
  (PolarityChange.formula_sat ..).trans (autarkyPad_sat ..)

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

theorem parity_mask_poly : ComputableInPolyTime parityMask encNat encBool := by
  have read := bool_not.comp (binary_testBit (id' (encIn := encNat)) (const 0))
  apply read.of_enc_eq
  intro v
  rcases Nat.mod_two_eq_zero_or_one v with h | h <;> simp [parityMask,Nat.testBit_zero,h]

theorem parity_image_poly :
    ComputableInPolyTime (fun p : Nat × CNF Nat => parityImage p.1 p.2)
      (encPair encUnary encCNF) encCNF := by
  have padded := autarkyPad_poly.comp
    ((unary_mul' (const 2) (fst encUnary encCNF)).prod (snd encUnary encCNF))
  have moved := PolarityChange.formula_poly (encP := encBool)
    (mask := fun _ v => parityMask v) (parity_mask_poly.comp (snd encBool encNat))
  exact moved.comp ((const false).prod padded)

end CanonicalResidual.AutarkyProfile

#print axioms CanonicalResidual.AutarkyProfile.parity_sign_lower
#print axioms CanonicalResidual.AutarkyProfile.parity_image_poly
