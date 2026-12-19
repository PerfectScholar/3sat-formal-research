import AffineConditionalSyndromeRePairNative
import AffineConditionalSyndromeOccurrenceExample

namespace BooleanWitnessAlgebra.Conditional.Syndrome.RePair

open Cslib Cslib.BitString Cslib.Logic.PL Cslib.Complexity

theorem discovers_repair :
    probeCap 1 Occurrence.doubled = some true ∧
      probeCap 1 Occurrence.signedPair = some true := by
  decide +kernel

theorem negative_answer : probeCap 1 [[(0,true)],[(0,false)]] = some false := by
  decide +kernel

def tetra : CNF Nat :=
  [[(0,true),(1,true),(2,true)], [(0,true),(1,true),(3,true)],
   [(0,true),(2,true),(3,true)], [(1,true),(2,true),(3,true)]]

theorem tetra_satisfiable : tetra ∈ ThreeSAT := by
  change (∀ c ∈ tetra, c.length ≤ 3) ∧ tetra.Satisfiable
  exact ⟨by simp [tetra],⟨fun _ => true, by decide +kernel⟩⟩

theorem tetra_four_left : (close (staged tetra)).2.length = 4 := by
  decide +kernel

theorem tetra_no_dense_pair :
    ∀ ij : Indices, ij.1 < ij.2 → ij.2 < (close (staged tetra)).2.length →
      DensePair.dense (close (staged tetra)).1.length (factors (close (staged tetra)) ij) = false :=
  (findPair_none _).mp (close_saturated _)

theorem tetra_still_overflows : probeCap 6 tetra = none := by
  decide +kernel

def pairSumCount (m : Nat) (p : DensePair.Pair) : Nat :=
  ((combine m p.1 p.2).eraseDupsBy (fun a b => decide (a = b))).length

def PairSums (m : Nat) (p : DensePair.Pair) : Set (Word m) :=
  {z | ∃ a ∈ p.1, ∃ b ∈ p.2, ofList m a + ofList m b = z}

theorem affine_pair_count {m : Nat} (p : DensePair.Pair) (offset : Word m)
    (H : Submodule Bool (Word m)) (same : ∀ z, z ∈ PairSums m p ↔ z + offset ∈ H) :
    pairSumCount m p = 2 ^ Module.finrank Bool H := by
  classical
  let words := (combine m p.1 p.2).eraseDupsBy (fun a b => decide (a = b))
  have represented (x : Bits) : x ∈ words ↔
      ∃ b ∈ p.2, ∃ a ∈ p.1, listXor m [a,b] = x := by
    simp only [words, combine, List.mem_eraseDupsBy_eq, List.mem_flatMap, List.mem_map]
  have width (x : Bits) (hx : x ∈ words) : x.length = m := by
    obtain ⟨b,_,a,_,rfl⟩ := (represented x).mp hx
    exact length_listXor ..
  let move : ↥words.toFinset → H := fun x =>
    ⟨ofList m x.val + offset, (same _).mp (by
      obtain ⟨b,hb,a,ha,eq⟩ := (represented x.val).mp (List.mem_toFinset.mp x.property)
      exact ⟨a,ha,b,hb,(ofList_listXor_pair m a b).symm.trans (congrArg (ofList m) eq)⟩)⟩
  have one : Function.Injective move := by
    intro x y eq
    have h : ofList m x.val = ofList m y.val := add_right_cancel (congrArg Subtype.val eq)
    apply Subtype.ext
    rw [← ofFn_ofList (width x.val (List.mem_toFinset.mp x.property)),
      ← ofFn_ofList (width y.val (List.mem_toFinset.mp y.property)), h]
  have all : Function.Surjective move := by
    intro t
    have double : offset + offset = 0 := by
      funext i
      change offset i + offset i = (0 : Bool)
      cases offset i <;> rfl
    have restore : (t.val + offset) + offset = t.val := by rw [add_assoc,double,add_zero]
    have source : t.val + offset ∈ PairSums m p := by
      apply (same _).mpr
      rw [restore]
      exact t.property
    obtain ⟨a,ha,b,hb,eq⟩ := source
    let x := listXor m [a,b]
    have listed : x ∈ words := (represented x).mpr ⟨b,hb,a,ha,rfl⟩
    refine ⟨⟨x,List.mem_toFinset.mpr listed⟩,?_⟩
    apply Subtype.ext
    change ofList m (listXor m [a,b]) + offset = t.val
    rw [ofList_listXor_pair, eq, restore]
  have size : Nat.card ↥words.toFinset = words.length := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    exact List.toFinset_card_of_nodup (List.nodup_eraseDupsBy_eq _)
  calc
    pairSumCount m p = Nat.card ↥words.toFinset := size.symm
    _ = Nat.card H := Nat.card_congr (Equiv.ofBijective move ⟨one,all⟩)
    _ = 2 ^ Module.finrank Bool H := natCard_submodule_bool H

set_option maxRecDepth 4000 in
theorem tetra_pair_counts :
    let q := close (staged tetra)
    (candidates q.2.length).all (fun ij => if ij.1 < ij.2 then
      pairSumCount q.1.length (factors q ij) == 49 else true) = true := by
  decide +kernel

theorem tetra_pairs_nonaffine :
    let q := close (staged tetra)
    ∀ ij : Indices, ij.1 < ij.2 → ij.2 < q.2.length →
      ¬ ∃ (offset : Word q.1.length) (H : Submodule Bool (Word q.1.length)),
        ∀ z, z ∈ PairSums q.1.length (factors q ij) ↔ z + offset ∈ H := by
  dsimp only
  let q := close (staged tetra)
  intro ij ordered inside
  rintro ⟨offset,H,exactly⟩
  have found := List.all_eq_true.mp tetra_pair_counts ij
    (candidate_iff.mpr ⟨ordered.trans inside,inside⟩)
  have count : pairSumCount q.1.length (factors q ij) = 49 := by
    simpa only [ite_eq_left ordered, beq_iff_eq] using found
  have power := affine_pair_count (factors q ij) offset H exactly
  rw [count] at power
  by_cases small : Module.finrank Bool H ≤ 5
  · have bound := Nat.pow_le_pow_right (by decide : 0 < 2) small
    rw [← power] at bound
    norm_num at bound
  · have large : 6 ≤ Module.finrank Bool H := by omega
    have bound := Nat.pow_le_pow_right (by decide : 0 < 2) large
    rw [← power] at bound
    norm_num at bound

end BooleanWitnessAlgebra.Conditional.Syndrome.RePair
