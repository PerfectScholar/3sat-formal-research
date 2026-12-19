import ResidualProjectedAffineHallCore
import Mathlib.Data.Fintype.Powerset

/-! Minimum padding measures the maximum Hall deficiency of arbitrary clause groups. -/
namespace CanonicalResidual.CNFPinHall.AffineHallCore.Deficiency

open Cslib.Logic.PL Finset
open CanonicalResidual.SemanticSupport

set_option maxHeartbeats 3500000

abbrev Color := ChoiceMatching.Choice

def real : Nat ↪ Color := ⟨fun v => (0,v,false),fun _ _ h => congrArg (fun c : Color => c.2.1) h⟩

def dummy : Nat ↪ Color := ⟨fun j => (j + 1,0,false),fun _ _ h => Nat.add_right_cancel (congrArg Prod.fst h)⟩

theorem real_apply (v : Nat) : real v = (0,v,false) := rfl

theorem real_ne_dummy (v j : Nat) : real v ≠ dummy j := by
  intro h
  have first := congrArg Prod.fst h
  change 0 = j + 1 at first
  omega

def pool (k : Nat) : List Color := (List.range k).map dummy

def padded (p : (CNF Nat × Option Nat) × Nat) : ChoiceMatching.Lists :=
  let common := pool p.2
  (matchRows p.1).map (fun row => row ++ common)

def test (p : (CNF Nat × Option Nat) × Nat) : Bool := ChoiceMatching.decideMatch (padded p)

def allowed (f : CNF Nat) (blocked : Option Nat) (s : Finset (Index f)) : Finset Nat :=
  (neighbors f s).filter (fun v => some v ≠ blocked)

def offers (f : CNF Nat) (blocked : Option Nat) (k : Nat) (i : Index f) : Finset Color :=
  (((names f[i.val]).toFinset).filter (fun v => some v ≠ blocked)).map real ∪ (Finset.range k).map dummy

def paletteOn (f : CNF Nat) (blocked : Option Nat) (k : Nat) (s : Finset (Index f)) : Finset Color :=
  (allowed f blocked s).map real ∪ (Finset.range k).map dummy

theorem mem_offers {f : CNF Nat} {blocked : Option Nat} {k : Nat} {i : Index f} {a : Color} :
    a ∈ offers f blocked k i ↔
      (∃ v ∈ names f[i.val], some v ≠ blocked ∧ real v = a) ∨ (∃ j < k,dummy j = a) := by
  simp only [offers,Finset.mem_union,Finset.mem_map,Finset.mem_filter,List.mem_toFinset,Finset.mem_range]
  exact or_congr (exists_congr (fun _ => and_assoc)) Iff.rfl

theorem allowed_plain (f : CNF Nat) (s : Finset (Index f)) : allowed f none s = neighbors f s := by
  ext v
  simp [allowed]

theorem allowed_omit (f : CNF Nat) (v : Nat) (s : Finset (Index f)) :
    allowed f (some v) s = (neighbors f s).erase v := by
  ext w
  simp [allowed,and_comm]

private theorem union_offers {f : CNF Nat} {blocked : Option Nat} {k : Nat}
    {s : Finset (Index f)} (live : s.Nonempty) :
    s.biUnion (offers f blocked k) = paletteOn f blocked k s := by
  ext a
  simp only [Finset.mem_biUnion,mem_offers,paletteOn,Finset.mem_union,Finset.mem_map,allowed,
    Finset.mem_filter,neighbors,List.mem_toFinset,Finset.mem_range]
  constructor
  · rintro ⟨i,hi,hit⟩
    rcases hit with ⟨v,hv,avoid,rfl⟩ | ⟨j,hj,rfl⟩
    · exact Or.inl ⟨v,⟨⟨i,hi,hv⟩,avoid⟩,rfl⟩
    · exact Or.inr ⟨j,hj,rfl⟩
  · intro hit
    rcases hit with ⟨v,⟨⟨i,hi,hv⟩,avoid⟩,rfl⟩ | ⟨j,hj,rfl⟩
    · exact ⟨i,hi,Or.inl ⟨v,hv,avoid,rfl⟩⟩
    · obtain ⟨i,hi⟩ := live
      exact ⟨i,hi,Or.inr ⟨j,hj,rfl⟩⟩

theorem palette_card (f : CNF Nat) (blocked : Option Nat) (k : Nat) (s : Finset (Index f)) :
    (paletteOn f blocked k s).card = (allowed f blocked s).card + k := by
  have distinct : Disjoint ((allowed f blocked s).map real) ((Finset.range k).map dummy) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨j,_,eq⟩ := Finset.mem_map.mp hb
    exact real_ne_dummy v j eq.symm
  simp [paletteOn,Finset.card_union_of_disjoint distinct]

def PaddedMatching (f : CNF Nat) (blocked : Option Nat) (k : Nat) : Prop :=
  ∃ pick : Index f → Color, Function.Injective pick ∧ ∀ i, pick i ∈ offers f blocked k i

theorem test_exact (f : CNF Nat) (blocked : Option Nat) (k : Nat) :
    test ((f,blocked),k) = true ↔ PaddedMatching f blocked k := by
  rw [test,ChoiceMatching.decideMatch_exact]
  let move : Index f ≃ Fin (padded ((f,blocked),k)).length := finCongr (by simp [padded,matchRows])
  have atIndex (i : Index f) : (padded ((f,blocked),k))[(move i).val] = choices f[i.val] blocked ++ pool k := by
    simp only [padded,matchRows,List.getElem_map]
    rfl
  have eligible (i : Index f) (c : Color) :
      c ∈ (padded ((f,blocked),k))[(move i).val] ↔ c ∈ offers f blocked k i := by
    rw [atIndex,mem_offers]
    simp [choices,pool,real_apply,and_assoc]
  constructor
  · rintro ⟨pick,inj,used⟩
    exact ⟨pick ∘ move,inj.comp move.injective,fun i => (eligible i _).mp (used (move i))⟩
  · rintro ⟨pick,inj,used⟩
    refine ⟨pick ∘ move.symm,inj.comp move.symm.injective,?_⟩
    intro i
    obtain ⟨j,rfl⟩ := move.surjective i
    simpa only [Function.comp_apply,move.symm_apply_apply] using (eligible j _).mpr (used j)

theorem test_hall (f : CNF Nat) (blocked : Option Nat) (k : Nat) :
    test ((f,blocked),k) = true ↔ ∀ s, s.card ≤ (allowed f blocked s).card + k := by
  rw [test_exact,PaddedMatching,← Finset.all_card_le_biUnion_card_iff_exists_injective (offers f blocked k)]
  have emptyOr (s : Finset (Index f)) :
      s.card ≤ (s.biUnion (offers f blocked k)).card ↔ s.card ≤ (allowed f blocked s).card + k := by
    by_cases live : s.Nonempty
    · rw [union_offers live,palette_card]
    · simp [Finset.not_nonempty_iff_eq_empty.mp live]
  exact forall_congr' emptyOr

def deficiency (f : CNF Nat) (blocked : Option Nat) : Nat :=
  (Finset.univ : Finset (Finset (Index f))).sup (fun s => s.card - (allowed f blocked s).card)

theorem test_iff_deficiency (f : CNF Nat) (blocked : Option Nat) (k : Nat) :
    test ((f,blocked),k) = true ↔ deficiency f blocked ≤ k := by
  rw [test_hall,deficiency,Finset.sup_le_iff]
  simp only [Finset.mem_univ,true_implies,Nat.sub_le_iff_le_add,Nat.add_comm]

theorem deficiency_le_length (f : CNF Nat) (blocked : Option Nat) : deficiency f blocked ≤ f.length := by
  rw [deficiency,Finset.sup_le_iff]
  intro s _
  exact (Nat.sub_le ..).trans (by simpa using (Finset.card_le_univ s))

def leastPadding (p : CNF Nat × Option Nat) : Nat :=
  ((List.range (p.1.length + 1)).find? (fun k => test (p,k))).getD p.1.length

theorem leastPadding_eq (f : CNF Nat) (blocked : Option Nat) : leastPadding (f,blocked) = deficiency f blocked := by
  let n := deficiency f blocked
  let passes (k : Nat) := test ((f,blocked),k)
  have bound : n ≤ f.length := deficiency_le_length f blocked
  have found : passes n = true := (test_iff_deficiency f blocked n).mpr (Nat.le_refl _)
  have below : (List.range n).find? passes = none := List.find?_eq_none.mpr fun k hk ok =>
    (Nat.not_le_of_gt (List.mem_range.mp hk)) ((test_iff_deficiency f blocked k).mp ok)
  have span : f.length + 1 = (n + 1) + (f.length - n) := by omega
  change ((List.range (f.length + 1)).find? passes).getD f.length = n
  rw [span,List.range_add,List.range_succ]
  simp [below,found]

def Saturates (f : CNF Nat) (s : Finset (Index f)) : Prop :=
  (neighbors f s).card + deficiency f none = s.card

theorem exists_saturates (f : CNF Nat) : ∃ s, Saturates f s := by
  by_cases zero : deficiency f none = 0
  · exact ⟨∅,by simp [Saturates,neighbors,zero]⟩
  · obtain ⟨s,_,top⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Finset (Index f)))
      ⟨∅,Finset.mem_univ _⟩ (fun s => s.card - (allowed f none s).card)
    refine ⟨s,?_⟩
    change deficiency f none = _ at top
    rw [allowed_plain] at top
    unfold Saturates
    omega

#print axioms test_iff_deficiency
#print axioms leastPadding_eq
#print axioms exists_saturates

end CanonicalResidual.CNFPinHall.AffineHallCore.Deficiency
