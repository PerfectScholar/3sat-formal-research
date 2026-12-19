import ResidualMonotonePhaseCover

/-! Every side table has at most two allowed singleton choices, including at
phases that do not extend any joint singleton assignment. -/
namespace CanonicalResidual.WideAuxiliary.JointBoundary

open Cslib.Logic.PL
open CriticalCore (outer)

variable {I : Type}

theorem positive_row_mentions_aux {f : CNF Nat} {aux : Finset Nat} {blocks : I → Finset Nat}
    (positive : ExteriorPositive f aux) (exact : RepresentsAll f aux blocks (fun _ => true))
    (large : ∀ i, 4 ≤ (blocks i).card) {r : Clause Nat} (seen : r ∈ f) (width : r.length ≤ 3) :
    ∃ l ∈ r, l.1 ∈ aux := by
  classical
  by_contra! none
  let names := (r.map Prod.fst).toFinset
  let a (v : Nat) := decide (v ∉ names)
  have few : names.card ≤ r.length := by
    simpa only [List.length_map] using List.toFinset_card_le (r.map Prod.fst)
  have yes : Holds blocks (fun _ => true) a := by
    intro i
    obtain ⟨v,inBlock,fresh⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := names) (t := blocks i) (by have enough := large i; omega)
    exact ⟨v,inBlock,by simp [a,fresh]⟩
  obtain ⟨b,same,model⟩ := (exact a).mpr yes
  obtain ⟨l,here,on⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model r seen)
  have outside := none l here
  have pos := positive r seen l here outside
  have named : l.1 ∈ names := List.mem_toFinset.mpr (List.mem_map_of_mem here)
  simp [same _ outside,a,named,pos] at on

theorem sideChoices_card_le_two {f : CNF Nat} {aux : Finset Nat} {blocks : I → Finset Nat}
    (positive : ExteriorPositive f aux) (exact : RepresentsAll f aux blocks (fun _ => true))
    (large : ∀ i, 4 ≤ (blocks i).card) (width : ∀ r ∈ f, r.length ≤ 3)
    (apart : Pairwise fun i j => Disjoint (blocks i) (blocks j)) (q : Phase aux) (i : I) :
    (sideChoices f aux (blocks i) q).card ≤ 2 := by
  have nonempty (j : I) : (blocks j).Nonempty := Finset.card_pos.mp (by have n := large j; omega)
  have disjoint := boundary_disjoint_aux exact nonempty apart i
  obtain ⟨r,inPart,_,covers⟩ := local_refuting_row positive exact q i
  have inF := (List.mem_filter.mp inPart).1
  obtain ⟨l,inRow,hidden⟩ := positive_row_mentions_aux positive exact large inF (width r inF)
  have smaller : (outer aux r).length < r.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨l,inRow,by simp [hidden]⟩
  have short : (outer aux r).length ≤ 2 := by have high := width r inF; omega
  let image := (sideChoices f aux (blocks i) q).image (fun v => (v,true))
  have contained : image ⊆ (outer aux r).toFinset := by
    intro entry inImage
    obtain ⟨v,allowed,rfl⟩ := Finset.mem_image.mp inImage
    have inBlock := (Finset.mem_filter.mp allowed).1
    have outside : v ∉ aux := fun inAux => Finset.disjoint_left.mp disjoint inBlock inAux
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨covers v allowed,decide_eq_true outside⟩)
  have count : image.card = (sideChoices f aux (blocks i) q).card :=
    Finset.card_image_of_injective _ (fun _ _ eq => congrArg Prod.fst eq)
  rw [← count]
  exact (Finset.card_le_card contained).trans ((List.toFinset_card_le _).trans short)

end CanonicalResidual.WideAuxiliary.JointBoundary

#print axioms CanonicalResidual.WideAuxiliary.JointBoundary.sideChoices_card_le_two
