import ResidualDenseCoreFixed
import ResidualDenseCoreRelation

/-! Every nonempty autarky on occurring names has growing support. -/
namespace CanonicalResidual.DenseCore

open Cslib.Logic.PL
open SignedAttachments (attach address address_occurs)

private def expanded (s : Finset Nat) : Finset Nat :=
  (s.product (Finset.univ : Finset (Fin 6))).image (fun p => shift (address p.1 p.2))

private theorem expanded_card (s : Finset Nat) : (expanded s).card = s.card * 6 := by
  have nameInjective : Function.Injective (fun p : Nat × Fin 6 => shift (address p.1 p.2)) := by
    intro p q same
    obtain ⟨first,second⟩ := SignedAttachments.address_injective (shift_injective same)
    exact Prod.ext first second
  rw [expanded,Finset.card_image_of_injective _ nameInjective,Finset.product_eq_sprod,
    Finset.card_product,Finset.card_univ,Fintype.card_fin]

private theorem zero_not_expanded (s : Finset Nat) : 0 ∉ expanded s := by
  intro member
  obtain ⟨p,_,eq⟩ := Finset.mem_image.mp member
  exact shift_ne_zero _ eq

private theorem hub_occurs {f : CNF Nat} (roots : HasTwoRoots f) : 0 ∈ (complete f).vars := by
  obtain ⟨u,hu,v,hv,apart⟩ := roots
  let a := address u 0
  let b := address v 0
  have diff : a ≠ b := fun same => apart (SignedAttachments.address_injective same).1
  exact CNF.mem_vars.mpr
    ⟨link a b,link_used (address_occurs hu 0) (address_occurs hv 0) diff,pairSign a b,
      mem_link.mpr ⟨rfl,Or.inl rfl⟩⟩

theorem complete_name_count {f : CNF Nat} (roots : HasTwoRoots f) :
    (complete f).distinctVars.length = 6*f.distinctVars.length+1 := by
  have expose : (complete f).distinctVars.toFinset = insert 0 (expanded f.distinctVars.toFinset) := by
    ext w
    rw [List.mem_toFinset,CNF.mem_distinctVars,Finset.mem_insert]
    constructor
    · intro live
      rcases variable_cases live with same | ⟨u,hu,eq⟩
      · exact Or.inl same
      · obtain ⟨v,hv,i,rfl⟩ := SignedAttachments.vars_address f hu
        exact Or.inr (Finset.mem_image.mpr
          ⟨(v,i),Finset.mem_product.mpr ⟨List.mem_toFinset.mpr hv,Finset.mem_univ _⟩,eq.symm⟩)
    · rintro (rfl | member)
      · exact hub_occurs roots
      · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp member
        exact shift_occurs (address_occurs (List.mem_toFinset.mp (Finset.mem_product.mp hp).1) p.2)
  rw [← List.toFinset_card_of_nodup (CNF.nodup_distinctVars (complete f)),expose,
    Finset.card_insert_of_notMem (zero_not_expanded _),expanded_card,
    List.toFinset_card_of_nodup (CNF.nodup_distinctVars f)]
  omega

private theorem selects_false_without_hub {f : CNF Nat} {s : Finset Nat} {a : Nat → Bool}
    (safe : AutarkyWidth.Autarky (complete f) s a) (noHub : 0 ∉ s)
    {w : Nat} (used : w ∈ (complete f).vars) (selected : w ∈ s) :
    ∃ u ∈ (attach f).vars, shift u ∈ s ∧ a (shift u) = false := by
  rcases variable_cases used with rfl | ⟨u,hu,rfl⟩
  · exact (noHub selected).elim
  by_cases value : a (shift u) = false
  · exact ⟨u,hu,selected,value⟩
  obtain ⟨v,hv,apart,sign⟩ := negative_partner hu
  obtain ⟨⟨x,b⟩,hl,choose,hit⟩ := safe (link u v) (link_used hu hv apart)
    ⟨(shift u,false),mem_link.mpr ⟨sign.symm,Or.inr (Or.inl rfl)⟩,selected⟩
  have bit : a x = false := hit.trans ((mem_link.mp hl).1.trans sign)
  rcases (mem_link.mp hl).2 with rfl | rfl | rfl
  · exact (noHub choose).elim
  · exact (value bit).elim
  · exact ⟨v,hv,choose,bit⟩

theorem support_without_hub {f : CNF Nat} {s : Finset Nat} {a : Nat → Bool}
    (safe : AutarkyWidth.Autarky (complete f) s a) (hub : 0 ∉ s)
    (live : ∃ v ∈ (complete f).vars, v ∈ s) : 6*(f.distinctVars.length-1)+1 ≤ s.card := by
  obtain ⟨w,hw,selected⟩ := live
  obtain ⟨u,hu,chosen,negative⟩ := selects_false_without_hub safe hub hw selected
  obtain ⟨root,rootUsed,i,rfl⟩ := SignedAttachments.vars_address f hu
  let others := f.distinctVars.toFinset.erase root
  have outside : expanded others ⊆ s.erase (shift (address root i)) := by
    intro v member
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp member
    obtain ⟨apart,present⟩ := Finset.mem_erase.mp (Finset.mem_product.mp hp).1
    have hv := address_occurs (List.mem_toFinset.mp present) p.2
    have ne : address root i ≠ address p.1 p.2 :=
      fun h => apart (SignedAttachments.address_injective h).1.symm
    have sign : pairSign (address root i) (address p.1 p.2) = true := by
      simp [pairSign,Ne.symm apart]
    apply Finset.mem_erase.mpr
    refine ⟨fun h => ne (shift_injective h.symm),?_⟩
    obtain ⟨⟨z,b⟩,hl,picked,hit⟩ := safe _ (link_used hu hv ne)
      ⟨(shift (address root i),true),mem_link.mpr ⟨sign.symm,Or.inr (Or.inl rfl)⟩,chosen⟩
    have bit : a z = true := hit.trans ((mem_link.mp hl).1.trans sign)
    rcases (mem_link.mp hl).2 with rfl | rfl | rfl
    · exact (hub picked).elim
    · rw [negative] at bit
      contradiction
    · exact picked
  have count := Finset.card_le_card outside
  rw [expanded_card] at count
  have rootPresent : root ∈ f.distinctVars.toFinset := List.mem_toFinset.mpr rootUsed
  have othersCount : others.card + 1 = f.distinctVars.length := by
    exact (Finset.card_erase_add_one rootPresent).trans
      (List.toFinset_card_of_nodup (CNF.nodup_distinctVars f))
  have chosenCount := Finset.card_erase_add_one chosen
  omega

theorem nonempty_support_lower {f : CNF Nat} (roots : HasTwoRoots f) {s : Finset Nat} {a : Nat → Bool}
    (safe : AutarkyWidth.Autarky (complete f) s a)
    (live : ∃ v ∈ (complete f).vars, v ∈ s) : f.distinctVars.length + 1 ≤ s.card := by
  by_cases hub : 0 ∈ s
  · exact hub_autarky_support safe hub
  have bound := support_without_hub safe hub live
  have inputSize : 2 ≤ f.distinctVars.length := by
    obtain ⟨p,hp,q,hq,apart⟩ := roots
    have two := Finset.one_lt_card.mpr
      ⟨p,List.mem_toFinset.mpr hp,q,List.mem_toFinset.mpr hq,apart⟩
    rw [List.toFinset_card_of_nodup (CNF.nodup_distinctVars f)] at two
    omega
  omega

end CanonicalResidual.DenseCore

#print axioms CanonicalResidual.DenseCore.complete_name_count
#print axioms CanonicalResidual.DenseCore.support_without_hub
#print axioms CanonicalResidual.DenseCore.nonempty_support_lower
