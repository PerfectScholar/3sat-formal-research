import ResidualNAEGridEncoding
import ResidualNAEChainProjection
import Mathlib.Data.Fintype.EquivFin

/-! Compare the two encodings on the same visible names and count auxiliary variables. -/
namespace CanonicalResidual.NAEGrid

open Cslib.Logic.PL
open AuxiliaryProjection (Feasible MixedOn)

private noncomputable def rank {α : Type} [Fintype α] (x : α) : Nat := (Fintype.equivFin α x).val

private theorem rank_inj {α : Type} [Fintype α] : Function.Injective (rank : α → Nat) :=
  fun _ _ equal => (Fintype.equivFin α).injective (Fin.ext equal)

private theorem visible_small {d : Nat} (c : Cell d) : rank c < d^2 := by
  rw [← (counts d).1]
  exact (Fintype.equivFin (Cell d) c).isLt

private theorem visible_complete {d v : Nat} (small : v < d^2) : ∃ c : Cell d, rank c = v := by
  let i : Fin (Fintype.card (Cell d)) := ⟨v,by rwa [(counts d).1]⟩
  exact ⟨(Fintype.equivFin (Cell d)).symm i,by simp [rank,i]⟩

noncomputable def number (d : Nat) : Name d → Nat
  | .inl c => rank c
  | .inr u => d^2 + rank u

private theorem number_inj (d : Nat) : Function.Injective (number d) := by
  intro x y same
  rcases x with c | u <;> rcases y with c' | u'
  · exact congrArg Sum.inl (rank_inj same)
  · have below := visible_small c
    change rank c = d^2 + rank u' at same
    omega
  · have below := visible_small c'
    change d^2 + rank u = rank c' at same
    omega
  · exact congrArg Sum.inr (rank_inj (Nat.add_left_cancel same))

noncomputable def auxNames (d : Nat) : Finset Nat :=
  (Finset.univ : Finset (Aux d)).image (fun u => number d (.inr u))

noncomputable def naturalKey (d : Nat) : Key := encode ((formula d).relabel (number d))

theorem aux_count (d : Nat) : (auxNames d).card = 8*d+4 := by
  unfold auxNames
  rw [Finset.card_image_of_injective _ (fun _ _ same => Sum.inr.inj (number_inj d same)),
    Finset.card_univ,(counts d).2]

theorem natural_width (d : Nat) : ∀ r ∈ naturalKey d, r.card ≤ 3 := by
  intro r listed
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp listed).1
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
  exact (List.toFinset_card_le _).trans (by simpa [Clause.relabel] using width d c hc)

theorem disjoint_names (d : Nat) : Disjoint (Finset.range (d^2)) (auxNames d) := by
  apply Finset.disjoint_left.mpr
  intro v low high
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp high
  have bound := Finset.mem_range.mp low
  change d^2 + rank u < d^2 at bound
  omega

theorem natural_projection (d : Nat) (a : Nat → Bool) :
    Feasible (auxNames d) (naturalKey d) a ↔ MixedOn (Finset.range (d^2)) a := by
  classical
  let visible : Cell d → Bool := fun c => a (rank c)
  have relation : Mixed visible ↔ MixedOn (Finset.range (d^2)) a := by
    constructor
    · intro both bit
      obtain ⟨c,value⟩ := both bit
      exact ⟨rank c,Finset.mem_range.mpr (visible_small c),value⟩
    · intro both bit
      obtain ⟨v,hv,value⟩ := both bit
      obtain ⟨c,same⟩ := visible_complete (Finset.mem_range.mp hv)
      exact ⟨c,by simpa [visible,same] using value⟩
  rw [← relation,← exact_projection visible]
  constructor
  · rintro ⟨b,ext,model⟩
    refine ⟨b ∘ number d,?_,?_⟩
    · intro c
      exact ext _ (fun used => Finset.disjoint_left.mp (disjoint_names d)
        (Finset.mem_range.mpr (visible_small c)) used)
    · simpa only [naturalKey,holds_encode,CNF.eval_relabel] using model
  · rintro ⟨w,ext,model⟩
    let b (v : Nat) := if found : ∃ x, number d x = v then w found.choose else a v
    have eval (x : Name d) : b (number d x) = w x := by
      have found : ∃ y, number d y = number d x := ⟨x,rfl⟩
      simp only [b,dite_eq_left found,number_inj d found.choose_spec]
    refine ⟨b,?_,?_⟩
    · intro v free
      by_cases found : ∃ x, number d x = v
      · obtain ⟨x,hx⟩ := found
        rw [← hx,eval]
        rcases x with c | u
        · exact ext c
        · exact (free (Finset.mem_image.mpr ⟨u,Finset.mem_univ _,hx⟩)).elim
      · simp only [b,dite_eq_right found]
    · have same : b ∘ number d = w := funext eval
      rw [naturalKey,holds_encode,CNF.eval_relabel,same]
      exact model

theorem auxiliary_bounds (d : Nat) (many : 1 < d) :
    (∃ f aux, Disjoint (Finset.range (d^2)) aux ∧ aux.card = 8*d+4 ∧
      (∀ r ∈ f, r.card ≤ 3) ∧ (∀ a, Feasible aux f a ↔ MixedOn (Finset.range (d^2)) a)) ∧
    (∀ f aux, Disjoint (Finset.range (d^2)) aux → (∀ r ∈ f, r.card ≤ 3) →
      (∀ a, Feasible aux f a ↔ MixedOn (Finset.range (d^2)) a) → d ≤ 4*(aux.card+1)) := by
  refine ⟨⟨naturalKey d,auxNames d,disjoint_names d,aux_count d,natural_width d,natural_projection d⟩,?_⟩
  intro f aux apart width preserves
  have size : (Finset.range (d^2)).card = d^2 := Finset.card_range _
  have several : 1 < (Finset.range (d^2)).card := by
    rw [size]
    simpa using Nat.pow_lt_pow_left many (by decide : (2 : Nat) ≠ 0)
  exact AuxiliaryProjection.square_mixed_aux_bound f aux _ size apart several width preserves

theorem same_relation_as_chain (d : Nat) (large : 3 ≤ d^2) (a : Nat → Bool) :
    Feasible (auxNames d) (naturalKey d) a ↔
      Feasible (NAEChain.helpers (d^2) (d^2-3))
        (encode (NAEChain.formula (d^2-3) (d^2) (NAEChain.inputs (d^2)))) a := by
  rw [natural_projection,NAEChain.exact_projection (d^2-3) (d^2) _
    (by simp [NAEChain.inputs,Nat.sub_add_cancel large]) (NAEChain.input_fresh _) a,NAEChain.inputs_mixed]

theorem fewer_aux_than_chain (d : Nat) (large : 9 ≤ d) :
    (auxNames d).card < (NAEChain.helpers (d^2) (d^2-3)).card := by
  rw [aux_count,NAEChain.helpers_card,pow_two]
  have bound := Nat.mul_le_mul_right d large
  omega

private theorem frame_exact (f frame : Key) (aux : Finset Nat) (a : Nat → Bool)
    (outside : Disjoint (vars frame) aux) : Feasible aux (f ∪ frame) a ↔ Feasible aux f a ∧ Holds a frame := by
  have agreesOn (b : Nat → Bool) (ext : AuxiliaryProjection.ExtendsOff aux a b) {r : Row}
      (hr : r ∈ frame) {l : Literal Nat} (used : l ∈ r) : b l.1 = a l.1 :=
    ext l.1 (fun inAux => Finset.disjoint_left.mp outside (mem_vars.mpr ⟨r,hr,l.2,used⟩) inAux)
  constructor
  · rintro ⟨b,ext,model⟩
    refine ⟨⟨b,ext,fun r hr => model r (Finset.mem_union_left _ hr)⟩,fun r hr => ?_⟩
    obtain ⟨l,used,value⟩ := model r (Finset.mem_union_right _ hr)
    exact ⟨l,used,(agreesOn b ext hr used).symm.trans value⟩
  · rintro ⟨⟨b,ext,model⟩,unchanged⟩
    refine ⟨b,ext,fun r used => ?_⟩
    rcases Finset.mem_union.mp used with left | right
    · exact model r left
    · obtain ⟨l,lit,hit⟩ := unchanged r right
      exact ⟨l,lit,(agreesOn b ext right lit).trans hit⟩

theorem replace_chain_with_frame (d : Nat) (large : 3 ≤ d^2) (a : Nat → Bool) (frame : Key)
    (awayGrid : Disjoint (vars frame) (auxNames d))
    (awayChain : Disjoint (vars frame) (NAEChain.helpers (d^2) (d^2-3))) :
    Feasible (auxNames d) (naturalKey d ∪ frame) a ↔ Feasible (NAEChain.helpers (d^2) (d^2-3))
      (encode (NAEChain.formula (d^2-3) (d^2) (NAEChain.inputs (d^2))) ∪ frame) a := by
  rw [frame_exact _ _ _ _ awayGrid,frame_exact _ _ _ _ awayChain,same_relation_as_chain d large a]

theorem replace_chain_sat (d : Nat) (large : 3 ≤ d^2) (frame : Key)
    (awayGrid : Disjoint (vars frame) (auxNames d))
    (awayChain : Disjoint (vars frame) (NAEChain.helpers (d^2) (d^2-3))) :
    Sat (naturalKey d ∪ frame) ↔
      Sat (encode (NAEChain.formula (d^2-3) (d^2) (NAEChain.inputs (d^2))) ∪ frame) := by
  have existsModel (f : Key) (aux : Finset Nat) : Sat f ↔ ∃ a, Feasible aux f a := by
    constructor
    · rintro ⟨b,model⟩
      exact ⟨b,b,fun _ _ => rfl,model⟩
    · rintro ⟨_,b,_,model⟩
      exact ⟨b,model⟩
  exact (existsModel _ _).trans ((exists_congr fun a =>
    replace_chain_with_frame d large a frame awayGrid awayChain).trans (existsModel _ _).symm)

end CanonicalResidual.NAEGrid

#print axioms CanonicalResidual.NAEGrid.auxiliary_bounds
#print axioms CanonicalResidual.NAEGrid.same_relation_as_chain
#print axioms CanonicalResidual.NAEGrid.fewer_aux_than_chain
#print axioms CanonicalResidual.NAEGrid.replace_chain_with_frame
#print axioms CanonicalResidual.NAEGrid.replace_chain_sat
