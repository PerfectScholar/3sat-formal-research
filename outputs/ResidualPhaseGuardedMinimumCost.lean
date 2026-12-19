import ResidualPhaseGuardedMinimum

namespace CanonicalResidual.ProjectionWidth.DisjointTails

open Cslib.Logic.PL Turing.MultiTapeTM
open WideAuxiliary (ExtendsBy)
open WideAuxiliary.CriticalCore (outer)
open BinarySubstitution (encCNF price price_flip)

private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev innerLiterals := WideAuxiliary.CriticalCore.inner

private theorem enc_append {A : Type} (enc : A ↪ List Bool) (a b : List A) :
    (encList enc (a ++ b)).length = (encList enc a).length + (encList enc b).length := by
  rw [encList_append,List.length_append]

private theorem row_append (a b : Clause Nat) : (R (a ++ b)).length = (R a).length + (R b).length :=
  enc_append L a b

private theorem row_cons (l : Literal Nat) (r : Clause Nat) :
    (R (l :: r)).length = price l + (R r).length := by
  simp only [R,BatchBinary.encRow,encList_cons,List.length_append,length_frame,price]

private theorem formula_cons (r : Clause Nat) (f : CNF Nat) :
    (encCNF (r :: f)).length = 2 * (R r).length + 1 + (encCNF f).length := by
  simp only [encCNF,encList_cons,List.length_append,length_frame]

private theorem price_sign (v : Nat) (b : Bool) : price (v,b) = price (v,true) := by
  cases b
  · exact price_flip (v,true)
  · rfl

private theorem row_partition (aux : Finset Nat) (r : Clause Nat) :
    (R (innerLiterals aux r)).length + (R (outer aux r)).length = (R r).length := by
  have order : ((innerLiterals aux r) ++ (outer aux r)).Perm r := by
    simpa only [innerLiterals,WideAuxiliary.CriticalCore.inner,outer,decide_not] using
      List.filter_append_perm (fun l : Literal Nat => decide (l.1 ∈ aux)) r
  have bits : (R ((innerLiterals aux r) ++ (outer aux r))).length = (R r).length :=
    (order.flatMap_right (Turing.MultiTapeTM.frame ∘ L)).length_eq
  exact (row_append (innerLiterals aux r) (outer aux r)).symm.trans bits

private theorem row_aux_price {r : Clause Nat} {aux : Finset Nat} {z : Nat}
    (least : ∀ n ∈ aux, price (z,true) ≤ price (n,true)) (inside : ∃ l ∈ r, l.1 ∈ aux) :
    price (z,true) ≤ (R (innerLiterals aux r)).length := by
  obtain ⟨l,found,hid⟩ := inside
  have mem : l ∈ innerLiterals aux r := List.mem_filter.mpr ⟨found,decide_eq_true hid⟩
  have pays := length_encList_sublist L (List.singleton_sublist.mpr mem)
  change (R [l]).length ≤ (R (innerLiterals aux r)).length at pays
  rw [row_cons] at pays
  have priceBound : price l ≤ (R (innerLiterals aux r)).length := (Nat.le_add_right ..).trans pays
  have same : price l = price (l.1,true) := price_sign l.1 l.2
  exact (least l.1 hid).trans (same ▸ priceBound)

private theorem rows_charge (rs : CNF Nat) (aux : Finset Nat) (z : Nat)
    (least : ∀ n ∈ aux, price (z,true) ≤ price (n,true))
    (inside : ∀ r ∈ rs, ∃ l ∈ r, l.1 ∈ aux) :
    2 * (R ((rs.map (outer aux)).flatten)).length + (2 * price (z,true) + 1) * rs.length ≤ (encCNF rs).length := by
  induction rs with
  | nil => simp [encCNF]
  | cons r rs ih =>
    have paid := row_aux_price least (inside r List.mem_cons_self)
    have partition := row_partition aux r
    have tail := ih (fun s used => inside s (List.mem_cons_of_mem _ used))
    simp only [List.map_cons,List.flatten_cons,List.length_cons,formula_cons,Nat.mul_succ]
    rw [row_append]
    omega

theorem representation_bits_lower {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    {left : I → Finset Nat} {right : J → Finset Nat} (shape : Paired left right) {f : CNF Nat} {aux : Finset Nat}
    (exactRep : Represents f aux left right) (wide : ∀ r ∈ f, r.length ≤ 3) (z : Nat)
    (least : ∀ n ∈ aux, price (z,true) ≤ price (n,true)) :
    2 * (R (interface left right)).length + (2 * price (z,true) + 1) * (Fintype.card I + Fintype.card J) ≤
      (encCNF f).length := by
  have needRows := auxiliary_rows_lower shape exactRep wide
  obtain ⟨ordered,same,sub⟩ := List.subperm_iff.mp ((interface_nodup shape).subperm (interface_charged shape exactRep wide))
  have orderBits : (R ordered).length = (R (chargedExterior f aux)).length :=
    (same.flatMap_right (Turing.MultiTapeTM.frame ∘ L)).length_eq
  have exterior := (length_encList_sublist L sub).trans_eq orderBits
  have charge := rows_charge (auxiliaryRows f aux) aux z least (fun _ h => (auxiliaryRows_spec.mp h).2)
  exact (Nat.add_le_add (Nat.mul_le_mul_left 2 exterior) (Nat.mul_le_mul_left _ needRows)).trans
    (charge.trans (length_encList_sublist R List.filter_sublist))

private theorem guardedSide_bits {I : Type} [Fintype I] (z : Nat) (b : Bool) (tails : I → Finset Nat) :
    (encCNF (guardedSide z b tails)).length =
      2 * (R (sideLiterals tails)).length + (2 * price (z,true) + 1) * Fintype.card I := by
  have formula (is : List I) :
      (encCNF (is.map fun i => (z,b) :: (tails i).toList.map (·,true))).length =
        2 * (R (is.flatMap fun i => (tails i).toList.map (·,true))).length + (2 * price (z,true) + 1) * is.length := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      simp only [List.map_cons,List.flatMap_cons,List.length_cons,formula_cons,row_cons,price_sign,Nat.mul_succ]
      rw [row_append,ih]
      omega
  simpa only [sideLiterals,guardedSide,Finset.length_toList,Finset.card_univ] using formula Finset.univ.toList

theorem guarded_bits {I J : Type} [Fintype I] [Fintype J] (z : Nat)
    (left : I → Finset Nat) (right : J → Finset Nat) :
    (encCNF (guarded z left right)).length =
      2 * (R (interface left right)).length + (2 * price (z,true) + 1) * (Fintype.card I + Fintype.card J) := by
  rw [guarded,enc_append R (guardedSide z true left) (guardedSide z false right),guardedSide_bits,guardedSide_bits,
    interface,row_append]
  simp only [Nat.mul_add]
  omega

private theorem guardedSide_names {I : Type} [Fintype I] {z : Nat} {b : Bool} {tails : I → Finset Nat}
    {r : Clause Nat} (hr : r ∈ guardedSide z b tails) {l : Literal Nat} (found : l ∈ r) :
    l.1 = z ∨ (l.1,true) ∈ sideLiterals tails := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  rcases List.mem_cons.mp found with rfl | tail
  · exact Or.inl rfl
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp tail
    exact Or.inr (side_member.mpr ⟨rfl,i,Finset.mem_toList.mp hv⟩)

private theorem guarded_names {I J : Type} [Fintype I] [Fintype J] {z : Nat}
    {left : I → Finset Nat} {right : J → Finset Nat} {v : Nat} (seen : v ∈ (guarded z left right).vars) :
    v = z ∨ (v,true) ∈ interface left right := by
  obtain ⟨r,hr,b,found⟩ := CNF.mem_vars.mp seen
  rcases List.mem_append.mp hr with first | second
  · exact (guardedSide_names first found).imp id (List.mem_append_left _)
  · exact (guardedSide_names second found).imp id (List.mem_append_right _)

theorem guarded_represents {I J : Type} [Fintype I] [Fintype J] (z : Nat) (aux : Finset Nat)
    (left : I → Finset Nat) (right : J → Finset Nat) (hid : z ∈ aux)
    (fresh : ∀ l ∈ interface left right, l.1 ∉ aux) : Represents (guarded z left right) aux left right := by
  intro a
  have leftFresh (i : I) : z ∉ left i := fun hit => fresh (z,true)
    (List.mem_append_left _ (side_member.mpr ⟨rfl,i,hit⟩)) hid
  have rightFresh (j : J) : z ∉ right j := fun hit => fresh (z,true)
    (List.mem_append_right _ (side_member.mpr ⟨rfl,j,hit⟩)) hid
  rw [← guarded_exact z left right leftFresh rightFresh]
  constructor
  · rintro ⟨b,agree,model⟩
    refine ⟨b z,?_⟩
    have agreesOnNames : ∀ v ∈ (guarded z left right).vars, b v = Function.update a z (b z) v := by
      intro v live
      rcases guarded_names live with rfl | external
      · simp
      · have off : v ∉ aux := fresh (v,true) external
        have different : v ≠ z := fun equal => off (equal.symm ▸ hid)
        exact (agree v off).trans (Function.update_of_ne different ..).symm
    exact (CNF.eval_congr agreesOnNames).symm.trans model
  · rintro ⟨b,model⟩
    refine ⟨Function.update a z b,fun v off => Function.update_of_ne ?_ ..,model⟩
    intro same
    subst v
    exact off hid

theorem guarded_optimal {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    {left : I → Finset Nat} {right : J → Finset Nat} (shape : Paired left right) {f : CNF Nat} {aux : Finset Nat}
    (exactRep : Represents f aux left right) (wide : ∀ r ∈ f, r.length ≤ 3) {z : Nat} (hid : z ∈ aux)
    (least : ∀ n ∈ aux, price (z,true) ≤ price (n,true)) :
    Represents (guarded z left right) aux left right ∧ (guarded z left right).length ≤ f.length ∧
      (encCNF (guarded z left right)).length ≤ (encCNF f).length := by
  refine ⟨guarded_represents z aux left right hid (fun _ seen => interface_no_capture shape exactRep seen),
    guarded_count_optimal shape z exactRep wide,?_⟩
  rw [guarded_bits]
  exact representation_bits_lower shape exactRep wide z least

end CanonicalResidual.ProjectionWidth.DisjointTails

#print axioms CanonicalResidual.ProjectionWidth.DisjointTails.representation_bits_lower
#print axioms CanonicalResidual.ProjectionWidth.DisjointTails.guarded_optimal
