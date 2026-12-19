import AffineConditionalSyndromeBasisComponents

namespace BooleanWitnessAlgebra.Conditional.Syndrome.BasisComponents

open Cslib Cslib.BitString
open scoped BigOperators

set_option maxHeartbeats 2500000

private theorem decode_direction_ne_zero {m : Nat} {bs : Options}
    (indep : Function.Injective (decode m bs)) (i : Fin bs.length) :
    ofList m bs[i.val] ≠ 0 := by
  classical
  intro zero
  let e : Word bs.length := fun j => if j = i then true else false
  have sums : ((decode m bs e : span m bs) : Word m) = ofList m bs[i.val] := by
    rw [decode_read,Finset.sum_eq_single i]
    · simp [e,← Bool.one_eq_true]
    · intro j _ different
      simp [e,different,← Bool.zero_eq_false]
    · simp
  have eq : decode m bs e = decode m bs 0 := by
    apply Subtype.ext
    rw [sums,zero,map_zero]
    rfl
  have impossible : (true : Bool) = false := by
    simpa [e,Bool.zero_eq_false] using congrFun (indep eq) i
  cases impossible

private theorem coefficient_in_subspace {m : Nat} {bs : Options} {L R : Submodule Bool (Word m)}
    (indep : Function.Injective (decode m bs)) (separate : Disjoint L R)
    (classes : ∀ j : Fin bs.length,ofList m bs[j.val] ∈ L ∨ ofList m bs[j.val] ∈ R)
    {c : Word bs.length} (left : ((decode m bs c : span m bs) : Word m) ∈ L)
    {i : Fin bs.length} (active : c i = true) : ofList m bs[i.val] ∈ L := by
  classical
  let kept : Word bs.length := fun j => if ofList m bs[j.val] ∈ L then c j else 0
  let rest : Word bs.length := fun j => if ofList m bs[j.val] ∈ L then 0 else c j
  have split : kept + rest = c := by
    funext j
    by_cases h : ofList m bs[j.val] ∈ L <;> simp [kept,rest,h,Pi.add_apply]
  have first : ((decode m bs kept : span m bs) : Word m) ∈ L := by
    rw [decode_read]
    apply L.sum_mem
    intro j _
    by_cases h : ofList m bs[j.val] ∈ L
    · simpa [kept,h] using L.smul_mem (c j) h
    · simp [kept,h]
  have second : ((decode m bs rest : span m bs) : Word m) ∈ R := by
    rw [decode_read]
    apply R.sum_mem
    intro j _
    by_cases h : ofList m bs[j.val] ∈ L
    · simp [rest,h]
    · simpa [rest,h] using R.smul_mem (c j) ((classes j).resolve_left h)
  have sum : ((decode m bs kept : span m bs) : Word m) +
      ((decode m bs rest : span m bs) : Word m) = ((decode m bs c : span m bs) : Word m) := by
    exact congrArg Subtype.val ((map_add (decode m bs) kept rest).symm.trans (congrArg (decode m bs) split))
  have third : ((decode m bs rest : span m bs) : Word m) ∈ L := by
    rw [show ((decode m bs rest : span m bs) : Word m) =
        ((decode m bs c : span m bs) : Word m) - ((decode m bs kept : span m bs) : Word m) by
      rw [← sum,add_sub_cancel_left]]
    exact L.sub_mem left first
  have both : ((decode m bs rest : span m bs) : Word m) ∈ L ⊓ R := ⟨third,second⟩
  rw [separate.eq_bot] at both
  have restZero : rest = 0 := indep (Subtype.ext (by
    rw [map_zero]
    simpa using both))
  by_contra h
  have bit := congrFun restZero i
  simp [rest,h,active,Bool.zero_eq_false] at bit

/-- The bases chosen from a direct sum cannot mix its summands in the support of one vector. -/
theorem direct_sum_coordinates {m : Nat} {bs : Options} {L R : Submodule Bool (Word m)}
    (indep : Function.Injective (decode m bs)) (separate : Disjoint L R)
    (classes : ∀ j : Fin bs.length,ofList m bs[j.val] ∈ L ∨ ofList m bs[j.val] ∈ R)
    {x y : Bits} (wx : x.length = m) (wy : y.length = m)
    (left : ofList m x ∈ L) (right : ofList m y ∈ R)
    (insideX : ofList m x ∈ span m bs) (insideY : ofList m y ∈ span m bs) (i : Fin bs.length) :
    ¬ (ofList bs.length (coordinates bs x) i = true ∧
      ofList bs.length (coordinates bs y) i = true) := by
  rintro ⟨a,b⟩
  obtain ⟨cx,ex⟩ := decode_surjective m bs ⟨ofList m x,insideX⟩
  obtain ⟨cy,ey⟩ := decode_surjective m bs ⟨ofList m y,insideY⟩
  have rx : ((decode m bs cx : span m bs) : Word m) = ofList m x := congrArg Subtype.val ex
  have ry : ((decode m bs cy : span m bs) : Word m) = ofList m y := congrArg Subtype.val ey
  rw [coordinate_read indep wx rx] at a
  rw [coordinate_read indep wy ry] at b
  have both : ofList m bs[i.val] ∈ L ⊓ R :=
    ⟨coefficient_in_subspace indep separate classes (rx.symm ▸ left) a,
      coefficient_in_subspace indep separate.symm
        (fun j => (classes j).symm) (ry.symm ▸ right) b⟩
  rw [separate.eq_bot] at both
  exact decode_direction_ne_zero indep i (by simpa using both)

private theorem hull_within (rows : Options) : DensePair.hull rows ⊆ rows := by
  have loop (todo kept : Options) : todo.foldl DensePair.extend kept ⊆ todo ++ kept := by
    induction todo generalizing kept with
    | nil => simp
    | cons v todo ih =>
      intro x hx
      have hit := List.mem_append.mp (ih (DensePair.extend kept v) hx)
      apply List.mem_cons.mpr
      rcases hit with later | head
      · exact Or.inr (List.mem_append_left _ later)
      · unfold DensePair.extend at head
        split at head
        · exact Or.inr (List.mem_append_right _ head)
        · exact (List.mem_cons.mp head).imp_right (List.mem_append_right _)
  simpa only [DensePair.hull,List.append_nil] using loop rows []

private theorem support_reads {w : Bits} {j : Nat} (seen : j ∈ CoordinateComponents.supportWord w) :
    ∃ h : j < w.length, w[j] = true := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp seen
  obtain ⟨position,hasTrue⟩ := List.mem_filter.mp hp
  have get := List.mem_zipIdx_iff_getElem?.mp position
  obtain ⟨hi,eq⟩ := List.getElem?_eq_some_iff.mp get
  exact ⟨hi,eq.trans hasTrue⟩

/-- Every exact direct-sum split of the rows remains separated by the computed basis supports. -/
theorem hull_preserves_direct_sum {m : Nat} (left right : Blocks)
    (width : ∀ x ∈ (left ++ right).flatten,x.length = m)
    (separate : Disjoint (span m left.flatten) (span m right.flatten)) :
    List.Disjoint
      (CoordinateComponents.support (translate (DensePair.hull (left ++ right).flatten) left))
      (CoordinateComponents.support (translate (DensePair.hull (left ++ right).flatten) right)) := by
  let all := (left ++ right).flatten
  let bs := DensePair.hull all
  have ih : Function.Injective (decode m bs) := (hull_decode_bijective width).injective
  have groups (j : Fin bs.length) :
      ofList m bs[j.val] ∈ span m left.flatten ∨ ofList m bs[j.val] ∈ span m right.flatten := by
    have source := hull_within all (List.getElem_mem j.isLt)
    have inside : bs[j.val] ∈ left.flatten ++ right.flatten :=
      Eq.mp (congrArg (fun xs : Options => bs[j.val] ∈ xs) (List.flatten_append)) source
    exact (List.mem_append.mp inside).imp (own_span m) (own_span m)
  have covered := DensePair.hull_covers (m := m) width
  apply List.disjoint_left.mpr
  intro k hl hr
  have peel (g : Blocks) (h : k ∈ CoordinateComponents.support (translate bs g)) :
      ∃ x ∈ g.flatten, k ∈ CoordinateComponents.supportWord (coordinates bs x) := by
    obtain ⟨rs,hs,body⟩ := List.mem_flatMap.mp h
    obtain ⟨opts,ho,rfl⟩ := List.mem_map.mp hs
    obtain ⟨v,hv,seen⟩ := List.mem_flatMap.mp body
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
    exact ⟨x,List.mem_flatten.mpr ⟨opts,ho,hx⟩,seen⟩
  obtain ⟨x,hx,readX⟩ := peel left hl
  obtain ⟨y,hy,readY⟩ := peel right hr
  obtain ⟨ix,bx⟩ := support_reads readX
  obtain ⟨iy,by'⟩ := support_reads readY
  let i : Fin bs.length := ⟨k,by simpa only [coordinates_length] using ix⟩
  have xAll : x ∈ all := by
    simpa only [all,List.flatten_append] using List.mem_append_left right.flatten hx
  have yAll : y ∈ all := by
    simpa only [all,List.flatten_append] using List.mem_append_right left.flatten hy
  apply direct_sum_coordinates ih separate groups (width x xAll) (width y yAll)
    (own_span m hx) (own_span m hy) (covered (own_span m xAll)) (covered (own_span m yAll)) i
  exact ⟨(List.getD_eq_getElem _ _ ix).trans bx,(List.getD_eq_getElem _ _ iy).trans by'⟩

theorem attempt_total_localCuts {q : Instance}
    (small : let p := transform (normalize q) (basis (normalize q))
      ∀ bs ∈ CoordinateComponents.layout p.2,
        let part := CoordinateComponents.part p.1 bs
        ∀ i ≤ part.2.length,
          cutRank (span part.1.length (part.2.take i).flatten)
            (span part.1.length (part.2.drop i).flatten) ≤
              Nat.log 2 ((encInstance part).length+1)) :
    ∃ v, attempt q = some v := by
  cases check : inSpan (basis (normalize q)) (normalize q).1 with
  | false => exact ⟨false,by simp [attempt,check]⟩
  | true =>
    obtain ⟨v,result⟩ := CoordinateComponents.attempt_total_localCuts small
    exact ⟨v,by simpa [attempt,check] using result⟩

end BooleanWitnessAlgebra.Conditional.Syndrome.BasisComponents

