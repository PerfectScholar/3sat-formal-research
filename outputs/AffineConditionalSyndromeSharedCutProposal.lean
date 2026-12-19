import AffineConditionalSyndromeSharedCutProgress

namespace BooleanWitnessAlgebra.Conditional.Syndrome.SharedCut

open Cslib Cslib.BitString
open scoped BigOperators

set_option maxHeartbeats 3100000

private theorem extend_hull (right left : Options) :
    DensePair.hull right ⊆ DensePair.hull (right ++ left) ∧
      DensePair.hull (right ++ left) ⊆ left ++ DensePair.hull right := by
  have step (todo kept : Options) :
      kept ⊆ todo.foldl DensePair.extend kept ∧ todo.foldl DensePair.extend kept ⊆ todo ++ kept := by
    induction todo generalizing kept with
    | nil => simp
    | cons v todo ih =>
      have old : kept ⊆ DensePair.extend kept v := by
        unfold DensePair.extend
        split
        · exact List.Subset.refl _
        · exact fun _ h => List.mem_cons_of_mem _ h
      have source : DensePair.extend kept v ⊆ v :: kept := by
        unfold DensePair.extend
        split
        · exact fun _ h => List.mem_cons_of_mem _ h
        · exact List.Subset.refl _
      have joined := ih (DensePair.extend kept v)
      refine ⟨fun _ h => joined.1 (old h),?_⟩
      intro x hx
      obtain h | h := List.mem_append.mp (joined.2 hx)
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ h)
      · rcases List.mem_cons.mp (source h) with rfl | earlier
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_append_right _ earlier)
  simpa only [DensePair.hull,List.foldl_append] using step left (DensePair.hull right)

private theorem hull_subset (rows : Options) : DensePair.hull rows ⊆ rows := by
  simpa only [List.nil_append,DensePair.hull,List.foldl_nil,List.append_nil] using
    (extend_hull [] rows).2

private theorem span_join (m : Nat) (left right : Options) :
    span m (left ++ right) = span m left ⊔ span m right := by
  apply le_antisymm
  · apply FiberMass.generators_le
    intro x hx
    exact (List.mem_append.mp hx).elim (fun h => Submodule.mem_sup_left (own_span m h))
      (fun h => Submodule.mem_sup_right (own_span m h))
  · exact sup_le (span_mono m (fun _ h => List.mem_append_left _ h))
      (span_mono m (fun _ h => List.mem_append_right _ h))

private theorem sum_filter_map {α G : Type} [AddCommMonoid G]
    (xs : List α) (p : α → Bool) (f : α → G) :
    ((xs.filter p).map f).sum = (xs.map fun x => if p x then f x else 0).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [h,ih]

private theorem contribution_sum {m : Nat} {bs : Options}
    (inj : Function.Injective (BasisComponents.decode m bs))
    (right : Options) {x : Bits} (width : x.length = m) (c : Word bs.length)
    (eq : ((BasisComponents.decode m bs c : span m bs) : Word m) = ofList m x) :
    ofList m (contribution m right bs x) =
      ∑ i : Fin bs.length, (if inSpan right bs[i.val] then 0 else c i) • ofList m bs[i.val] := by
  have full := BasisComponents.coordinate_read inj width eq
  let pairs := bs.zip (BasisComponents.coordinates bs x)
  let test (p : Bits × Bool) := p.2 && !inSpan right p.1
  let read (p : Bits × Bool) : Word m := ofList m p.1
  have widthPairs : pairs.length = bs.length := by simp [pairs,BasisComponents.coordinates_length]
  have data (i : Fin bs.length) :
      pairs[i.val]'(by simpa only [widthPairs] using i.isLt) = (bs[i.val],c i) := by
    have hb : i.val < (BasisComponents.coordinates bs x).length := by
      simpa only [BasisComponents.coordinates_length] using i.isLt
    have bit := congrFun full i
    change (BasisComponents.coordinates bs x).getD i.val false = c i at bit
    rw [List.getD_eq_getElem _ _ hb] at bit
    simp [pairs,bit]
  have formed : (pairs.map (fun p => if test p then read p else 0)) =
      List.ofFn (fun i : Fin bs.length =>
        (if inSpan right bs[i.val] then 0 else c i) • ofList m bs[i.val]) := by
    apply List.ext_getElem (by simp [widthPairs])
    intro j hj _
    let i : Fin bs.length := ⟨j,by simpa only [List.length_map,widthPairs] using hj⟩
    rw [List.getElem_map,List.getElem_ofFn,data i]
    change (if test (bs[i.val],c i) then read (bs[i.val],c i) else 0) =
      (if inSpan right bs[i.val] then 0 else c i) • ofList m bs[i.val]
    cases c i <;> cases hb : inSpan right bs[i.val] <;>
      simp [hb,test,read,← Bool.zero_eq_false,← Bool.one_eq_true]
  unfold contribution
  rw [FiberMass.xor_read,List.map_map]
  change ((pairs.filter test).map read).sum = _
  rw [sum_filter_map,formed,List.sum_ofFn]

private theorem inSpan_width {m : Nat} {x : Bits} (width : x.length = m) (xs : Options) :
    inSpan xs x = true ↔ ofList m x ∈ span m xs := by rw [inSpan_exact,width]

/-- The chosen origin is in the left span and the residual lies in the right span. -/
theorem origins_and_residuals {m : Nat} {lhs rhs : Options}
    (wide : ∀ x ∈ rhs ++ lhs,x.length = m) :
    let bs := DensePair.hull (rhs ++ lhs)
    ∃ S : Submodule Bool (Word m), S ≤ span m lhs ∧ Disjoint S (span m rhs) ∧
      ∀ (x : Bits),x.length = m → ofList m x ∈ span m (rhs ++ lhs) →
        ofList m (contribution m rhs bs x) ∈ S ∧
        ofList m x + ofList m (contribution m rhs bs x) ∈ span m rhs := by
  classical
  let bs := DensePair.hull (rhs ++ lhs)
  let dir (i : Fin bs.length) := ofList m bs[i.val]
  let L := span m lhs
  let R := span m rhs
  let I : Set (Fin bs.length) := {i | dir i ∉ R}
  let J : Set (Fin bs.length) := {i | dir i ∈ R}
  let S := Submodule.span Bool (dir '' I)
  let R' := Submodule.span Bool (dir '' J)
  obtain ⟨containsRight,comesFrom⟩ := extend_hull rhs lhs
  have basiswide (i : Fin bs.length) : bs[i.val].length = m := by
    have hf : bs[i.val] ∈ lhs ++ DensePair.hull rhs := comesFrom (List.getElem_mem i.isLt)
    exact wide _ ((List.mem_append.mp hf).elim (List.mem_append_right _) (fun h =>
      List.mem_append_left _ (hull_subset rhs h)))
  have rhsWide (x : Bits) (hx : x ∈ rhs) : x.length = m := wide x (List.mem_append_left _ hx)
  have rhsEq : span m (DensePair.hull rhs) = R := span_hull_eq rhsWide
  have leftSpan : S ≤ L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    rcases List.mem_append.mp (comesFrom (List.getElem_mem i.isLt)) with a | b
    · exact own_span m a
    · exact (hi (rhsEq ▸ own_span m b)).elim
  have rightSpan : R' = R := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,hi,rfl⟩
      exact hi
    · rw [← rhsEq]
      apply FiberMass.generators_le
      intro v hv
      obtain ⟨i,hi,read⟩ := List.mem_iff_getElem.mp (containsRight hv)
      let j : Fin bs.length := ⟨i,hi⟩
      have eq : dir j = ofList m v := congrArg (ofList m) read
      have hr : dir j ∈ R := eq.symm ▸ (rhsEq ▸ own_span m hv)
      exact Submodule.subset_span ⟨j,hr,eq⟩
  have bij := BasisComponents.hull_decode_bijective wide
  have li : LinearIndependent Bool dir := by
    apply Fintype.linearIndependent_iff.mpr
    intro c vanishes j
    have z : BasisComponents.decode m bs c = BasisComponents.decode m bs 0 := by
      apply Subtype.ext
      rw [BasisComponents.decode_read,vanishes,map_zero]
      rfl
    exact congrFun (bij.injective z) j
  have dj : Disjoint I J := Set.disjoint_left.mpr (fun _ a b => a b)
  have sr : Disjoint S R := rightSpan ▸ li.disjoint_span_image dj
  refine ⟨S,leftSpan,sr,?_⟩
  intro x wx used
  have within : ofList m x ∈ span m bs := (span_hull_eq wide).symm ▸ used
  obtain ⟨c,computed⟩ := bij.surjective ⟨ofList m x,within⟩
  have decoded : ((BasisComponents.decode m bs c : span m bs) : Word m) = ofList m x :=
    congrArg Subtype.val computed
  let outside (i : Fin bs.length) := if inSpan rhs bs[i.val] then (0 : Bool) else c i
  let inside (i : Fin bs.length) := if inSpan rhs bs[i.val] then c i else (0 : Bool)
  have proj : ofList m (contribution m rhs bs x) = ∑ i : Fin bs.length,outside i • dir i :=
    contribution_sum bij.injective rhs wx c decoded
  have inRight (i : Fin bs.length) : inSpan rhs bs[i.val] = true ↔ dir i ∈ R :=
    inSpan_width (basiswide i) rhs
  constructor
  · rw [proj]
    apply S.sum_mem
    intro i _
    by_cases h : inSpan rhs bs[i.val] = true
    · simp [outside,h]
    · have hR : dir i ∉ R := fun hr => h ((inRight i).mpr hr)
      have hS : dir i ∈ S := Submodule.subset_span ⟨i,hR,rfl⟩
      simpa [outside,h] using S.smul_mem (c i) hS
  · have rightPiece : (∑ i : Fin bs.length,inside i • dir i) ∈ R := by
      apply R.sum_mem
      intro i _
      by_cases h : inSpan rhs bs[i.val] = true
      · simpa [inside,h] using R.smul_mem (c i) ((inRight i).mp h)
      · simp [inside,h]
    have pieces (i : Fin bs.length) : inside i + outside i = c i := by
      by_cases h : inSpan rhs bs[i.val] = true <;> simp [inside,outside,h]
    have sum : (∑ i : Fin bs.length,inside i • dir i) +
        (∑ i : Fin bs.length,outside i • dir i) = ofList m x := by
      rw [← Finset.sum_add_distrib]
      simp_rw [← add_smul,pieces]
      exact decoded
    rw [proj,← sum,add_assoc,FiberMass.vector_double,add_zero]
    exact rightPiece

theorem propose_valid_and_count {q : Cut} (wide : Width q)
    (compatible : inSpan (q.2.1 ++ q.2.2).flatten q.1 = true) :
    validate q (propose q) = true ∧
      (propose q).2.length = cutRank (span q.1.length q.2.1.flatten) (span q.1.length q.2.2.flatten) := by
  let m := q.1.length
  let lhs := q.2.1.flatten
  let rhs := q.2.2.flatten
  let L := span m lhs
  let R := span m rhs
  let bs := DensePair.hull (rhs ++ lhs)
  let p := contribution m rhs bs
  let residual := lhs.map (fun x => listXor m [x,p x])
  let V := span m residual
  let hint := (p q.1,DensePair.hull residual)
  have bothWide : ∀ x ∈ lhs ++ rhs,x.length = m := by simpa [Width,lhs,rhs,m,List.flatten_append] using wide
  have otherWide : ∀ x ∈ rhs ++ lhs,x.length = m := fun x hx =>
    bothWide x (by simpa only [List.mem_append,or_comm] using hx)
  have supWidth (x : Bits) (hx : x ∈ residual) : x.length = m := by
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    exact length_listXor ..
  obtain ⟨S,inLeft,dj,parts⟩ := origins_and_residuals otherWide
  have residue (x : Bits) (hx : x ∈ lhs) :
      ofList m (p x) ∈ S ∧ ofList m (listXor m [x,p x]) ∈ R := by
    have h := parts x (bothWide x (List.mem_append_left _ hx))
      (own_span m (List.mem_append_right rhs hx))
    exact ⟨h.1,(ofList_listXor_pair ..).symm ▸ h.2⟩
  have inside : V ≤ L ⊓ R := by
    apply FiberMass.generators_le
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have axes := residue y hy
    exact ⟨by rw [ofList_listXor_pair]; exact L.add_mem (own_span m hy) (inLeft axes.1),axes.2⟩
  have leftDecompose : L ≤ S ⊔ V := by
    apply FiberMass.generators_le
    intro x hx
    have a : ofList m (p x) ∈ S := (residue x hx).1
    have b : ofList m (listXor m [x,p x]) ∈ V :=
      own_span m (List.mem_map_of_mem hx)
    apply Submodule.mem_sup.mpr
    refine ⟨_,a,_,b,?_⟩
    rw [ofList_listXor_pair,add_left_comm,FiberMass.vector_double,add_zero]
  have inter : V = L ⊓ R := by
    apply le_antisymm inside
    intro z hz
    have zl : z ∈ L := hz.1
    have zr : z ∈ R := hz.2
    obtain ⟨u,hu,v,hv,recon⟩ := Submodule.mem_sup.mp (leftDecompose zl)
    have overlap : u ∈ R := by
      rw [show u = z-v by rw [← recon,add_sub_cancel_right]]
      exact R.sub_mem zr (inside hv).2
    have both : u ∈ S ⊓ R := ⟨hu,overlap⟩
    rw [dj.eq_bot] at both
    have uz : u = 0 := by simpa using both
    rw [uz,zero_add] at recon
    exact recon ▸ hv
  have mem : ofList m q.1 ∈ span m (lhs ++ rhs) := by
    simpa only [List.flatten_append] using (inSpan_exact _ _).mp compatible
  have term := parts q.1 rfl
    (span_mono m (fun _ h => by simpa only [List.mem_append,or_comm] using h) mem)
  have hintWidth : hint.1.length = m := length_listXor ..
  have leftOrigin : ofList m hint.1 ∈ L := inLeft term.1
  have rightOrigin : ofList m (SharedCut.rightOrigin q hint) ∈ R := by
    rw [SharedCut.rightOrigin,ofList_listXor_pair]
    exact term.2
  have hintWide (x : Bits) (hx : x ∈ hint.2) : x.length = m :=
    supWidth x (hull_subset residual hx)
  have spanHint : span m hint.2 = V := span_hull_eq supWidth
  constructor
  · change validate q hint = true
    simp only [validate,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
    have wb : (SharedCut.rightOrigin q hint).length = m := length_listXor ..
    refine ⟨⟨⟨⟨hintWidth,(inSpan_width hintWidth lhs).mpr leftOrigin⟩,
      (inSpan_width wb rhs).mpr rightOrigin⟩,?_⟩,?_⟩
    · intro x hx
      have size := hintWide x hx
      have hit : ofList m x ∈ V := spanHint ▸ own_span m hx
      exact ⟨⟨size,(inSpan_width size lhs).mpr (inside hit).1⟩,
        (inSpan_width size rhs).mpr (inside hit).2⟩
    · change rank lhs + rank rhs = rank (lhs ++ rhs) + rank hint.2
      rw [rank_is_dimension (fun x hx => bothWide x (List.mem_append_left _ hx)),
        rank_is_dimension (fun x hx => bothWide x (List.mem_append_right _ hx)),
        rank_is_dimension bothWide,span_join,rank_is_dimension hintWide,spanHint,inter]
      exact (finrank_sup_add_finrank_inf_bool L R).symm
  · change rank residual = cutRank L R
    rw [rank_is_dimension supWidth,cutRank,← inter,finrank_submoduleZModIso]

end BooleanWitnessAlgebra.Conditional.Syndrome.SharedCut

