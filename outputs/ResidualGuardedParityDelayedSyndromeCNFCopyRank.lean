import ResidualGuardedParityDelayedSyndromeCNFPeriod
import ResidualGuardedParityDelayedSyndromeCompactMinimal

/-! A shortest homogeneous board for copy consistency, with one anchor per source name. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock

open AffineRows (Eqn Equations)
open Cofactor (Assignment)
open Cslib.Logic.PL
open Periods (linear)

private def occurrenceList (f : CNF Nat) : List (Nat × Nat) :=
  f.zipIdx.flatMap fun p => p.1.map fun l => (p.2,l.1)

def occurrences (f : CNF Nat) : Finset (Nat × Nat) := (occurrenceList f).toFinset

theorem occurrence_exact (f : CNF Nat) (q : Nat × Nat) :
    q ∈ occurrences f ↔ ∃ p ∈ f.zipIdx, ∃ l ∈ p.1, (p.2,l.1) = q := by
  simp only [occurrences,occurrenceList,List.mem_toFinset,List.mem_flatMap,List.mem_map]

private theorem occurrenceList_length (f : CNF Nat) : (occurrenceList f).length = (encode f).1.length := by
  simp [occurrenceList,encode,links,List.length_flatMap]

private theorem occurrenceList_nodup (f : CNF Nat) (shape : ConsequenceClosure.UniformTernary f) :
    (occurrenceList f).Nodup := by
  unfold occurrenceList
  apply List.nodup_flatMap.mpr
  have keys : f.zipIdx.Pairwise (fun p q => p.2 ≠ q.2) := by
    have nd : (f.zipIdx.map Prod.snd).Nodup := by
      rw [List.zipIdx_map_snd]
      exact List.nodup_range' _
    simpa only [List.Nodup,List.pairwise_map] using nd
  refine ⟨?_,keys.imp ?_⟩
  · intro p hp
    have nd := (shape p.1 (List.fst_mem_of_mem_zipIdx hp)).2.1
    change (p.1.map ((fun v => (p.2,v)) ∘ Prod.fst)).Nodup
    rw [← List.map_map]
    exact nd.map (fun _ _ eq => (Prod.mk.inj eq).2)
  · intro p q apart
    apply List.disjoint_left.mpr
    intro x hx hy
    obtain ⟨l,_,eq⟩ := List.mem_map.mp hx
    obtain ⟨r,_,same⟩ := List.mem_map.mp hy
    exact apart ((Prod.mk.inj (eq.trans same.symm)).1)

theorem occurrences_count (f : CNF Nat) (shape : ConsequenceClosure.UniformTernary f) :
    (occurrences f).card = (encode f).1.length := by
  rw [occurrences,List.toFinset_card_of_nodup (occurrenceList_nodup f shape),occurrenceList_length]

def sourceNames (f : CNF Nat) : Finset Nat := (occurrences f).image Prod.snd

noncomputable def anchor (f : CNF Nat) (v : Nat) : Nat := by
  classical
  exact if h : ∃ j, (j,v) ∈ occurrences f then h.choose else 0

theorem anchor_mem {f : CNF Nat} {v : Nat} (appears : v ∈ sourceNames f) :
    (anchor f v,v) ∈ occurrences f := by
  classical
  obtain ⟨⟨j,w⟩,seen,rfl⟩ := Finset.mem_image.mp appears
  have existsIndex : ∃ i, (i,w) ∈ occurrences f := ⟨j,seen⟩
  simpa only [anchor,dite_eq_left existsIndex] using existsIndex.choose_spec

private noncomputable def anchored (f : CNF Nat) : Finset (Nat × Nat) :=
  (occurrences f).filter (fun p => p.1 = anchor f p.2)

private noncomputable def unanchored (f : CNF Nat) : Finset (Nat × Nat) :=
  (occurrences f).filter (fun p => p.1 ≠ anchor f p.2)

private noncomputable def copyPairs (f : CNF Nat) : List (Nat × Nat) :=
  (unanchored f).toList.map (fun p => (copy p.1 p.2,copy (anchor f p.2) p.2))

private def equalityRow (p : Nat × Nat) : Eqn := ⟨[p.1,p.2],false⟩

noncomputable def copyRows (f : CNF Nat) : Equations := (copyPairs f).map equalityRow

private theorem eq_row_exact (p : Nat × Nat) (a : Assignment) :
    (equalityRow p).Holds a ↔ a p.1 = a p.2 := by
  simp only [equalityRow,AffineEquation.Holds,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  cases a p.1 <;> cases a p.2 <;> decide

theorem copyRows_exact (f : CNF Nat) (a : Assignment) : (copyRows f).Holds a ↔ CopyConsistent f a := by
  classical
  constructor
  · intro found
    refine ⟨fun v => a (copy (anchor f v) v),fun p hp l hl => ?_⟩
    by_cases root : p.2 = anchor f l.1
    · rw [root]
    · have residual : (p.2,l.1) ∈ unanchored f :=
        Finset.mem_filter.mpr ⟨(occurrence_exact ..).mpr ⟨p,hp,l,hl,rfl⟩,root⟩
      exact (eq_row_exact ..).mp (found _ (List.mem_map_of_mem (List.mem_map_of_mem
        (Finset.mem_toList.mpr residual))))
  · rintro ⟨source,consistent⟩
    intro e he
    obtain ⟨_,here,rfl⟩ := List.mem_map.mp he
    obtain ⟨⟨i,v⟩,residual,rfl⟩ := List.mem_map.mp here
    have used := (Finset.mem_filter.mp (Finset.mem_toList.mp residual)).1
    have root := anchor_mem (Finset.mem_image_of_mem Prod.snd used)
    obtain ⟨p,hp,l,hl,eq⟩ := (occurrence_exact ..).mp used
    obtain ⟨q,hq,r,hr,eq'⟩ := (occurrence_exact ..).mp root
    have left := consistent p hp l hl
    have right := consistent q hq r hr
    rw [(Prod.mk.inj eq).1,(Prod.mk.inj eq).2] at left
    rw [(Prod.mk.inj eq').1,(Prod.mk.inj eq').2] at right
    exact (eq_row_exact ..).mpr (left.trans right.symm)

private theorem equalities_realize (pairs : List (Nat × Nat))
    (distinct : (pairs.map Prod.fst).Nodup)
    (anchorsOutside : ∀ q ∈ pairs, q.2 ∉ pairs.map Prod.fst)
    (bits : Bits) (width : bits.length = pairs.length) :
    ∃ a : Assignment, evaluations (pairs.map equalityRow) a = bits := by
  induction pairs generalizing bits with
  | nil =>
    have empty : bits = [] := List.length_eq_zero_iff.mp width
    exact ⟨fun _ => 0,empty.symm⟩
  | cons p tail ih =>
    cases bits with
    | nil => simp at width
    | cons b bits =>
      have headOff := (List.nodup_cons.mp distinct).1
      have tailDistinct := (List.nodup_cons.mp distinct).2
      have tailOutside (q : Nat × Nat) (hq : q ∈ tail) : q.2 ∉ tail.map Prod.fst :=
        fun used => anchorsOutside q (List.mem_cons_of_mem _ hq) (List.mem_cons_of_mem _ used)
      obtain ⟨a,rest⟩ := ih tailDistinct tailOutside bits (Nat.succ.inj width)
      let updated := Function.update a p.1 (b + a p.2)
      have same : ∀ q ∈ tail, linear (equalityRow q).vars updated = linear (equalityRow q).vars a := by
        intro q hq
        have diff₁ : q.1 ≠ p.1 := fun eq => headOff (eq ▸ List.mem_map_of_mem hq)
        have diff₂ : q.2 ≠ p.1 := fun eq =>
          anchorsOutside q (List.mem_cons_of_mem _ hq) (List.mem_cons.mpr (.inl eq))
        simp [linear,equalityRow,updated,Function.update_of_ne diff₁,Function.update_of_ne diff₂]
      have diff : p.2 ≠ p.1 := fun eq => anchorsOutside p List.mem_cons_self (List.mem_cons.mpr (.inl eq))
      have first : linear (equalityRow p).vars updated = b := by
        simp only [linear,equalityRow,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
          updated,Function.update_self,Function.update_of_ne diff]
        cases b <;> cases a p.2 <;> decide
      refine ⟨updated,?_⟩
      simp only [List.map_cons,evaluations,List.cons.injEq,first,true_and]
      unfold evaluations at rest
      rw [List.map_map] at rest ⊢
      exact (List.map_congr_left same).trans rest

private theorem equality_rows_minimal (pairs : List (Nat × Nat))
    (distinct : (pairs.map Prod.fst).Nodup)
    (anchorsOutside : ∀ q ∈ pairs, q.2 ∉ pairs.map Prod.fst) :
    RowMinimal (pairs.map equalityRow) := by
  apply GuardBasis.rowMinimal_of_realizes
  · intro e he
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp he
    exact (eq_row_exact ..).mpr rfl
  · intro bits width
    exact equalities_realize _ distinct anchorsOutside bits (by simpa only [List.length_map] using width)

theorem encode_guard_minimal (f : CNF Nat) (shape : ConsequenceClosure.UniformTernary f) :
    RowMinimal (encode f).1 := by
  let pairs := (occurrenceList f).map (fun p => (copy p.1 p.2,master p.2))
  have distinct : (pairs.map Prod.fst).Nodup := by
    unfold pairs
    rw [List.map_map]
    apply (occurrenceList_nodup f shape).map
    intro p q eq
    have key := SignatureImage.coordinate_inj eq
    exact Prod.ext key.1 key.2
  have anchorsOutside (q : Nat × Nat) (hq : q ∈ pairs) : q.2 ∉ pairs.map Prod.fst := by
    intro wrong
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hq
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp wrong
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hr
    change 2*Nat.pair t.1 t.2+1 = 2*p.2 at eq
    omega
  have equal (a : Assignment) : (encode f).1.Holds a ↔ AffineSystem.Holds (pairs.map equalityRow) a := by
    constructor
    · intro model e he
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
      have used : r ∈ occurrences f := List.mem_toFinset.mpr hr
      obtain ⟨p,hp,l,hl,eq⟩ := (occurrence_exact f r).mp used
      have linked := (link_exact ..).mp (model _ (link_in_encoding hp hl))
      rw [(Prod.mk.inj eq).1,(Prod.mk.inj eq).2] at linked
      exact (eq_row_exact ..).mpr linked.symm
    · intro model e he
      obtain ⟨p,hp,l,hl,rfl⟩ := encoded_link f he
      have record : (p.2,l.1) ∈ occurrenceList f :=
        List.mem_toFinset.mp ((occurrence_exact ..).mpr ⟨p,hp,l,hl,rfl⟩)
      have found := (eq_row_exact (copy p.2 l.1,master l.1) a).mp
        (model _ (List.mem_map_of_mem (List.mem_map_of_mem record)))
      exact (link_exact ..).mpr found.symm
  intro H same
  have lower := equality_rows_minimal pairs distinct anchorsOutside H (fun a => (same a).trans (equal a))
  simpa only [pairs,List.length_map,occurrenceList_length] using lower

theorem compact_encode_length (f : CNF Nat) (shape : ConsequenceClosure.UniformTernary f) :
    (GuardBasis.compact (encode f).1).length = (encode f).1.length :=
  Nat.le_antisymm (GuardBasis.compact_length _) (encode_guard_minimal f shape _ (GuardBasis.compact_exact _))

theorem copyRows_minimal (f : CNF Nat) : RowMinimal (copyRows f) := by
  classical
  have distinct : ((copyPairs f).map Prod.fst).Nodup := by
    unfold copyPairs
    rw [List.map_map]
    apply (Finset.nodup_toList _).map
    intro a b eq
    have key := SignatureImage.coordinate_inj eq
    exact Prod.ext key.1 key.2
  have anchorsOutside (q : Nat × Nat) (hq : q ∈ copyPairs f) : q.2 ∉ (copyPairs f).map Prod.fst := by
    intro wrong
    obtain ⟨⟨i,v⟩,_,rfl⟩ := List.mem_map.mp hq
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp wrong
    obtain ⟨⟨j,w⟩,used,rfl⟩ := List.mem_map.mp hr
    have key := SignatureImage.coordinate_inj eq
    have off := (Finset.mem_filter.mp (Finset.mem_toList.mp used)).2
    change j ≠ anchor f w at off
    change j = anchor f v ∧ w = v at key
    exact off (key.1.trans (congrArg (anchor f) key.2.symm))
  exact equality_rows_minimal _ distinct anchorsOutside

theorem copyRows_length (f : CNF Nat) :
    (copyRows f).length = (occurrences f).card - (sourceNames f).card := by
  classical
  have projected : (anchored f).image Prod.snd = sourceNames f := by
    ext v
    constructor
    · rintro h
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp hp).1
    · intro h
      exact Finset.mem_image.mpr ⟨(anchor f v,v),Finset.mem_filter.mpr ⟨anchor_mem h,rfl⟩,rfl⟩
  have injective : Set.InjOn Prod.snd (anchored f : Set (Nat × Nat)) := by
    intro p hp q hq same
    have pAnchor := (Finset.mem_filter.mp hp).2
    have qAnchor := (Finset.mem_filter.mp hq).2
    exact Prod.ext (pAnchor.trans ((congrArg (anchor f) same).trans qAnchor.symm)) same
  have size : (sourceNames f).card = (anchored f).card := projected ▸ Finset.card_image_of_injOn injective
  have total : (anchored f).card + (unanchored f).card = (occurrences f).card :=
    Finset.card_filter_add_card_filter_not (s := occurrences f) (fun p => p.1 = anchor f p.2)
  simp only [copyRows,copyPairs,List.length_map,Finset.length_toList]
  omega

theorem sourceNames_le_copyRows_of_partners (f : CNF Nat)
    (partners : ∀ p ∈ occurrences f, ∃ q ∈ occurrences f, q.1 ≠ p.1 ∧ q.2 = p.2) :
    (sourceNames f).card ≤ (copyRows f).length := by
  classical
  have covered : sourceNames f ⊆ (unanchored f).image Prod.snd := by
    intro v hv
    obtain ⟨q,hq,other,same⟩ := partners (anchor f v,v) (anchor_mem hv)
    exact Finset.mem_image.mpr ⟨q,Finset.mem_filter.mpr
      ⟨hq,by simpa only [same] using other⟩,same⟩
  rw [copyRows,copyPairs,List.length_map,List.length_map,Finset.length_toList]
  exact (Finset.card_le_card covered).trans Finset.card_image_le

theorem compact_period_rows (f : CNF Nat) (shape : ConsequenceClosure.UniformTernary f) :
    (GuardBasis.compact (Periods.saturate (encode f).1 (encode f).2)).length =
      (occurrences f).card - (sourceNames f).card := by
  let projected := Periods.saturate (encode f).1 (encode f).2
  have same (a : Assignment) : (GuardBasis.compact projected).Holds a ↔ (copyRows f).Holds a :=
    (GuardBasis.compact_exact ..).trans ((encoded_saturate_copyConsistent f shape a).trans
      (copyRows_exact f a).symm)
  have zero : projected.Holds (fun _ => 0) :=
    (encoded_saturate_copyConsistent f shape _).mpr ⟨fun _ => 0,fun _ _ _ _ => rfl⟩
  rw [← copyRows_length f]
  exact Nat.le_antisymm (GuardBasis.compact_rowMinimal projected zero _ (fun a => (same a).symm))
    (copyRows_minimal f _ same)

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.compact_period_rows
