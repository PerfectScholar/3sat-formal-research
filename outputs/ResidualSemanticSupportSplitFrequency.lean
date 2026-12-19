import ResidualSemanticSupportSplitRetag

/-! A split chain has exactly one occurrence of each sign of each emitted link. -/
namespace CanonicalResidual.SemanticSupport.SplitRetag

open Cslib Cslib.Logic.PL Cslib.Complexity
open SinglePairPivot (rowCount)

abbrev SplitName := Nat ⊕ (Nat × Nat)

private def links (fresh : Nat → A) (j n : Nat) : List (Literal A) :=
  (List.range' j n).flatMap fun k => [(fresh k,true),(fresh k,false)]

private theorem split_aux_flatten (fresh : Nat → A) (j : Nat) (carry : Literal A) (rest : Clause A) :
    (Clause.splitAux fresh j carry rest).flatten.Perm
      ((carry::rest) ++ links fresh j (rest.length-2)) := by
  fun_induction Clause.splitAux fresh j carry rest with
  | case1 j carry b c d rest ih =>
    have count : (b::c::d::rest).length - 2 = ((c::d::rest).length-2)+1 := by simp
    change ([carry,b,(fresh j,true)] ++ (Clause.splitAux fresh (j+1) (fresh j,false) (c::d::rest)).flatten).Perm _
    rw [count]
    refine (ih.append_left _).trans ?_
    simp only [links,List.range'_succ,List.flatMap_cons,List.cons_append,List.nil_append]
    apply List.Perm.cons
    apply List.Perm.cons
    simpa only [links,List.append_assoc,List.cons_append,List.nil_append] using
      (List.perm_append_comm (l₁ := [(fresh j,true),(fresh j,false)]) (l₂ := c::d::rest)).append_right
        (links fresh (j+1) ((c::d::rest).length-2))
  | case2 j carry rest shorter =>
    have small : rest.length ≤ 2 := by
      rcases rest with _ | ⟨a,_ | ⟨b,_ | ⟨c,tail⟩⟩⟩
      · simp
      · simp
      · simp
      · exact (shorter a b c tail rfl).elim
    simp [Nat.sub_eq_zero_of_le small,links]

theorem split_clause_flatten {A : Type*} (fresh : Nat → A) (r : Clause A) :
    (Clause.split3 fresh 0 r).flatten.Perm
      (r ++ (List.range (r.length-3)).flatMap fun j => [(fresh j,true),(fresh j,false)]) := by
  cases r with
  | nil => simp [Clause.split3]
  | cons x tail =>
    simp only [Clause.split3,List.range_eq_range',List.length_cons]
    exact split_aux_flatten fresh 0 x tail

def coded (name : SplitName ↪ Nat) (i : Nat) (r : Clause Nat) : CNF Nat :=
  (Clause.split3 (fun j => Sum.inr (i,j)) 0 (r.relabel Sum.inl)).map (Clause.relabel name)

def encoded (name : SplitName ↪ Nat) (xs : List (Clause Nat × Nat)) : CNF Nat :=
  xs.flatMap fun p => coded name p.2 p.1

def base (name : SplitName ↪ Nat) (r : Clause Nat) : Clause Nat := r.relabel (name ∘ Sum.inl)

theorem coded_flatten (name : SplitName ↪ Nat) (i : Nat) (r : Clause Nat) :
    (coded name i r).flatten.Perm
      (base name r ++ (List.range (r.length-3)).flatMap fun j =>
        [(name (.inr (i,j)),true),(name (.inr (i,j)),false)]) := by
  have same := (split_clause_flatten (fun j => Sum.inr (i,j)) (r.relabel Sum.inl)).map
    (Prod.map (name : SplitName → Nat) id)
  have relabel : (r.relabel Sum.inl).map (Prod.map (name : SplitName → Nat) id) = base name r := by
    rw [Clause.relabel,base,Clause.relabel,List.map_map]
    apply List.map_congr_left
    rintro ⟨v,b⟩ _
    rfl
  have normalized := same
  rw [List.map_flatten] at normalized
  change (coded name i r).flatten.Perm _ at normalized
  simpa only [List.map_append,relabel,List.map_flatMap,Clause.length_relabel,
    List.map_cons,List.map_nil,Prod.map_apply,id_eq] using normalized

theorem encoded_formula (name : SplitName ↪ Nat) (f : CNF Nat) :
    encoded name f.zipIdx = f.to3CNF.relabel name := by
  unfold encoded coded CNF.to3CNF CNF.relabel
  rw [List.map_flatMap]

private theorem row_le_occurrences (f : CNF Nat) (l : Literal Nat) : rowCount f l ≤ f.flatten.count l := by
  induction f with
  | nil => rfl
  | cons r rows ih =>
    simp only [rowCount,List.countP_cons,List.flatten_cons,List.count_append] at ih ⊢
    by_cases live : l ∈ r
    · have hit := List.count_pos_iff.mpr live
      rw [ite_eq_left (List.contains_iff_mem.mpr live)]
      omega
    · rw [ite_eq_right (fun h => live (List.contains_iff_mem.mp h))]
      omega

private theorem count_pair_rows (name : SplitName ↪ Nat) (i p q : Nat) (b : Bool) (js : List Nat) :
    (js.flatMap fun j => [(name (.inr (i,j)),true),(name (.inr (i,j)),false)]).count (name (.inr (p,q)),b) =
      if i=p then js.count q else 0 := by
  induction js with
  | nil => by_cases h : i=p <;> simp [h]
  | cons j js ih =>
    have nameEq : name (.inr (i,j)) = name (.inr (p,q)) ↔ i=p ∧ j=q := by
      simp only [name.injective.eq_iff,Sum.inr.injEq,Prod.mk.injEq]
    have head : [(name (.inr (i,j)),true),(name (.inr (i,j)),false)].count (name (.inr (p,q)),b) =
        if i=p ∧ j=q then 1 else 0 := by
      cases b <;> simp [List.count_cons,nameEq,beq_iff_eq]
    rw [List.flatMap_cons,List.count_append,ih,head,List.count_cons]
    by_cases same : i=p <;> by_cases pos : j=q <;> simp [same,pos,Nat.add_comm]

private theorem count_coded (name : SplitName ↪ Nat) (i p q : Nat) (b : Bool) (r : Clause Nat) :
    (coded name i r).flatten.count (name (.inr (p,q)),b) =
      if i=p ∧ q < r.length-3 then 1 else 0 := by
  have off : (name (.inr (p,q)),b) ∉ base name r := by
    intro h
    obtain ⟨⟨v,s⟩,_,eq⟩ := List.mem_map.mp h
    have bad : (Sum.inl v : SplitName) = Sum.inr (p,q) := name.injective (Prod.mk.inj eq).1
    cases bad
  have none := List.count_eq_zero_of_not_mem off
  rw [(coded_flatten name i r).count_eq,List.count_append,none,Nat.zero_add,count_pair_rows]
  by_cases same : i=p
  · simp only [same,true_and,ite_true]
    by_cases live : q < r.length-3
    · simp [live]
    · have missing : q ∉ List.range (r.length-3) := fun h => live (List.mem_range.mp h)
      simp [live,List.count_eq_zero_of_not_mem missing]
  · simp [same]

private theorem count_encoded_le (name : SplitName ↪ Nat) (xs : List (Clause Nat × Nat)) (i j : Nat) (b : Bool) :
    (encoded name xs).flatten.count (name (.inr (i,j)),b) ≤ (xs.map Prod.snd).count i := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    simp only [encoded,List.flatMap_cons,List.flatten_append,List.count_append,List.map_cons,List.count_cons]
    change (coded name p.2 p.1).flatten.count (name (.inr (i,j)),b) +
      (encoded name xs).flatten.count (name (.inr (i,j)),b) ≤ (xs.map Prod.snd).count i + (if p.2 == i then 1 else 0)
    rw [count_coded]
    by_cases h : p.2=i
    · simp only [h,true_and,beq_self_eq_true,ite_true]
      split <;> omega
    · simpa [h] using ih

theorem split_aux_rowCount (name : SplitName ↪ Nat) (s : CNF Nat) (i j : Nat) (r : Clause Nat)
    (atI : s[i]? = some r) (live : j < r.length-3) (b : Bool) :
    rowCount (s.to3CNF.relabel name) (name (.inr (i,j)),b) = 1 := by
  let l : Literal Nat := (name (.inr (i,j)),b)
  have up : rowCount (encoded name s.zipIdx) l ≤ 1 :=
    (row_le_occurrences _ _).trans ((count_encoded_le name _ i j b).trans
      ((List.nodup_iff_count.mp (List.nodup_zipIdx_map_snd s)) i))
  have found : l ∈ (coded name i r).flatten := by
    apply List.count_pos_iff.mp
    change 0 < (coded name i r).flatten.count (name (.inr (i,j)),b)
    simp [count_coded,live]
  obtain ⟨q,hq,hit⟩ := List.mem_flatten.mp found
  have row : q ∈ encoded name s.zipIdx :=
    List.mem_flatMap.mpr ⟨(r,i),List.mem_zipIdx_iff_getElem?.mpr atI,hq⟩
  have low : 0 < rowCount (encoded name s.zipIdx) l :=
    List.countP_pos_iff.mpr ⟨q,row,List.contains_iff_mem.mpr hit⟩
  rw [← encoded_formula]
  exact Nat.le_antisymm up low

private theorem original_encoded (name : SplitName ↪ Nat) (xs : List (Clause Nat × Nat)) (v : Nat) (b : Bool) :
    rowCount (xs.map Prod.fst) (v,b) ≤ rowCount (encoded name xs) (name (.inl v),b) := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    have localBound : (if p.1.contains (v,b) then 1 else 0) ≤ rowCount (coded name p.2 p.1) (name (.inl v),b) := by
      split
      · rename_i yes
        have point : (name (.inl v),b) ∈ base name p.1 :=
          List.mem_map_of_mem (f := Prod.map (name ∘ Sum.inl) id) (List.contains_iff_mem.mp yes)
        have found := (coded_flatten name p.2 p.1).mem_iff.mpr (List.mem_append_left _ point)
        obtain ⟨r,hr,hl⟩ := List.mem_flatten.mp found
        exact List.one_le_countP_iff.mpr ⟨r,hr,List.contains_iff_mem.mpr hl⟩
      · exact Nat.zero_le _
    simp only [encoded,List.flatMap_cons,List.map_cons,rowCount,List.countP_cons,List.countP_append]
    rw [Nat.add_comm]
    exact Nat.add_le_add localBound ih

theorem split_original_rowCount (name : SplitName ↪ Nat) (s : CNF Nat) (v : Nat) (b : Bool) :
    rowCount s (v,b) ≤ rowCount (s.to3CNF.relabel name) (name (.inl v),b) := by
  have h := original_encoded name s.zipIdx v b
  rw [List.zipIdx_map_fst,encoded_formula] at h
  exact h

theorem rowCount_scrambled {f g : CNF Nat} (rel : SplitAlign.Scrambled f g) (l : Literal Nat) :
    rowCount f l = rowCount g l := by
  obtain ⟨middle,outer,inner⟩ := rel
  have first := outer.countP_eq (·.contains l)
  have last : rowCount middle l = rowCount g l := by
    clear first outer f
    induction inner with
    | nil => rfl
    | @cons r s rs ss h tail ih =>
      have same : r.contains l = s.contains l := Bool.eq_iff_iff.mpr
        (List.contains_iff_mem.trans (h.mem_iff.trans List.contains_iff_mem.symm))
      simp only [rowCount,List.countP_cons,same] at ih ⊢
      rw [ih]
  exact first.trans last

theorem marked_scrambled_link {f s : CNF Nat} (name : SplitName ↪ Nat)
    (rel : SplitAlign.Scrambled f (s.to3CNF.relabel name)) {i j : Nat} {r : Clause Nat}
    (atI : s[i]? = some r) (live : j < r.length-3) : marked f (name (.inr (i,j))) = true := by
  simp [marked,rowCount_scrambled rel,split_aux_rowCount name s i j r atI live]

theorem not_marked_scrambled_original {f s : CNF Nat} (name : SplitName ↪ Nat)
    (rel : SplitAlign.Scrambled f (s.to3CNF.relabel name)) (v : Nat) (b : Bool)
    (frequent : 2 ≤ rowCount s (v,b)) : marked f (name (.inl v)) = false := by
  have h := frequent.trans ((split_original_rowCount name s v b).trans_eq (rowCount_scrambled rel _).symm)
  have ne : rowCount f (name (.inl v),b) ≠ 1 := by omega
  cases b <;> simp [marked,ne]

private theorem exclude_mem_eq {B : Finset Nat} {c : Bool} {a : Nat → Bool}
    (h : parityOn B a ≠ c) : Clause.exclude B a ∈ CNF.parityOnEq B c := by
  let A := B.filter fun v => a v = true
  have agrees (v : Nat) (hv : v ∈ B) : decide (v ∈ A) = a v := by
    cases hb : a v <;> simp [A,hv,hb]
  have wrong : parityOn B (fun v => decide (v ∈ A)) ≠ c := (parityOn_congr agrees).trans_ne h
  apply List.mem_map.mpr
  refine ⟨A,Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),wrong⟩),?_⟩
  unfold Clause.exclude
  apply List.map_congr_left
  intro v used
  change (v,!(decide (v ∈ A))) = (v,!a v)
  rw [agrees v (Finset.mem_toList.mp used)]

theorem parity_block_frequent (B : Finset Nat) (c : Bool) (v : Nat) (hv : v ∈ B)
    (wide : 3 ≤ B.card) (b : Bool) : 2 ≤ rowCount (CNF.parityOnEq B c) (v,b) := by
  have big : 1 < (B.erase v).card := by have eq := Finset.card_erase_add_one hv; omega
  obtain ⟨x,hx,y,hy,apart⟩ := Finset.one_lt_card.mp big
  have hxne := (Finset.mem_erase.mp hx).1
  have hyne := (Finset.mem_erase.mp hy).1
  have xIn := (Finset.mem_erase.mp hx).2
  have yIn := (Finset.mem_erase.mp hy).2
  let u : Nat → Bool := fun n => (n == v) && !b
  let a := if parityOn B u = !c then u else Function.update u x (!u x)
  have pa : parityOn B a = !c := by
    unfold a
    by_cases same : parityOn B u = !c
    · simp [same]
    · rw [ite_eq_right same,parityOn_update_not xIn]
      cases hc : c <;> cases hs : parityOn B u <;> simp_all
  have av : a v = !b := by
    unfold a
    split <;> simp [u,Function.update_of_ne hxne.symm]
  let flipped := Function.update a x (!a x)
  let d := Function.update flipped y (!flipped y)
  have pd : parityOn B d = !c := by
    rw [show d = Function.update flipped y (!flipped y) from rfl,parityOn_update_not yIn]
    rw [show flipped = Function.update a x (!a x) from rfl,parityOn_update_not xIn,pa]
    simp
  have dv : d v = !b := by simp [d,flipped,Function.update_of_ne hxne.symm,Function.update_of_ne hyne.symm,av]
  have dx : d x = !a x := by simp [d,flipped,Function.update_of_ne apart]
  have off : (!c) ≠ c := by cases c <;> decide
  let r := Clause.exclude B a
  let s := Clause.exclude B d
  have hr : r ∈ CNF.parityOnEq B c := exclude_mem_eq (pa.trans_ne off)
  have hs : s ∈ CNF.parityOnEq B c := exclude_mem_eq (pd.trans_ne off)
  have different : r ≠ s := by
    intro equal
    have first : (x,!a x) ∈ r := Clause.mem_exclude.mpr ⟨xIn,rfl⟩
    have last := (Clause.mem_exclude.mp (equal ▸ first : (x,!a x) ∈ s)).2
    change (!a x) = (!d x) at last
    rw [dx] at last
    cases h : a x <;> simp_all
  let kept := (CNF.parityOnEq B c).filter (·.contains (v,b))
  have rKept : r ∈ kept := List.mem_filter.mpr ⟨hr,List.contains_iff_mem.mpr
    (Clause.mem_exclude.mpr ⟨hv,by simp [av]⟩)⟩
  have sKept : s ∈ kept := List.mem_filter.mpr ⟨hs,List.contains_iff_mem.mpr
    (Clause.mem_exclude.mpr ⟨hv,by simp [dv]⟩)⟩
  unfold rowCount
  rw [List.countP_eq_length_filter]
  change 2 ≤ kept.length
  by_contra h
  have one : kept.length = 1 := by have positive := List.length_pos_of_mem rKept; omega
  obtain ⟨w,eq⟩ := List.length_eq_one_iff.mp one
  rw [eq] at rKept sKept
  exact different ((List.mem_singleton.mp rKept).trans (List.mem_singleton.mp sKept).symm)

theorem not_marked_parity_port {f s : CNF Nat} (name : SplitName ↪ Nat)
    (rel : SplitAlign.Scrambled f (s.to3CNF.relabel name)) (B : Finset Nat) (c : Bool)
    (included : (CNF.parityOnEq B c).Sublist s) (wide : 3 ≤ B.card) {v : Nat} (hv : v ∈ B) :
    marked f (name (.inl v)) = false := by
  apply not_marked_scrambled_original name rel v false
  exact (parity_block_frequent B c v hv wide false).trans
    (included.countP_le (p := fun r : Clause Nat => r.contains (v,false)))

theorem scrambled_row {f g : CNF Nat} (rel : SplitAlign.Scrambled f g) {r : Clause Nat} (hr : r ∈ g) :
    ∃ q ∈ f, q.Perm r := by
  have transfer {a b : CNF Nat} (h : List.Forall₂ List.Perm a b) :
      ∀ r ∈ b, ∃ q ∈ a, q.Perm r := by
    induction h with
    | nil => simp
    | @cons l m ls ms head tail ih =>
      intro r hr
      rcases List.mem_cons.mp hr with rfl | rest
      · exact ⟨l,List.mem_cons_self,head⟩
      · obtain ⟨q,hq,perm⟩ := ih r rest
        exact ⟨q,List.mem_cons_of_mem _ hq,perm⟩
  obtain ⟨middle,outer,inner⟩ := rel
  obtain ⟨q,hq,perm⟩ := transfer inner r hr
  exact ⟨q,outer.mem_iff.mpr hq,perm⟩

theorem owner_of_row {f : CNF Nat} {r : Clause Nat} {v : Nat}
    (freq : rowCount f (v,true) = 1) (hr : r ∈ f) (hit : (v,true) ∈ r) : ∃ i, owner f v = some (r,i) := by
  obtain ⟨i,inside,atRow⟩ := List.mem_iff_getElem.mp hr
  let keep := f.zipIdx.filter fun p => p.1.contains (v,true)
  have listed : (r,i) ∈ keep := List.mem_filter.mpr
    ⟨List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_some_iff.mpr ⟨inside,atRow⟩),List.contains_iff_mem.mpr hit⟩
  have one : keep.length = 1 := by
    have eq : f.zipIdx.countP (fun p => p.1.contains (v,true)) = rowCount f (v,true) := by
      calc
        _ = (f.zipIdx.map Prod.fst).countP (·.contains (v,true)) := List.countP_map.symm
        _ = _ := by rw [List.zipIdx_map_fst]; rfl
    change (f.zipIdx.filter (fun p => p.1.contains (v,true))).length = 1
    rw [← List.countP_eq_length_filter]
    exact eq.trans freq
  obtain ⟨p,hp⟩ := List.length_eq_one_iff.mp one
  have same : (r,i) = p := List.mem_singleton.mp (hp ▸ listed)
  refine ⟨i,?_⟩
  rw [owner,← List.head?_filter]
  change keep.head? = _
  rw [hp,← same]
  rfl

private theorem parent_from_row {f : CNF Nat} {r q : Clause Nat} {v : Nat} {p : Option Nat}
    (freq : rowCount f (v,true) = 1) (hr : r ∈ f) (perm : r.Perm q) (yes : (v,true) ∈ q)
    (negative : q.filter (fun l => (l.2 == false) && marked f l.1) = p.toList.map (·,false)) :
    parent f v = p := by
  obtain ⟨i,read⟩ := owner_of_row freq hr (perm.mem_iff.mpr yes)
  have listed := perm.filter (fun l => (l.2 == false) && marked f l.1)
  rw [negative] at listed
  have same : r.filter (fun l => (l.2 == false) && marked f l.1) = p.toList.map (·,false) := by
    cases p with
    | none => exact (List.Perm.nil_eq listed.symm).symm
    | some w => exact List.perm_singleton.mp listed
  simp only [parent,read,Option.bind_some,readLink,← List.head?_filter,same]
  cases p <;> rfl

private theorem emits_tail (i d k : Nat) (rest : Clause Nat) (live : k < rest.length-2) :
    ∃ l ∈ rest, [(Sum.inr (i,d+k),false),(Sum.inl l.1,l.2),(Sum.inr (i,d+k+1),true)] ∈
      Clause.splitAux (fun j => Sum.inr (i,j)) (d+1) (Sum.inr (i,d),false) (rest.relabel Sum.inl) := by
  induction k generalizing d rest with
  | zero =>
    rcases rest with _ | ⟨a,_ | ⟨b,_ | ⟨c,tail⟩⟩⟩ <;> simp only [List.length_nil,List.length_cons] at live
    all_goals try omega
    exact ⟨a,List.mem_cons_self,List.mem_cons_self⟩
  | succ k ih =>
    rcases rest with _ | ⟨a,_ | ⟨b,_ | ⟨c,tail⟩⟩⟩ <;> simp only [List.length_nil,List.length_cons] at live
    all_goals try omega
    have smaller : k < (b::c::tail).length-2 := by simp; omega
    obtain ⟨l,hl,whereRow⟩ := ih (d+1) (b::c::tail) smaller
    have eq : d+1+k=d+(k+1) := by omega
    rw [eq] at whereRow
    exact ⟨l,List.mem_cons_of_mem _ hl,List.mem_cons_of_mem _ whereRow⟩

theorem parent_scrambled_link {f s : CNF Nat} (name : SplitName ↪ Nat)
    (rel : SplitAlign.Scrambled f (s.to3CNF.relabel name))
    (frequent : ∀ v ∈ s.vars, ∃ b, 2 ≤ rowCount s (v,b))
    {i j : Nat} {r : Clause Nat} (atI : s[i]? = some r) (live : j < r.length-3) :
    parent f (name (.inr (i,j))) =
      if j = 0 then none else some (name (.inr (i,j-1))) := by
  have atRow : (r,i) ∈ s.zipIdx := List.mem_zipIdx_iff_getElem?.mpr atI
  have inS : r ∈ s := by
    have known := List.mem_map_of_mem (f := Prod.fst) atRow
    rw [List.zipIdx_map_fst] at known
    exact known
  have unmarked (l : Literal Nat) (hl : l ∈ r) : marked f (name (.inl l.1)) = false := by
    obtain ⟨b,hb⟩ := frequent l.1 (CNF.mem_vars.mpr ⟨r,inS,l.2,hl⟩)
    exact not_marked_scrambled_original name rel _ _ hb
  have liftRow {q : Clause SplitName}
      (hq : q ∈ Clause.split3 (fun j => Sum.inr (i,j)) 0 (r.relabel Sum.inl)) :
      ∃ p ∈ f, p.Perm (q.relabel name) := by
    apply scrambled_row rel
    rw [← encoded_formula]
    exact List.mem_flatMap.mpr ⟨(r,i),atRow,List.mem_map_of_mem hq⟩
  have freq : rowCount f (name (.inr (i,j)),true) = 1 :=
    (rowCount_scrambled rel _).trans (split_aux_rowCount name s i j r atI live true)
  cases j with
  | zero =>
    rcases r with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,tail⟩⟩⟩⟩ <;> simp only [List.length_cons,List.length_nil] at live
    all_goals try omega
    let q : Clause SplitName := [(Sum.inl a.1,a.2),(Sum.inl b.1,b.2),(Sum.inr (i,0),true)]
    obtain ⟨p,hp,hperm⟩ := liftRow (q := q) List.mem_cons_self
    rw [ite_eq_left rfl]
    apply parent_from_row freq hp hperm (by simp [q,Clause.relabel])
    simp [q,Clause.relabel,unmarked a List.mem_cons_self,unmarked b (by simp)]
  | succ k =>
    rcases r with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,tail⟩⟩⟩⟩ <;> simp only [List.length_cons,List.length_nil] at live
    all_goals try omega
    have fits : k < (c::d::tail).length-2 := by simp; omega
    obtain ⟨l,hl,found⟩ := emits_tail i 0 k (c::d::tail) fits
    simp only [Nat.zero_add] at found
    let q : Clause SplitName := [(Sum.inr (i,k),false),(Sum.inl l.1,l.2),(Sum.inr (i,k+1),true)]
    have whereRow : q ∈ Clause.split3 (fun j => Sum.inr (i,j)) 0 (Clause.relabel Sum.inl (a::b::c::d::tail)) :=
      List.mem_cons_of_mem _ found
    obtain ⟨p,hp,hperm⟩ := liftRow whereRow
    have prev : marked f (name (.inr (i,k))) = true := marked_scrambled_link name rel atI (by
      simp only [List.length_cons]
      omega)
    simp only [Nat.succ_ne_zero,ite_false,Nat.succ_sub_one]
    apply parent_from_row freq hp hperm (by simp [q,Clause.relabel])
    simp [q,Clause.relabel,prev,unmarked l (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hl))]

theorem trace_scrambled_link {f s : CNF Nat} (name : SplitName ↪ Nat)
    (rel : SplitAlign.Scrambled f (s.to3CNF.relabel name))
    (frequent : ∀ v ∈ s.vars, ∃ b, 2 ≤ rowCount s (v,b))
    {i j : Nat} {r : Clause Nat} (atI : s[i]? = some r) (live : j < r.length-3) :
    trace f (name (.inr (i,j))) = (name (.inr (i,0)),j) := by
  have root := parent_scrambled_link name rel frequent (j := 0) atI (by omega)
  have back (k : Nat) (below : k < j) : parent f (name (.inr (i,k+1))) = some (name (.inr (i,k))) := by
    simpa using parent_scrambled_link name rel frequent (j := k+1) atI (by omega)
  have lengthBound (xs : List (Clause Nat × Nat)) (h : (r,i) ∈ xs) :
      (coded name i r).length ≤ (encoded name xs).length := by
    induction xs with
    | nil => simp at h
    | cons p ps ih =>
      simp only [encoded,List.flatMap_cons,List.length_append]
      rcases List.mem_cons.mp h with rfl | rest
      · exact Nat.le_add_right _ _
      · exact (ih rest).trans (Nat.le_add_left _ _)
  have total := lengthBound s.zipIdx (List.mem_zipIdx_iff_getElem?.mpr atI)
  rw [encoded_formula] at total
  have size : (coded name i r).length = max 1 (r.length-2) := by
    simp [coded,Clause.length_split3]
  rw [size] at total
  have lengthEq : f.length = (s.to3CNF.relabel name).length := by
    obtain ⟨mid,outer,inner⟩ := rel
    exact outer.length_eq.trans inner.length_eq
  exact trace_chain f (fun j => name (.inr (i,j))) j (by simpa using root) back (by omega)

theorem label_scrambled_link {f s : CNF Nat} (name : SplitName ↪ Nat)
    (rel : SplitAlign.Scrambled f (s.to3CNF.relabel name))
    (frequent : ∀ v ∈ s.vars, ∃ b, 2 ≤ rowCount s (v,b))
    {i j : Nat} {r : Clause Nat} (atI : s[i]? = some r) (live : j < r.length-3) :
    label f (name (.inr (i,j))) = 2*Nat.pair (rank f (rootIndex f (name (.inr (i,0))))) j+1 := by
  simp [label,marked_scrambled_link name rel atI live,trace_scrambled_link name rel frequent atI live]

end CanonicalResidual.SemanticSupport.SplitRetag
