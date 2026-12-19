import ResidualSemanticSupportSplitFrequency

/-! Recover the bijection between source clauses with split links and observed path starts. -/
namespace CanonicalResidual.SemanticSupport.SplitRetag

open Cslib.Logic.PL
open SinglePairPivot (rowCount)

def Separated (s : CNF Nat) : Prop := ∀ v ∈ s.vars, ∃ b, 2 ≤ rowCount s (v,b)

abbrev SourceRow := Clause Nat × Nat

def wideRows (s : CNF Nat) : List SourceRow := s.zipIdx.filter fun p => decide (3 < p.1.length)

def rootOf (f : CNF Nat) (name : SplitName ↪ Nat) (p : SourceRow) : Nat :=
  rootIndex f (name (.inr (p.2,0)))

theorem mem_wideRows {s : CNF Nat} {p : SourceRow} :
    p ∈ wideRows s ↔ s[p.2]? = some p.1 ∧ 3 < p.1.length := by
  cases p
  simp only [wideRows,List.mem_filter,List.mem_zipIdx_iff_getElem?,decide_eq_true_eq]

theorem coded_literal (name : SplitName ↪ Nat) (p : SourceRow) (l : Literal Nat)
    (h : l ∈ (coded name p.2 p.1).flatten) :
    (∃ v, (v,l.2) ∈ p.1 ∧ l.1 = name (.inl v)) ∨ ∃ j < p.1.length-3, l.1 = name (.inr (p.2,j)) := by
  rcases List.mem_append.mp ((coded_flatten name p.2 p.1).mem_iff.mp h) with old | aux
  · obtain ⟨⟨v,b⟩,found,eq⟩ := List.mem_map.mp old
    obtain ⟨hn,hb⟩ := Prod.mk.inj eq
    exact Or.inl ⟨v,hb ▸ found,hn.symm⟩
  · obtain ⟨j,hj,found⟩ := List.mem_flatMap.mp aux
    have same : l.1 = name (.inr (p.2,j)) := by
      rcases List.mem_cons.mp found with h | h
      · exact congrArg Prod.fst h
      · exact congrArg Prod.fst (List.mem_singleton.mp h)
    exact Or.inr ⟨j,List.mem_range.mp hj,same⟩

private theorem forall₂_forward {f g : CNF Nat} (rel : List.Forall₂ List.Perm f g) :
    ∀ r ∈ f, ∃ q ∈ g, r.Perm q := by
  induction rel with
  | nil => simp
  | @cons r q rs qs same rel ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | h
    · exact ⟨q,List.mem_cons_self,same⟩
    · obtain ⟨b,hb,perm⟩ := ih a h
      exact ⟨b,List.mem_cons_of_mem _ hb,perm⟩

theorem scrambled_row_forward {f g : CNF Nat} (rel : SplitAlign.Scrambled f g) {r : Clause Nat} (hr : r ∈ f) :
    ∃ q ∈ g, r.Perm q := by
  obtain ⟨middle,outer,inner⟩ := rel
  exact forall₂_forward inner r (outer.mem_iff.mp hr)

theorem source_of_row {f s : CNF Nat} {name : SplitName ↪ Nat}
    (rel : SplitAlign.Scrambled f (s.to3CNF.relabel name)) {r : Clause Nat} (hr : r ∈ f) :
    ∃ p ∈ s.zipIdx, ∀ l ∈ r, l ∈ (coded name p.2 p.1).flatten := by
  obtain ⟨q,hq,same⟩ := scrambled_row_forward rel hr
  rw [← encoded_formula] at hq
  obtain ⟨p,used,inside⟩ := List.mem_flatMap.mp hq
  exact ⟨p,used,fun l hl => List.mem_flatten.mpr ⟨q,inside,same.mem_iff.mp hl⟩⟩

theorem old_or_link {f s : CNF Nat} {name : SplitName ↪ Nat}
    (rel : SplitAlign.Scrambled f (s.to3CNF.relabel name)) {v : Nat} (live : v ∈ f.vars) :
    (∃ w ∈ s.vars, v = name (.inl w)) ∨
      ∃ p ∈ s.zipIdx, ∃ j < p.1.length-3, v = name (.inr (p.2,j)) := by
  obtain ⟨r,hr,b,used⟩ := CNF.mem_vars.mp live
  obtain ⟨p,hp,inside⟩ := source_of_row rel hr
  rcases coded_literal name p (v,b) (inside _ used) with old | aux
  · obtain ⟨w,belongs,same⟩ := old
    have visit := List.mem_map_of_mem (f := Prod.fst) hp
    rw [List.zipIdx_map_fst] at visit
    exact Or.inl ⟨w,CNF.mem_vars.mpr ⟨p.1,visit,b,belongs⟩,same⟩
  · obtain ⟨j,part,same⟩ := aux
    exact Or.inr ⟨p,hp,j,part,same⟩

theorem marked_classifies {f s : CNF Nat} {name : SplitName ↪ Nat}
    (rel : SplitAlign.Scrambled f (s.to3CNF.relabel name)) (sep : Separated s)
    {v : Nat} (live : v ∈ f.vars) (enabled : marked f v = true) :
    ∃ p ∈ s.zipIdx, ∃ j < p.1.length-3, v = name (.inr (p.2,j)) := by
  rcases old_or_link rel live with h | h
  · obtain ⟨w,hw,rfl⟩ := h
    obtain ⟨b,twice⟩ := sep w hw
    have no := not_marked_scrambled_original name rel w b twice
    simp [no] at enabled
  · exact h

private theorem starts_member {f : CNF Nat} {i : Nat} : i ∈ starts f ↔
    ∃ r, f[i]? = some r ∧ isStart f r = true := by
  simp only [starts,List.mem_map,List.mem_filter,Prod.exists,List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨r,j,⟨hj,good⟩,rfl⟩
    exact ⟨r,hj,good⟩
  · rintro ⟨r,hr,good⟩
    exact ⟨r,i,⟨hr,good⟩,rfl⟩

theorem root_owner {f s : CNF Nat} {name : SplitName ↪ Nat}
    (rel : SplitAlign.Scrambled f (s.to3CNF.relabel name)) (sep : Separated s)
    {p : SourceRow} (wide : p ∈ wideRows s) :
    ∃ r, owner f (name (.inr (p.2,0))) = some (r,rootOf f name p) ∧
      r ∈ f ∧ (name (.inr (p.2,0)),true) ∈ r ∧ isStart f r = true := by
  let v := name (.inr (p.2,0))
  obtain ⟨atRow,long⟩ := mem_wideRows.mp wide
  have live : 0 < p.1.length-3 := by omega
  have count : rowCount f (v,true) = 1 :=
    (rowCount_scrambled rel _).trans (split_aux_rowCount name s p.2 0 p.1 atRow live true)
  have existsRow : 0 < rowCount f (v,true) := by rw [count]; decide
  obtain ⟨r,hr,pos⟩ := List.countP_pos_iff.mp existsRow
  have yes := List.contains_iff_mem.mp pos
  obtain ⟨j,hj⟩ := owner_of_row count hr yes
  have index : rootOf f name p = j := by simp [rootOf,rootIndex,v,hj]
  have no : readLink f false r = none := by
    have eq := parent_scrambled_link name rel sep (j := 0) atRow live
    simpa [parent,v,hj] using eq
  have someMark : (readLink f true r).isSome = true := by
    have selected := marked_scrambled_link name rel atRow live
    have hfind := (List.find?_isSome (p := fun l : Literal Nat => (l.2 == true) && marked f l.1)).mpr
      ⟨(v,true),yes,by simp [v,selected]⟩
    simpa [readLink] using hfind
  exact ⟨r,index ▸ hj,hr,yes,by simp [isStart,someMark,no]⟩

theorem root_member {f s : CNF Nat} {name : SplitName ↪ Nat}
    (rel : SplitAlign.Scrambled f (s.to3CNF.relabel name)) (sep : Separated s)
    {p : SourceRow} (wide : p ∈ wideRows s) : rootOf f name p ∈ starts f := by
  obtain ⟨r,own,_,_,good⟩ := root_owner rel sep wide
  exact starts_member.mpr ⟨r,List.mem_zipIdx_iff_getElem?.mp (List.mem_of_find?_eq_some own),good⟩

theorem start_has_source {f s : CNF Nat} {name : SplitName ↪ Nat}
    (rel : SplitAlign.Scrambled f (s.to3CNF.relabel name)) (sep : Separated s)
    {i : Nat} (hi : i ∈ starts f) : ∃ p ∈ wideRows s, rootOf f name p = i := by
  obtain ⟨r,atRow,root⟩ := starts_member.mp hi
  obtain ⟨index,eq⟩ := List.getElem?_eq_some_iff.mp atRow
  have hr : r ∈ f := eq ▸ List.getElem_mem index
  have pos := (Bool.and_eq_true_iff.mp root).1
  have neg := (Bool.and_eq_true_iff.mp root).2
  let test := fun l : Literal Nat => (l.2 == true) && marked f l.1
  have find : (r.find? test).isSome = true := by simpa [readLink,test] using pos
  obtain ⟨l,hl,tag⟩ := List.find?_isSome.mp find
  have sign : l.2 = true := by simpa using (Bool.and_eq_true_iff.mp tag).1
  obtain ⟨p,hp,j,live,same⟩ := marked_classifies rel sep (CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩)
    (Bool.and_eq_true_iff.mp tag).2
  have source : s[p.2]? = some p.1 := List.mem_zipIdx_iff_getElem?.mp hp
  have freq : rowCount f (l.1,true) = 1 := by
    rw [same,rowCount_scrambled rel,split_aux_rowCount name s p.2 j p.1 source live]
  have yes : (l.1,true) ∈ r := by rw [← sign]; exact hl
  obtain ⟨k,hk⟩ := owner_of_row freq hr yes
  have atK : f[k]? = some r := List.mem_zipIdx_iff_getElem?.mp (List.mem_of_find?_eq_some hk)
  have one : i = k := by
    by_contra different
    have needle (j : Nat) (h : f[j]? = some r) : (r,j) ∈ f.zipIdx.filter (fun p => p.1.contains (l.1,true)) :=
      List.mem_filter.mpr ⟨List.mem_zipIdx_iff_getElem?.mpr h,List.contains_iff_mem.mpr yes⟩
    let entries := f.zipIdx.filter (fun p => p.1.contains (l.1,true))
    have amount : entries.length = 1 := by
      dsimp only [entries]
      rw [← List.countP_eq_length_filter]
      calc
        _ = (f.zipIdx.map Prod.fst).countP (·.contains (l.1,true)) := List.countP_map.symm
        _ = 1 := by rw [List.zipIdx_map_fst]; exact freq
    obtain ⟨x,solo⟩ := List.length_eq_one_iff.mp amount
    have atI' : (r,i) ∈ entries := needle i atRow
    have atK' : (r,k) ∈ entries := needle k atK
    rw [solo] at atI' atK'
    exact different (congrArg Prod.snd ((List.mem_singleton.mp atI').trans (List.mem_singleton.mp atK').symm))
  have down : parent f l.1 = none := by
    have none : readLink f false r = none := by cases h : readLink f false r <;> simp [h] at neg ⊢
    simp [parent,hk,none]
  have zero : j = 0 := by
    rw [same,parent_scrambled_link name rel sep source live] at down
    by_contra jn
    simp [jn] at down
  refine ⟨p,mem_wideRows.mpr ⟨source,by omega⟩,?_⟩
  have h := zero ▸ same
  simp [rootOf,rootIndex,← h,hk,one]

theorem root_injective {f s : CNF Nat} {name : SplitName ↪ Nat}
    (rel : SplitAlign.Scrambled f (s.to3CNF.relabel name)) (sep : Separated s)
    {p q : SourceRow} (hp : p ∈ wideRows s) (hq : q ∈ wideRows s)
    (indices : rootOf f name p = rootOf f name q) : p = q := by
  obtain ⟨r,hr,visit,tagR,_⟩ := root_owner rel sep hp
  obtain ⟨u,hu,_,tagU,_⟩ := root_owner rel sep hq
  have atR : f[rootOf f name p]? = some r := List.mem_zipIdx_iff_getElem?.mp (List.mem_of_find?_eq_some hr)
  have atU : f[rootOf f name q]? = some u := List.mem_zipIdx_iff_getElem?.mp (List.mem_of_find?_eq_some hu)
  have equal : r = u := Option.some.inj (atR.symm.trans (indices.symm ▸ atU))
  obtain ⟨orig,_,contains⟩ := source_of_row rel visit
  have sameIndex (j : Nat) (found : (name (.inr (j,0)),true) ∈ r) : j = orig.2 := by
    rcases coded_literal name orig _ (contains _ found) with old | aux
    · obtain ⟨x,_,contrary⟩ := old
      cases name.injective contrary
    · obtain ⟨k,_,same⟩ := aux
      exact congrArg Prod.fst (Sum.inr.inj (name.injective same))
  have secondEq := (sameIndex p.2 tagR).trans (sameIndex q.2 (equal.symm ▸ tagU)).symm
  have firstEq := Option.some.inj ((mem_wideRows.mp hp).1.symm.trans (secondEq.symm ▸ (mem_wideRows.mp hq).1))
  exact Prod.ext firstEq secondEq

end CanonicalResidual.SemanticSupport.SplitRetag
