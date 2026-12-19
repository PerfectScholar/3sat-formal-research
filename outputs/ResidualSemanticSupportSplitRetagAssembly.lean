import ResidualSemanticSupportSplitRetagRoots
import ResidualSemanticSupportSplitRetagNative

/-! Reindex the source clauses by the recovered order of their path starts. -/
namespace CanonicalResidual.SemanticSupport.SplitRetag

open Cslib Cslib.Logic.PL Cslib.Complexity
open SinglePairPivot (rowCount)

private theorem starts_sublist (f : CNF Nat) : (starts f).Sublist (List.range f.length) := by
  have h := (List.filter_sublist (p := fun p : Clause Nat × Nat => isStart f p.1) (l := f.zipIdx)).map Prod.snd
  simpa only [starts,List.zipIdx_map_snd,← List.range_eq_range'] using h

private theorem prefix_index {xs : List Nat} (unique : xs.Nodup) {i a : Nat} (atI : xs[i]? = some a) :
    (xs.takeWhile (· != a)).length = i := by
  induction xs generalizing i with
  | nil => simp at atI
  | cons x xs ih =>
    cases i with
    | zero =>
      have eq : x = a := Option.some.inj atI
      simp [eq]
    | succ i =>
      have atTail : xs[i]? = some a := atI
      have used : a ∈ xs := List.mem_iff_getElem?.mpr ⟨i,atTail⟩
      have different : x ≠ a := fun e => (List.nodup_cons.mp unique).1 (e ▸ used)
      simp [different,ih (List.nodup_cons.mp unique).2 atTail]

theorem rank_at {f : CNF Nat} {i a : Nat} (atI : (starts f)[i]? = some a) : rank f a = i :=
  prefix_index ((starts_sublist f).nodup List.nodup_range) atI

theorem rank_inj {f : CNF Nat} {a b : Nat} (ha : a ∈ starts f) (hb : b ∈ starts f)
    (same : rank f a = rank f b) : a = b := by
  obtain ⟨i,atI⟩ := List.mem_iff_getElem?.mp ha
  obtain ⟨j,atJ⟩ := List.mem_iff_getElem?.mp hb
  rw [rank_at atI,rank_at atJ] at same
  exact Option.some.inj (atI.symm.trans (same.symm ▸ atJ))

def rankedWide (f : CNF Nat) (name : SplitName ↪ Nat) (s : CNF Nat) : List SourceRow :=
  (wideRows s).insertionSort fun p q => rootOf f name p ≤ rootOf f name q

def sourceOrder (f : CNF Nat) (name : SplitName ↪ Nat) (s : CNF Nat) : List SourceRow :=
  rankedWide f name s ++ s.zipIdx.filter (fun p => !decide (3 < p.1.length))

theorem sourceOrder_perm (f : CNF Nat) (name : SplitName ↪ Nat) (s : CNF Nat) :
    (sourceOrder f name s).Perm s.zipIdx :=
  ((List.perm_insertionSort _ _).append_right _).trans (List.filter_append_perm _ _)

theorem rankedWide_roots {f s : CNF Nat} {name : SplitName ↪ Nat}
    (rel : SplitAlign.Scrambled f (s.to3CNF.relabel name)) (sep : Separated s) :
    (rankedWide f name s).map (rootOf f name) = starts f := by
  let le (a b : SourceRow) := rootOf f name a ≤ rootOf f name b
  let _ : Std.Total le := ⟨fun a b => Nat.le_total (rootOf f name a) (rootOf f name b)⟩
  let _ : IsTrans SourceRow le := ⟨fun _ _ _ => Nat.le_trans⟩
  have perm : (rankedWide f name s).Perm (wideRows s) := List.perm_insertionSort _ _
  have sourceUnique : (wideRows s).Nodup :=
    (List.filter_sublist (p := fun p : SourceRow => decide (3 < p.1.length))).nodup
      (List.Nodup.of_map Prod.snd (List.nodup_zipIdx_map_snd s))
  have unique : ((rankedWide f name s).map (rootOf f name)).Nodup :=
    (perm.nodup_iff.mpr sourceUnique).map_on fun p hp q hq same =>
      root_injective rel sep (perm.mem_iff.mp hp) (perm.mem_iff.mp hq) same
  have sorted : ((rankedWide f name s).map (rootOf f name)).Pairwise (· ≤ ·) := by
    rw [List.pairwise_map]
    exact List.pairwise_insertionSort (r := le) (wideRows s)
  have sortedStart : (starts f).Pairwise (· ≤ ·) :=
    (List.pairwise_lt_range.sublist (starts_sublist f)).imp Nat.le_of_lt
  apply List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ => Nat.le_antisymm) sorted sortedStart
  apply (List.perm_ext_iff_of_nodup unique ((starts_sublist f).nodup List.nodup_range)).mpr
  intro j
  constructor
  · intro h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    exact root_member rel sep (perm.mem_iff.mp hp)
  · intro h
    obtain ⟨p,hp,rfl⟩ := start_has_source rel sep h
    exact List.mem_map_of_mem (perm.mem_iff.mpr hp)

private theorem wide_rank {f s : CNF Nat} {name : SplitName ↪ Nat}
    (rel : SplitAlign.Scrambled f (s.to3CNF.relabel name)) (sep : Separated s)
    {p : SourceRow} {i : Nat} (atI : (sourceOrder f name s)[i]? = some p) (wide : 3 < p.1.length) :
    rank f (rootOf f name p) = i := by
  let left := rankedWide f name s
  let right := s.zipIdx.filter (fun p => !decide (3 < p.1.length))
  change (left ++ right)[i]? = some p at atI
  have leftBound : i < left.length := by
    by_contra h
    have fromTail : p ∈ right := List.mem_iff_getElem?.mpr ⟨i-left.length,
      (List.getElem?_append_right (Nat.le_of_not_gt h)).symm.trans atI⟩
    have narrow := (List.mem_filter.mp fromTail).2
    simp [wide] at narrow
  have inLeft : left[i]? = some p := (List.getElem?_append_left leftBound).symm.trans atI
  apply rank_at
  rw [← rankedWide_roots rel sep]
  simp [List.getElem?_map,inLeft,left]

theorem safe_separated {f s : CNF Nat} {name : SplitName ↪ Nat}
    (rel : SplitAlign.Scrambled f (s.to3CNF.relabel name)) (sep : Separated s) : safe f = true := by
  have old (v : Nat) (live : v ∈ s.vars) : label f (name (.inl v)) = 2 * name (.inl v) := by
    obtain ⟨b,hb⟩ := sep v live
    simp [label,not_marked_scrambled_original name rel v b hb]
  have aux (p : SourceRow) (visit : p ∈ s.zipIdx) (j : Nat) (live : j < p.1.length-3) :
      label f (name (.inr (p.2,j))) = 2*Nat.pair (rank f (rootOf f name p)) j+1 :=
    label_scrambled_link name rel sep (List.mem_zipIdx_iff_getElem?.mp visit) live
  apply (safe_iff f).mpr
  intro v hv w hw same
  rcases old_or_link rel hv with ⟨x,hx,rfl⟩ | ⟨p,hp,j,hj,rfl⟩ <;>
    rcases old_or_link rel hw with ⟨y,hy,rfl⟩ | ⟨q,hq,k,hk,rfl⟩
  · rw [old x hx,old y hy] at same
    omega
  · rw [old x hx,aux q hq k hk] at same
    omega
  · rw [aux p hp j hj,old y hy] at same
    omega
  · rw [aux p hp j hj,aux q hq k hk] at same
    have keys : (rank f (rootOf f name p),j) = (rank f (rootOf f name q),k) := by
      have eq : Nat.pair (rank f (rootOf f name p)) j = Nat.pair (rank f (rootOf f name q)) k := by omega
      simpa only [Nat.unpair_pair] using congrArg Nat.unpair eq
    have pWide := mem_wideRows.mpr ⟨List.mem_zipIdx_iff_getElem?.mp hp,by omega⟩
    have qWide := mem_wideRows.mpr ⟨List.mem_zipIdx_iff_getElem?.mp hq,by omega⟩
    have matched := rank_inj (root_member rel sep pWide) (root_member rel sep qWide) (Prod.mk.inj keys).1
    rw [root_injective rel sep pWide qWide matched,(Prod.mk.inj keys).2]

theorem relabel_comp {A B C : Type*} (f : A → B) (g : B → C) (r : Clause A) :
    (r.relabel f).relabel g = r.relabel (g ∘ f) := by
  simp only [Clause.relabel,List.map_map]
  apply List.map_congr_left
  rintro ⟨v,b⟩ _
  rfl

private theorem relabel_splitAux {A B : Type*} (name : A → B) (fresh : Nat → A) (j : Nat)
    (carry : Literal A) (r : Clause A) :
    (Clause.splitAux fresh j carry r).map (Clause.relabel name) =
      Clause.splitAux (name ∘ fresh) j (Prod.map name id carry) (r.relabel name) := by
  fun_induction Clause.splitAux fresh j carry r with
  | case1 j carry a b c r ih =>
    change _ :: ((Clause.splitAux fresh (j+1) (fresh j,false) (b::c::r)).map (Clause.relabel name)) =
      _ :: Clause.splitAux (name ∘ fresh) (j+1) (name (fresh j),false) (Clause.relabel name (b::c::r))
    rw [ih]
    rfl
  | case2 j carry r short =>
    rcases r with _ | ⟨a,_ | ⟨b,_ | ⟨c,tail⟩⟩⟩
    · rfl
    · rfl
    · rfl
    · exact (short a b c tail rfl).elim

private theorem relabel_split3 {A B : Type*} (name : A → B) (fresh : Nat → A) (j : Nat) (r : Clause A) :
    (Clause.split3 fresh j r).map (Clause.relabel name) =
      Clause.split3 (name ∘ fresh) j (r.relabel name) := by
  cases r with
  | nil => rfl
  | cons carry r => exact relabel_splitAux name fresh j carry r

theorem split3_relabel {A B : Type*} (name : A → B) (fresh : Nat → A) (j : Nat) (r : Clause A) :
    (Clause.split3 fresh j r).map (Clause.relabel name) =
      Clause.split3 (name ∘ fresh) j (r.relabel name) := relabel_split3 name fresh j r

theorem split_relabel {A B : Type*} (f : CNF A) (name : A → B) :
    (f.relabel name).to3CNF = f.to3CNF.relabel (Sum.map name id) := by
  unfold CNF.to3CNF CNF.relabel
  rw [List.zipIdx_map,List.flatMap_map,List.map_flatMap]
  congr 1
  funext p
  rcases p with ⟨r,i⟩
  rw [relabel_split3]
  change Clause.split3 (fun j => Sum.inr (i,j)) 0 ((r.relabel name).relabel Sum.inl) =
    Clause.split3 (fun j => Sum.inr (i,j)) 0 ((r.relabel Sum.inl).relabel (Sum.map name id))
  simp only [relabel_comp]
  rfl

private def standard : SplitName ↪ Nat := ⟨splitVarToNat,splitVarToNat_injective⟩

private theorem relabel_block {f s : CNF Nat} {name : SplitName ↪ Nat}
    (rel : SplitAlign.Scrambled f (s.to3CNF.relabel name)) (sep : Separated s)
    (p : SourceRow) (used : p ∈ s.zipIdx) (i : Nat) (place : 3 < p.1.length → rank f (rootOf f name p) = i) :
    (coded name p.2 p.1).relabel (label f) = coded standard i (base name p.1) := by
  let pieces := Clause.split3 (fun j => (Sum.inr (p.2,j) : SplitName)) 0 (p.1.relabel Sum.inl)
  let predict : SplitName → Nat := Sum.elim (fun v => 2 * name (.inl v))
    (fun q => splitVarToNat (.inr (i,q.2)))
  have usedRow : p.1 ∈ s := by
    have h := List.mem_map_of_mem (f := Prod.fst) used
    rwa [List.zipIdx_map_fst] at h
  have equals (r : Clause SplitName) (inPath : r ∈ pieces) :
      r.relabel (label f ∘ name) = r.relabel predict := by
    apply List.map_congr_left
    rintro ⟨x,b⟩ hl
    have hit : (name x,b) ∈ (coded name p.2 p.1).flatten := List.mem_flatten.mpr
      ⟨r.relabel name,List.mem_map_of_mem inPath,List.mem_map_of_mem (f := Prod.map name id) hl⟩
    apply Prod.ext
    · change label f (name x) = predict x
      rcases coded_literal name p (name x,b) hit with ⟨v,visit,eq⟩ | ⟨j,live,eq⟩
      · have nx : x = Sum.inl v := name.injective eq
        subst x
        obtain ⟨sg,count⟩ := sep v (CNF.mem_vars.mpr ⟨p.1,usedRow,b,visit⟩)
        simp [predict,label,not_marked_scrambled_original name rel v sg count]
      · have nx : x = Sum.inr (p.2,j) := name.injective eq
        subst x
        have same := label_scrambled_link name rel sep (List.mem_zipIdx_iff_getElem?.mp used) live
        change label f (name (.inr (p.2,j))) = 2*Nat.pair i j+1
        rw [same,← show rootOf f name p = rootIndex f (name (.inr (p.2,0))) from rfl,place (by omega)]
    · rfl
  calc
    (coded name p.2 p.1).relabel (label f) = pieces.map (Clause.relabel (label f ∘ name)) := by
      change (pieces.map (Clause.relabel name)).map (Clause.relabel (label f)) = _
      rw [List.map_map]
      exact List.map_congr_left fun r _ => relabel_comp name (label f) r
    _ = pieces.map (Clause.relabel predict) := List.map_congr_left equals
    _ = coded standard i (base name p.1) := by
      simp only [pieces,coded,relabel_split3,base,relabel_comp]
      rfl

def reconstructedSource (f : CNF Nat) (name : SplitName ↪ Nat) (s : CNF Nat) : CNF Nat :=
  (sourceOrder f name s).map fun p => base name p.1

theorem reconstructed_perm (f : CNF Nat) (name : SplitName ↪ Nat) (s : CNF Nat) :
    (reconstructedSource f name s).Perm (s.relabel (name ∘ Sum.inl)) := by
  have h := (sourceOrder_perm f name s).map (fun p => base name p.1)
  change (reconstructedSource f name s).Perm (s.map (base name))
  conv_rhs => rw [← List.zipIdx_map_fst 0 s,List.map_map]
  exact h

private theorem reference_permutation {f s : CNF Nat} {name : SplitName ↪ Nat}
    (rel : SplitAlign.Scrambled f (s.to3CNF.relabel name)) (sep : Separated s) :
    ((s.to3CNF.relabel name).relabel (label f)).Perm (toThreeSAT (reconstructedSource f name s)) := by
  let order := sourceOrder f name s
  let changeBlock := fun p : SourceRow => (coded name p.2 p.1).relabel (label f)
  have leftEq : (s.to3CNF.relabel name).relabel (label f) = s.zipIdx.flatMap changeBlock := by
    rw [← encoded_formula,encoded,CNF.relabel,List.map_flatMap]
    rfl
  rw [leftEq]
  refine ((sourceOrder_perm f name s).symm.flatMap_right changeBlock).trans ?_
  have compare : order.flatMap changeBlock = toThreeSAT (reconstructedSource f name s) := by
    change order.flatMap changeBlock = (reconstructedSource f name s).to3CNF.relabel standard
    rw [← encoded_formula]
    unfold reconstructedSource encoded
    rw [List.zipIdx_map,List.flatMap_map]
    have read : order.flatMap changeBlock = order.zipIdx.flatMap (fun p => changeBlock p.1) := by
      calc
        _ = (order.zipIdx.map Prod.fst).flatMap changeBlock := by rw [List.zipIdx_map_fst]
        _ = _ := by simp only [List.flatMap_map]
    rw [read]
    apply List.flatMap_congr
    intro p hp
    have atI : order[p.2]? = some p.1 := List.mem_zipIdx_iff_getElem?.mp hp
    have row : p.1 ∈ s.zipIdx := (sourceOrder_perm f name s).mem_iff.mp (List.mem_iff_getElem?.mpr ⟨p.2,atI⟩)
    exact relabel_block rel sep p.1 row p.2 (wide_rank rel sep atI)
  rw [compare]

private theorem transport_rows {a b : CNF Nat} (perm : a.Perm b) :
    ∀ {middle : CNF Nat}, List.Forall₂ List.Perm middle a →
      ∃ out, middle.Perm out ∧ List.Forall₂ List.Perm out b := by
  induction perm with
  | nil =>
    intro _ same
    cases same
    exact ⟨[],.nil,.nil⟩
  | cons _ h ih =>
    intro _ same
    cases same with
    | cons first tail =>
      obtain ⟨rest,move,paired⟩ := ih tail
      exact ⟨_ :: rest,move.cons _, .cons first paired⟩
  | swap _ _ _ =>
    intro _ same
    cases same with
    | cons first tail =>
      cases tail with
      | cons second rest => exact ⟨_,.swap _ _ _,.cons second (.cons first rest)⟩
  | trans _ _ ih₁ ih₂ =>
    intro _ same
    obtain ⟨m,hm,h⟩ := ih₁ same
    obtain ⟨n,hn,paired⟩ := ih₂ h
    exact ⟨n,hm.trans hn,paired⟩

theorem renamed_reassembled {f s : CNF Nat} {name : SplitName ↪ Nat}
    (rel : SplitAlign.Scrambled f (s.to3CNF.relabel name)) (sep : Separated s) :
    SplitAlign.Scrambled (renamed f) (toThreeSAT (reconstructedSource f name s)) := by
  have ref := reference_permutation rel sep
  obtain ⟨middle,outer,inner⟩ := rel
  have aligned : List.Forall₂ List.Perm (CNF.relabel (label f) middle)
      ((s.to3CNF.relabel name).relabel (label f)) :=
    List.rel_map (fun (r q : Clause Nat) (h : r.Perm q) => h.map (Prod.map (label f) id)) inner
  obtain ⟨a,perm,exactRows⟩ := transport_rows ref aligned
  exact ⟨a,(outer.map (Clause.relabel (label f))).trans perm,exactRows⟩

theorem attempt_separated {f s : CNF Nat} {name : SplitName ↪ Nat}
    (rel : SplitAlign.Scrambled f (s.to3CNF.relabel name)) (sep : Separated s)
    (plain : ∀ r ∈ s, ∀ v, ¬((v,false) ∈ r ∧ (v,true) ∈ r)) :
    attempt f = ParityCatalog.attempt (s.relabel (name ∘ Sum.inl)) := by
  have perm := reconstructed_perm f name s
  have noFiller : ∀ r ∈ reconstructedSource f name s, ¬SplitOrder.placeholder.Perm r := by
    intro r hr matched
    obtain ⟨old,live,rfl⟩ := List.mem_map.mp (perm.mem_iff.mp hr)
    have existsLit (b : Bool) : ∃ v, (v,b) ∈ old ∧ name (.inl v) = 0 := by
      have hit := matched.mem_iff.mp (show (0,b) ∈ SplitOrder.placeholder from by cases b <;> simp [SplitOrder.placeholder])
      obtain ⟨⟨v,sign⟩,found,eq⟩ := List.mem_map.mp hit
      obtain ⟨hn,hs⟩ := Prod.mk.inj eq
      exact ⟨v,hs ▸ found,hn⟩
    obtain ⟨a,ha,h₀⟩ := existsLit false
    obtain ⟨b,hb,h₁⟩ := existsLit true
    have equal : a = b := Sum.inl.inj (name.injective (h₀.trans h₁.symm))
    exact plain old live a ⟨ha,equal.symm ▸ hb⟩
  rw [attempt,ite_eq_left (safe_separated rel sep),SplitAlign.attempt_scrambled_split (renamed_reassembled rel sep) noFiller]
  exact SplitOrder.catalog_congr (fun r => perm.mem_iff)

end CanonicalResidual.SemanticSupport.SplitRetag
