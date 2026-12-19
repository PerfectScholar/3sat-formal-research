import ResidualSemanticSupportSplitOrder

namespace CanonicalResidual.SemanticSupport.SplitOrder

open Cslib Cslib.Logic.PL Cslib.Complexity

abbrev Names := Nat ⊕ (Nat × Nat)

private def lift (l : Literal Nat) : Literal Names := (.inl l.1,l.2)

private def code (l : Literal Names) : Literal Nat := (splitVarToNat l.1,l.2)

private def fresh (i j : Nat) : Names := .inr (i,j)

private def even (l : Literal Nat) : Literal Nat := (2*l.1,l.2)

private def link (i j : Nat) (b : Bool) : Literal Nat := (2*Nat.pair i j+1,b)

private def block (i : Nat) (r : Clause Nat) : CNF Nat :=
  (Clause.split3 (fresh i) 0 (r.map lift)).map (List.map code)

private def suffix (i j : Nat) (r : Clause Nat) : CNF Nat :=
  (Clause.splitAux (fresh i) (j+1) (fresh i j,false) (r.map lift)).map (List.map code)

private theorem skip_even (l : Literal Nat) (r : Clause Nat) (b : Bool) :
    auxiliary (even l :: r) b = auxiliary r b := by
  simp [auxiliary,even,SplitDecode.original]

private theorem key_even (r : Clause Nat) : key (r.map even) = none := by
  have no (b : Bool) : auxiliary (r.map even) b = none := by
    induction r with
    | nil => rfl
    | cons l ls ih => simpa only [List.map_cons,skip_even] using ih
  simp [key,no]

private theorem odd_link (i j : Nat) (b : Bool) : SplitDecode.original (link i j b).1 = false := by
  have h : (2*Nat.pair i j+1) % 2 = 1 := by omega
  simp [link,SplitDecode.original,h]

private theorem half_link (i j : Nat) (b : Bool) : (link i j b).1 / 2 = Nat.pair i j := by
  unfold link
  omega

private theorem key_incoming (i j : Nat) (r : Clause Nat) :
    key (link i j false :: r) = some (i,j+1) := by
  have read : auxiliary (link i j false :: r) false = some (link i j false).1 := by
    have hp : (!SplitDecode.original (link i j false).1 && ((link i j false).2 == false)) = true := by
      rw [odd_link]; rfl
    simp only [auxiliary,List.find?_cons,hp,Option.map_some]
  simp [key,read,half_link,Nat.unpair_pair]

private theorem key_start (i : Nat) (a b : Literal Nat) :
    key [even a,even b,link i 0 true] = some (i,0) := by
  have off : auxiliary [link i 0 true] false = none := by simp [auxiliary,link]
  have on : auxiliary [link i 0 true] true = some (link i 0 true).1 := by
    have hp : (!SplitDecode.original (link i 0 true).1 && ((link i 0 true).2 == true)) = true := by
      rw [odd_link]; rfl
    simp only [auxiliary,List.find?_cons,hp,Option.map_some]
  simp [key,skip_even,off,on,half_link,Nat.unpair_pair]

private theorem block_short (i : Nat) (r : Clause Nat) (h : r.length ≤ 3) : block i r = [r.map even] := by
  rcases r with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,rest⟩⟩⟩⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · simp only [List.length_cons] at h; omega

private theorem keys_suffix (i j : Nat) (r : Clause Nat) :
    (suffix i j r).map key = (List.range' (j+1) (suffix i j r).length).map (fun k => some (i,k)) := by
  rcases r with _ | ⟨a,_ | ⟨b,_ | ⟨c,tail⟩⟩⟩
  · change [key [link i j false]] = _
    simp [key_incoming,suffix,Clause.splitAux,List.range'_succ]
  · change [key [link i j false,even a]] = _
    simp [key_incoming,suffix,Clause.splitAux,List.range'_succ]
  · change [key [link i j false,even a,even b]] = _
    simp [key_incoming,suffix,Clause.splitAux,List.range'_succ]
  · have eq : suffix i j (a::b::c::tail) =
        [link i j false,even a,link i (j+1) true] :: suffix i (j+1) (b::c::tail) := rfl
    rw [eq,List.length_cons,List.range'_succ,List.map_cons,List.map_cons,key_incoming,
      keys_suffix i (j+1) (b::c::tail)]
termination_by r.length
decreasing_by simp

private theorem keys_block_long (i : Nat) (r : Clause Nat) (long : 3 < r.length) :
    (block i r).map key = (List.range (block i r).length).map (fun k => some (i,k)) := by
  rcases r with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,tail⟩⟩⟩⟩ <;> simp only [List.length_nil,List.length_cons] at long
  all_goals try omega
  have eq : block i (a::b::c::d::tail) = [even a,even b,link i 0 true] :: suffix i 0 (c::d::tail) := rfl
  rw [eq,List.length_cons,List.range_eq_range',List.range'_succ,List.map_cons,List.map_cons,key_start,
    keys_suffix i 0 (c::d::tail)]

private theorem block_length_pos (i : Nat) (r : Clause Nat) : 0 < (block i r).length := by
  simp only [block,List.length_map,Clause.length_split3]
  omega

private theorem group_long (i : Nat) (r : Clause Nat) (wide : 3 < r.length) {q : Clause Nat}
    (h : q ∈ block i r) : group q = some i := by
  have live := List.mem_map_of_mem (f := key) h
  rw [keys_block_long i r wide] at live
  obtain ⟨j,_,eq⟩ := List.mem_map.mp live
  simp [group,← eq]

private theorem tag_block (i j : Nat) (r : Clause Nat) :
    tagged (block j r) i = if j = i ∧ 3 < r.length then block j r else [] := by
  by_cases wide : 3 < r.length
  · by_cases eq : j = i
    · simp only [wide,eq,and_self,ite_true]
      apply List.filter_eq_self.mpr
      intro q hq
      simp [group_long i r wide hq]
    · simp only [eq,false_and,ite_false]
      apply List.filter_eq_nil_iff.mpr
      intro q hq
      simp [group_long j r wide hq,eq]
  · rw [block_short j r (Nat.le_of_not_gt wide)]
    simp [tagged,wide,group,key_even]

private theorem position_block (i : Nat) (r : Clause Nat) (wide : 3 < r.length) :
    (block i r).map position = List.range (block i r).length := by
  have eq := congrArg (List.map fun k : Option (Nat × Nat) => (k.map Prod.snd).getD 0) (keys_block_long i r wide)
  change ((block i r).map fun x => ((key x).map Prod.snd).getD 0) = _
  simpa [List.map_map,Function.comp_def] using eq

private theorem perm_sort_block {f : CNF Nat} (i : Nat) (r : Clause Nat) (wide : 3 < r.length)
    (same : (tagged f i).Perm (block i r)) : ordered f i = block i r := by
  let t := ordered f i
  have same' : t.Perm (block i r) := (List.perm_insertionSort _ _).trans same
  have lt : ((block i r).map position).Pairwise (· < ·) := by rw [position_block i r wide]; exact List.pairwise_lt_range
  have unique := List.inj_on_of_nodup_map (List.Pairwise.nodup lt)
  let le (a b : Clause Nat) := position a ≤ position b
  let _ : Std.Total le := ⟨fun a b => Nat.le_total (position a) (position b)⟩
  let _ : IsTrans (Clause Nat) le := ⟨fun _ _ _ => Nat.le_trans⟩
  have mono : t.Pairwise le := List.pairwise_insertionSort (r := le) (tagged f i)
  apply List.Perm.eq_of_pairwise (le := le) _ mono _ same'
  · intro a b ha hb hab hba
    exact unique (same'.mem_iff.mp ha) hb (Nat.le_antisymm hab hba)
  · rw [List.pairwise_map] at lt
    exact lt.imp fun h => Nat.le_of_lt h

private def numbered (start : Nat) (s : CNF Nat) : CNF Nat :=
  (s.zipIdx start).flatMap fun p => block p.2 p.1

private theorem numbered_zero (s : CNF Nat) : numbered 0 s = toThreeSAT s := by
  unfold numbered toThreeSAT CNF.to3CNF CNF.relabel
  rw [List.map_flatMap]
  rfl

private theorem tagged_numbered (j : Nat) (s : CNF Nat) (i : Nat) :
    tagged (numbered j s) i = if i < j then [] else
      (s[i-j]?).elim [] (fun r => if 3 < r.length then block i r else []) := by
  induction s generalizing j with
  | nil => simp [numbered,tagged]
  | cons r s ih =>
    have splitRows : numbered j (r::s) = block j r ++ numbered (j+1) s := rfl
    have append : tagged (block j r ++ numbered (j+1) s) i = tagged (block j r) i ++ tagged (numbered (j+1) s) i :=
      List.filter_append _ _
    rw [splitRows,append,tag_block,ih]
    rcases Nat.lt_trichotomy i j with less | eq | more
    · simp [less,Nat.ne_of_gt less,show i < j+1 by omega]
    · subst i
      simp
    · have offset : i - j = (i - (j+1)) + 1 := by omega
      simp [show ¬i < j by omega,show ¬i < j+1 by omega,Nat.ne_of_lt more,offset]

private def chosen (s : CNF Nat) (i : Nat) : Clause Nat :=
  (s[i]?).elim placeholder (fun r => if 3 < r.length then r else placeholder)

private theorem slot_chosen {f s : CNF Nat} (rel : f.Perm (toThreeSAT s)) (i : Nat) :
    slot f i = block i (chosen s i) := by
  have same : (tagged f i).Perm ((s[i]?).elim [] (fun r => if 3 < r.length then block i r else [])) := by
    have h := rel.filter (fun r => group r == some i)
    change (tagged f i).Perm (tagged (toThreeSAT s) i) at h
    simpa only [← numbered_zero,tagged_numbered,Nat.not_lt_zero,ite_false,Nat.sub_zero] using h
  have place : block i placeholder = [placeholder] := rfl
  have missing (h : (tagged f i).Perm []) : slot f i = [placeholder] := by
    have no : ordered f i = [] := (List.Perm.nil_eq ((List.perm_insertionSort _ _).trans h).symm).symm
    simp [slot,no]
  cases hr : s[i]? with
  | none => exact (missing (by simpa [hr] using same)).trans (by simp [chosen,hr,place])
  | some r =>
    by_cases wide : 3 < r.length
    · have sort := perm_sort_block i r wide (by simpa [hr,wide] using same)
      have nonempty : (block i r).isEmpty = false := by
        have hn := block_length_pos i r
        cases h : block i r <;> simp_all
      simp [slot,chosen,hr,wide,sort,nonempty]
    · exact (missing (by simpa [hr,wide] using same)).trans (by simp [chosen,hr,wide,place])

private theorem encoded_row {f s : CNF Nat} (rel : f.Perm (toThreeSAT s)) {q : Clause Nat} (h : q ∈ f) :
    ∃ r i, s[i]? = some r ∧ q ∈ block i r := by
  have used := rel.mem_iff.mp h
  rw [← numbered_zero] at used
  obtain ⟨⟨r,i⟩,hr,hit⟩ := List.mem_flatMap.mp used
  exact ⟨r,i,List.mem_zipIdx_iff_getElem?.mp hr,hit⟩

private theorem source_length (s : CNF Nat) : s.length ≤ (toThreeSAT s).length := by
  rw [toThreeSAT,CNF.relabel,List.length_map,CNF.length_to3CNF]
  induction s with
  | nil => rfl
  | cons r rs ih => simp only [List.length_cons,List.map_cons,List.sum_cons]; omega

theorem bounded_permuted_split {f s : CNF Nat} (rel : f.Perm (toThreeSAT s)) : bounded f = true := by
  apply List.all_eq_true.mpr
  intro r hr
  obtain ⟨old,i,atI,belongs⟩ := encoded_row rel hr
  have ilt := (List.getElem?_eq_some_iff.mp atI).1
  have cap := (source_length s).trans_eq rel.length_eq.symm
  by_cases wide : 3 < old.length
  · have hg := group_long i old wide belongs
    have small : i < f.length := ilt.trans_le cap
    simp [hg,small]
  · rw [block_short i old (Nat.le_of_not_gt wide)] at belongs
    obtain rfl := List.mem_singleton.mp belongs
    simp [group,key_even]

private theorem short_source {f s : CNF Nat} (rel : f.Perm (toThreeSAT s)) (q : Clause Nat) :
    q ∈ short f ↔ ∃ r ∈ s, r.length ≤ 3 ∧ q = r.map even := by
  constructor
  · intro h
    obtain ⟨r,i,atI,belongs⟩ := encoded_row rel (List.mem_filter.mp h).1
    have used : r ∈ s := by
      obtain ⟨hi,eq⟩ := List.getElem?_eq_some_iff.mp atI
      exact eq ▸ List.getElem_mem hi
    have brief : r.length ≤ 3 := by
      by_contra hn
      have keyed := group_long i r (Nat.lt_of_not_ge hn) belongs
      have no := (List.mem_filter.mp h).2
      change (group q).isNone = true at no
      simp [keyed] at no
    rw [block_short i r brief] at belongs
    exact ⟨r,used,brief,List.mem_singleton.mp belongs⟩
  · rintro ⟨r,hr,brief,rfl⟩
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp hr
    have ind : (r,i) ∈ s.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_some_iff.mpr ⟨hi,eq⟩)
    have hit : r.map even ∈ block i r := by simp [block_short i r brief]
    refine List.mem_filter.mpr ⟨rel.mem_iff.mpr ?_,by simp [group,key_even]⟩
    rw [← numbered_zero]
    exact List.mem_flatMap.mpr ⟨(r,i),ind,hit⟩

private theorem segment_even (r : Clause Nat) : SplitDecode.segment (r.map even) = r := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    have keep : SplitDecode.original (even a).1 = true := by simp [SplitDecode.original,even]
    have back : SplitDecode.decodeLit (even a) = a := by simp [SplitDecode.decodeLit,even]
    change ((even a :: r.map even).filter fun l => SplitDecode.original l.1).map SplitDecode.decodeLit = a::r
    simpa only [SplitDecode.segment,List.filter_cons,keep,ite_true,List.map_cons,back] using congrArg (List.cons a) ih

private theorem range_zip {A : Type*} (g : Nat → A) (m : Nat) :
    ((List.range m).map g).zipIdx = (List.range m).map (fun i => (g i,i)) := by
  apply List.ext_getElem?
  intro i
  by_cases valid : i < m
  · simp [List.getElem?_zipIdx,List.getElem?_range valid]
  · have nil : (List.range m)[i]? = none := List.getElem?_eq_none (by simpa using Nat.le_of_not_gt valid)
    simp [List.getElem?_zipIdx,nil]

private def arrangedSource (f s : CNF Nat) : CNF Nat :=
  (List.range f.length).map (chosen s) ++ (short f).map SplitDecode.segment

theorem layout_permuted_split {f s : CNF Nat} (rel : f.Perm (toThreeSAT s)) :
    layout f = toThreeSAT (arrangedSource f s) := by
  have prefixEq : numbered 0 ((List.range f.length).map (chosen s)) =
      (List.range f.length).flatMap (slot f) := by
    rw [numbered,range_zip,List.flatMap_map]
    apply List.flatMap_congr
    intro i _
    exact (slot_chosen rel i).symm
  have suffixEq (j : Nat) : numbered j ((short f).map SplitDecode.segment) = short f := by
    rw [numbered,List.zipIdx_map,List.flatMap_map]
    conv_rhs => rw [← List.zipIdx_map_fst j (short f),List.map_eq_flatMap]
    apply List.flatMap_congr
    rintro ⟨q,i⟩ hq
    have hshort := List.mem_map_of_mem (f := Prod.fst) hq
    rw [List.zipIdx_map_fst] at hshort
    obtain ⟨r,_,brief,rfl⟩ := (short_source rel q).mp hshort
    simp [segment_even,block_short i r brief]
  rw [← numbered_zero,arrangedSource]
  have separate (a b : CNF Nat) : numbered 0 (a ++ b) = numbered 0 a ++ numbered a.length b := by
    simp [numbered,List.zipIdx_append,List.flatMap_append]
  rw [separate,prefixEq,suffixEq]
  rfl

theorem recover_permuted_split {f s : CNF Nat} (rel : f.Perm (toThreeSAT s)) :
    recover f = some (cleaned (arrangedSource f s)) := by
  simp [recover,bounded_permuted_split rel,layout_permuted_split rel,SplitDecode.checkedRecover_roundtrip]

theorem recovered_membership {f s : CNF Nat} (rel : f.Perm (toThreeSAT s)) (r : Clause Nat) :
    r ∈ cleaned (arrangedSource f s) ↔ r ∈ cleaned s := by
  simp only [cleaned,List.mem_filter,bne_iff_ne]
  constructor
  · rintro ⟨h,different⟩
    refine ⟨?_,different⟩
    rcases List.mem_append.mp h with head | tail
    · obtain ⟨i,_,hi⟩ := List.mem_map.mp head
      cases atI : s[i]? with
      | none => simp [chosen,atI] at hi; exact (different hi.symm).elim
      | some q =>
        by_cases wide : 3 < q.length
        · have eq : q = r := by simpa [chosen,atI,wide] using hi
          obtain ⟨inBounds,old⟩ := List.getElem?_eq_some_iff.mp atI
          exact eq ▸ old ▸ List.getElem_mem inBounds
        · simp [chosen,atI,wide] at hi
          exact (different hi.symm).elim
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp tail
      obtain ⟨old,used,_,rfl⟩ := (short_source rel q).mp hq
      simpa [segment_even] using used
  · rintro ⟨h,different⟩
    refine ⟨?_,different⟩
    by_cases wide : 3 < r.length
    · obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp h
      have cap := hi.trans_le ((source_length s).trans_eq rel.length_eq.symm)
      have atI : s[i]? = some r := List.getElem?_eq_some_iff.mpr ⟨hi,eq⟩
      exact List.mem_append_left _ (List.mem_map.mpr ⟨i,List.mem_range.mpr cap,by simp [chosen,atI,wide]⟩)
    · have source : r.map even ∈ short f := (short_source rel _).mpr ⟨r,h,Nat.le_of_not_gt wide,rfl⟩
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_,source,segment_even r⟩)

open ParityCatalog (complete complete_iff mem_forbidden selected candidates names extract equation excludes residue)

private theorem candidate_mem (f : CNF Nat) (q : ParityCatalog.Key) :
    q ∈ candidates f ↔ ∃ r ∈ f, names r = q.1 := by
  obtain ⟨ns,b⟩ := q
  cases b <;> simp [candidates,List.mem_map]

theorem catalog_congr {f g : CNF Nat} (same : ∀ r, r ∈ f ↔ r ∈ g) :
    ParityCatalog.attempt f = ParityCatalog.attempt g := by
  have parity (ns : List Nat) (b : Bool) : complete f ns b = complete g ns b := by
    apply Bool.eq_iff_iff.mpr
    rw [complete_iff,complete_iff]
    have word (w : List Bool) : w ∈ ParityCatalog.forbidden f ns b ↔ w ∈ ParityCatalog.forbidden g ns b := by
      simp only [mem_forbidden,same]
    refine and_congr_right fun _ => ⟨?_,?_⟩
    · intro h w hw
      exact (word w).mp (h hw)
    · intro h w hw
      exact (word w).mpr (h hw)
  have keys (q : ParityCatalog.Key) : q ∈ selected f ↔ q ∈ selected g := by
    simp only [selected,List.mem_filter,candidate_mem,same,parity]
  have found (r : Clause Nat) : ((selected f).any fun q => excludes q r) = ((selected g).any fun q => excludes q r) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true,keys]
  have rel (r : Clause Nat) : r ∈ residue f ↔ r ∈ residue g := by
    simp only [residue,List.mem_filter,same,found]
  have empty {A : Type} {xs ys : List A} (h : ∀ x, x ∈ xs ↔ x ∈ ys) : xs.isEmpty = ys.isEmpty := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.isEmpty_iff,List.eq_nil_iff_forall_not_mem,h]
  have hasEmpty : f.any List.isEmpty = g.any List.isEmpty := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true,same]
  have xor : XORSAT.solve (extract f) = XORSAT.solve (extract g) := by
    apply Bool.eq_iff_iff.mpr
    rw [XORSAT.solve_eq_true_iff,XORSAT.solve_eq_true_iff]
    apply exists_congr
    intro a
    have used (e : Cslib.Logic.PL.AffineEquation Nat) : e ∈ extract f ↔ e ∈ extract g := by
      simp only [extract,List.mem_map,keys]
    simp only [AffineSystem.Holds,used]
  simp only [ParityCatalog.attempt,hasEmpty,xor,empty rel]

theorem attempt_permuted_split {f s : CNF Nat} (rel : f.Perm (toThreeSAT s))
    (plain : placeholder ∉ s) : attempt f = ParityCatalog.attempt s := by
  have h : ∀ r, r ∈ cleaned (arrangedSource f s) ↔ r ∈ s := by
    intro r
    rw [recovered_membership rel]
    simp only [cleaned,List.mem_filter,bne_iff_ne]
    exact ⟨And.left,fun hr => ⟨hr,fun same => plain (same ▸ hr)⟩⟩
  unfold attempt
  rw [recover_permuted_split rel]
  exact catalog_congr h

private theorem no_placeholder_tseitin {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (ends : E → Sym2 V) (charge : V → Bool) (name : E ↪ Nat) :
    placeholder ∉ (CNF.tseitinFormula ends charge).relabel name := by
  intro h
  obtain ⟨r,hr,eq⟩ := List.mem_map.mp h
  obtain ⟨v,hv⟩ := CNF.mem_tseitinFormula.mp hr
  obtain ⟨a,rfl⟩ := CNF.exists_eq_exclude_of_mem_parityOnEq hv
  have reads (b : Bool) : ∃ e : E, name e = 0 ∧ b = !a e := by
    have used : (0,b) ∈ (Clause.exclude (Multigraph.incidence ends v) a).relabel name := by
      rw [eq]
      cases b <;> simp [placeholder]
    obtain ⟨⟨e,sign⟩,he,hit⟩ := List.mem_map.mp used
    obtain ⟨hn,hs⟩ := Prod.mk.inj hit
    exact ⟨e,hn,hs.symm.trans (Clause.mem_exclude.mp he).2⟩
  obtain ⟨x,hx,sx⟩ := reads true
  obtain ⟨y,hy,sy⟩ := reads false
  have same := name.injective (hx.trans hy.symm)
  exact (by decide : true ≠ false) (sx.trans (same ▸ sy.symm))

theorem attempt_permuted_tseitin {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V) (charge : V → Bool) (name : E ↪ Nat)
    (connected : (Multigraph.toSimpleGraph ends).Connected) {f : CNF Nat}
    (rel : f.Perm (toThreeSAT ((CNF.tseitinFormula ends charge).relabel name))) :
    attempt f = some (!(Cslib.parityOn Finset.univ charge)) := by
  rw [attempt_permuted_split rel (no_placeholder_tseitin ends charge name)]
  simpa only [SplitDecode.attempt_roundtrip] using SplitDecode.attempt_tseitin ends charge name connected

theorem attempt_permuted_expander (n : Nat) (two : 2 ≤ n) (charge : Fin n → Bool)
    (name : (Cslib.RotationMap.expander (Fin n)).edges ↪ Nat) {f : CNF Nat}
    (rel : f.Perm (toThreeSAT ((CNF.tseitinFormula (Cslib.RotationMap.expander (Fin n)).edgeEnds charge).relabel name))) :
    attempt f = some (!(Cslib.parityOn Finset.univ charge)) := by
  rw [attempt_permuted_split rel (no_placeholder_tseitin _ _ _)]
  simpa only [SplitDecode.attempt_roundtrip] using SplitDecode.attempt_expander n two charge name

private def control : CNF Nat := (toThreeSAT (ParityCatalog.block [4,1,9,2] false)).reverse

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem order_control : SplitDecode.checkedRecover control = none ∧ attempt control = some true := by
  constructor
  · decide
  · unfold control
    rw [attempt_permuted_split (List.reverse_perm _) (by decide)]
    decide

private def conflictingLinks : CNF Nat :=
  [[(0,true),(2,true),(1,true)],[(1,true),(4,true),(6,true)]]

theorem conflicting_link_control : bounded conflictingLinks = true ∧ recover conflictingLinks = none := by
  decide

end CanonicalResidual.SemanticSupport.SplitOrder
