import AffineConditionalSyndromeBoxCover

namespace BooleanWitnessAlgebra.Conditional.Syndrome.BoxScope

open Cslib Cslib.BitString Cslib.Logic.PL
open SupportPeel (Rows Row erase scope Model)
open MatchedFibre (Shift)
open BoxCover (bit hit hits covers)
open Occurrence (patterns)

def profile (s : List Nat) (c : Clause Nat) : Bits :=
  s.map fun v => (c.map Prod.fst).contains v

def profiles (s : List Nat) (rs : Rows) : List Bits :=
  rs.map fun r => profile s r.1

private theorem mem_pins (s : List Nat) (c : Clause Nat) (v : Nat) :
    v ∈ SupportPeel.pins s c ↔ v ∈ s ∧ ∃ l ∈ c, l.1 = v := by
  simp [SupportPeel.pins,List.mem_map]

private theorem active_iff (s : List Nat) (c : Clause Nat) :
    (profile s c).any id = true ↔ SupportPeel.pins s c ≠ [] := by
  rw [List.any_eq_true]
  simp only [profile,List.mem_map,id_eq]
  constructor
  · rintro ⟨_,⟨v,vs,rfl⟩,yes⟩ empty
    have seen : v ∈ SupportPeel.pins s c := List.mem_filter.mpr ⟨vs,yes⟩
    simp [empty] at seen
  · intro h
    obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ h
    obtain ⟨here,yes⟩ := List.mem_filter.mp hv
    exact ⟨true,⟨v,here,yes⟩,rfl⟩

private theorem bit_profile (s : List Nat) (c : Clause Nat) (j : Nat) :
    bit (profile s c) j = ((s[j]?.map fun v => (c.map Prod.fst).contains v)).getD false := by
  rw [profile,bit,List.getElem?_map]

theorem hit_iff {s : List Nat} {c : Clause Nat} {b x : Bits} (short : s.length ≤ 3) (unique : s.Nodup) :
    hit (profile s c) b x = true ↔
      SupportPeel.pins s c ≠ [] ∧ ∀ v ∈ SupportPeel.pins s c, bit b (s.idxOf v) = bit x (s.idxOf v) := by
  rw [hit,Bool.and_eq_true_iff,active_iff,List.all_eq_true]
  refine and_congr_right fun _ => ?_
  constructor
  · intro passed v hv
    obtain ⟨vs,yes⟩ := List.mem_filter.mp hv
    have inside := List.idxOf_lt_length_of_mem vs
    have atIndex : s[s.idxOf v]? = some v := List.getElem?_eq_some_iff.mpr ⟨inside,List.getElem_idxOf inside⟩
    have item := passed (s.idxOf v) (List.mem_range.mpr (inside.trans_le short))
    rwa [bit_profile,atIndex,Option.map_some,Option.getD_some,yes,Bool.not_true,Bool.false_or,beq_iff_eq] at item
  · intro agrees j hj
    rw [bit_profile]
    cases hj' : s[j]? with
    | none => rfl
    | some v =>
      simp only [Option.map_some,Option.getD_some]
      cases inside : (c.map Prod.fst).contains v with
      | false => rfl
      | true =>
        obtain ⟨within,eq⟩ := List.getElem?_eq_some_iff.mp hj'
        have vi : s.idxOf v = j := by rw [← eq]; exact unique.idxOf_getElem j within
        have same := agrees v (List.mem_filter.mpr ⟨List.mem_iff_getElem?.mpr ⟨j,hj'⟩,inside⟩)
        rw [vi] at same
        simp [same]

def point (s : List Nat) (a : Nat → Bool) : Bits :=
  [a (s[0]?.getD 0),a (s[1]?.getD 0),a (s[2]?.getD 0)]

theorem point_listed (s : List Nat) (a : Nat → Bool) : point s a ∈ patterns := by
  unfold point
  cases a (s[0]?.getD 0) <;> cases a (s[1]?.getD 0) <;> cases a (s[2]?.getD 0) <;> decide

theorem point_value {s : List Nat} {v : Nat} (short : s.length ≤ 3) (used : v ∈ s) (a : Nat → Bool) :
    bit (point s a) (s.idxOf v) = a v := by
  have here := List.idxOf_lt_length_of_mem used
  have reads : s[s.idxOf v]? = some v := List.getElem?_eq_some_iff.mpr ⟨here,List.getElem_idxOf here⟩
  have small := here.trans_le short
  have value (j : Nat) (hj : j < 3) : bit (point s a) j = a (s[j]?.getD 0) := by
    interval_cases j <;> rfl
  rw [value _ small,reads,Option.getD_some]

theorem cover_indexed (s : List Nat) (rs : Rows) :
    covers (profiles s rs) = true ↔ ∃ centers : Fin rs.length → Bits,
      (∀ i, centers i ∈ patterns) ∧
      ∀ x ∈ patterns, ∃ i : Fin rs.length, hit (profile s rs[i.val].1) (centers i) x = true := by
  rw [BoxCover.covers_exact]
  constructor
  · rintro ⟨bs,bl,valid,hitsAll⟩
    have len : bs.length = rs.length := by simpa [profiles] using bl
    let center (i : Fin rs.length) := bs[i.val]'(by rw [len]; exact i.isLt)
    refine ⟨center,fun i => valid _ (List.getElem_mem _),fun x hx => ?_⟩
    obtain ⟨q,hq,hy⟩ := List.any_eq_true.mp (hitsAll x hx)
    obtain ⟨j,hj,atJ⟩ := List.mem_iff_getElem.mp hq
    have inside : j < rs.length := by simpa [profiles,List.length_zip,len] using hj
    refine ⟨⟨j,inside⟩,?_⟩
    rw [← atJ,List.getElem_zip] at hy
    simpa [profiles,center] using hy
  · rintro ⟨center,valid,hitsAll⟩
    refine ⟨List.ofFn center,by simp [profiles],?_,fun x hx => ?_⟩
    · intro b hb
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb
      exact valid i
    · obtain ⟨i,yes⟩ := hitsAll x hx
      have j : i.val < ((profiles s rs).zip (List.ofFn center)).length := by
        simp [profiles,List.length_zip]
      apply List.any_eq_true.mpr
      refine ⟨((profiles s rs).zip (List.ofFn center))[i.val],List.getElem_mem j,?_⟩
      simpa [List.getElem_zip,profiles] using yes

def Local (s : List Nat) (rs : Rows) (d : Shift) (a : Nat → Bool) : Prop :=
  ∀ r ∈ rs, SupportPeel.pins s r.1 ≠ [] →
    ∃ l k, (l,k) ∈ r.1.zipIdx ∧ l.1 ∈ s ∧ a l.1 + d (r.2,k) = l.2

private theorem miss_value (a e sign : Bool) : a + e ≠ sign ↔ a = !(sign + e) := by
  cases a <;> cases e <;> cases sign <;> decide

private theorem force_miss (a sign : Bool) : a + (sign + !a) ≠ sign := by
  cases a <;> cases sign <;> decide

theorem no_cover_local {s : List Nat} {rs : Rows} (short : s.length ≤ 3) (unique : s.Nodup)
    (nocover : covers (profiles s rs) = false) (d : Shift) : ∃ a, Local s rs d a := by
  classical
  let occurs (r : Row) (v : Nat) := ∃ p : Literal Nat × Nat, p ∈ r.1.zipIdx ∧ p.1.1 = v
  let value (r : Row) (v : Nat) :=
    if h : occurs r v then
      let p := Classical.choose h
      !(p.1.2 + d (r.2,p.2))
    else false
  let center (i : Fin rs.length) := point s (value rs[i.val])
  have no : ¬ ∀ x ∈ patterns, ∃ i : Fin rs.length,
      hit (profile s rs[i.val].1) (center i) x = true := by
    intro full
    have yes := (cover_indexed s rs).mpr ⟨center,fun _ => point_listed _ _,full⟩
    simp [nocover] at yes
  push Not at no
  obtain ⟨x,_,misses⟩ := no
  let a (v : Nat) := bit x (s.idxOf v)
  refine ⟨a,fun r hr touched => ?_⟩
  obtain ⟨j,hj,atJ⟩ := List.mem_iff_getElem.mp hr
  let i : Fin rs.length := ⟨j,hj⟩
  have atI : rs[i.val] = r := atJ
  have miss : hit (profile s r.1) (point s (value r)) x ≠ true := by
    simpa only [center,atI] using misses i
  by_contra fails
  apply miss
  refine (hit_iff short unique).mpr ⟨touched,fun v vp => ?_⟩
  obtain ⟨vs,l,hl,lv⟩ := (mem_pins s r.1 v).mp vp
  obtain ⟨k,loc⟩ := List.mem_iff_getElem?.mp hl
  have exist : occurs r v := ⟨(l,k),List.mk_mem_zipIdx_iff_getElem?.mpr loc,lv⟩
  rw [point_value short vs]
  change (if h : occurs r v then
    !((Classical.choose h).1.2 + d (r.2,(Classical.choose h).2)) else false) = _
  rw [dite_eq_left exist]
  let p := Classical.choose exist
  have saved : p ∈ r.1.zipIdx ∧ p.1.1 = v := Classical.choose_spec exist
  have wrong : a p.1.1 + d (r.2,p.2) ≠ p.1.2 :=
    fun y => fails ⟨p.1,p.2,saved.1,saved.2 ▸ vs,y⟩
  have same := (miss_value _ _ _).mp wrong
  rw [saved.2] at same
  exact same.symm

theorem cover_bad_offset {s : List Nat} {rs : Rows} (short : s.length ≤ 3) (unique : s.Nodup)
    (rowIds : (rs.map Prod.snd).Nodup) (covered : covers (profiles s rs) = true) :
    ∃ d : Shift, ¬ ∃ a, Local s rs d a := by
  classical
  obtain ⟨center,_,hitAll⟩ := (cover_indexed s rs).mp covered
  have idUnique : Function.Injective (fun i : Fin rs.length => rs[i.val].2) := by
    intro i j eq
    have same : (rs.map Prod.snd)[i.val]'(by simp) = (rs.map Prod.snd)[j.val]'(by simp) := by simpa
    exact Fin.ext (rowIds.getElem_inj_iff.mp same)
  let offset (i : Fin rs.length) (k : Nat) :=
    (rs[i.val].1[k]?.map fun l => l.2 + !(bit (center i) (s.idxOf l.1))).getD false
  let d (jk : Nat × Nat) := if h : ∃ i : Fin rs.length, rs[i.val].2 = jk.1 then
      offset (Classical.choose h) jk.2 else false
  have offset_at (i : Fin rs.length) (k : Nat) : d (rs[i.val].2,k) = offset i k := by
    have here : ∃ j : Fin rs.length, rs[j.val].2 = rs[i.val].2 := ⟨i,rfl⟩
    change (if h : ∃ j : Fin rs.length, rs[j.val].2 = rs[i.val].2 then
      offset (Classical.choose h) k else false) = offset i k
    rw [dite_eq_left here,idUnique (Classical.choose_spec here)]
  refine ⟨d,?_⟩
  rintro ⟨a,ha⟩
  obtain ⟨i,hi⟩ := hitAll (point s a) (point_listed s a)
  obtain ⟨touched,values⟩ := (hit_iff short unique).mp hi
  obtain ⟨l,k,used,onScope,succeeds⟩ := ha rs[i.val] (List.getElem_mem _) touched
  have found := List.mk_mem_zipIdx_iff_getElem?.mp used
  have vp := (mem_pins s rs[i.val].1 l.1).mpr
    ⟨onScope,l,List.mem_iff_getElem?.mpr ⟨k,found⟩,rfl⟩
  have centerEq := (values l.1 vp).trans (point_value short onScope a)
  rw [offset_at] at succeeds
  simp only [offset,found,Option.map_some,Option.getD_some,centerEq] at succeeds
  exact force_miss _ _ succeeds

theorem no_cover_iff {s : List Nat} {rs : Rows} (short : s.length ≤ 3) (unique : s.Nodup)
    (rowIds : (rs.map Prod.snd).Nodup) :
    covers (profiles s rs) = false ↔ ∀ d : Shift, ∃ a, Local s rs d a := by
  constructor
  · exact no_cover_local short unique
  · intro uniform
    cases hc : covers (profiles s rs) with
    | false => rfl
    | true =>
      obtain ⟨d,fail⟩ := cover_bad_offset short unique rowIds hc
      exact (fail (uniform d)).elim

end BooleanWitnessAlgebra.Conditional.Syndrome.BoxScope
