import ResidualSemanticSupportSplitRetagTseitin

/-! Distinctness of the per-clause split encoding used by the expander lower bound. -/
namespace CanonicalResidual.SemanticSupport.SplitRetag

open Cslib Cslib.Logic.PL BitString Finset
open SinglePairPivot (rowCount)

private theorem parity_rows_nodup {E : Type*} [DecidableEq E] (B : Finset E) (bit : Bool) :
    (CNF.parityOnEq B bit).Nodup := by
  unfold CNF.parityOnEq
  refine (Finset.nodup_toList _).map_on ?_
  intro A hA D hD same
  have inside (S : Finset E) (hS : S ∈ ({A ∈ B.powerset | parityOn B (fun i => decide (i ∈ A)) ≠ bit} : Finset (Finset E)).toList) : S ⊆ B :=
    mem_powerset.mp (mem_filter.mp (Finset.mem_toList.mp hS)).1
  ext e
  by_cases live : e ∈ B
  · have l : (e,!(decide (e ∈ A))) ∈ Clause.exclude B (fun i => decide (i ∈ A)) := Clause.mem_exclude.mpr ⟨live,rfl⟩
    have signs := (Clause.mem_exclude.mp (same ▸ l)).2
    simpa using signs
  · exact iff_of_false (fun he => live (inside A hA he)) (fun he => live (inside D hD he))

private theorem incidence_injective {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (ends : E → Sym2 V) (connected : (Multigraph.toSimpleGraph ends).Connected)
    (many : 3 ≤ Fintype.card V) : Function.Injective (Multigraph.incidence ends) := by
  intro v w equal
  by_contra distinct
  let cut : Finset V := {v,w}
  have proper : cut ≠ univ := by
    intro all
    have size : cut.card = 2 := card_pair_eq_two_iff.mpr distinct
    rw [all,card_univ] at size
    omega
  obtain ⟨e,he⟩ := ((Multigraph.connected_toSimpleGraph_iff ends).mp connected).2 cut ⟨v,by simp [cut]⟩ proper
  obtain ⟨x,hx,y,hy,endsEq⟩ := Multigraph.mem_edgeCut.mp he
  have away : y ≠ v ∧ y ≠ w := by simpa [cut,Finset.mem_compl] using hy
  change x ∈ ({v,w} : Finset V) at hx
  rcases (show x = v ∨ x = w by simpa using hx) with left | right
  · subst x
    have iv := (Multigraph.mem_incidence_of_ends_eq (v := v) endsEq).mpr ⟨Or.inl rfl,away.1.symm⟩
    have iw := (Multigraph.mem_incidence_of_ends_eq (v := w) endsEq).mp (equal ▸ iv)
    exact iw.1.elim (fun eq => distinct eq.symm) away.2.symm
  · subst x
    have iw := (Multigraph.mem_incidence_of_ends_eq (v := w) endsEq).mpr ⟨Or.inl rfl,away.2.symm⟩
    have iv := (Multigraph.mem_incidence_of_ends_eq (v := v) endsEq).mp (equal.symm ▸ iw)
    exact iv.1.elim distinct away.1.symm

theorem tseitin_nodup {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (ends : E → Sym2 V) (charge : V → Bool) (connected : (Multigraph.toSimpleGraph ends).Connected)
    (many : 3 ≤ Fintype.card V) : (CNF.tseitinFormula ends charge).Nodup := by
  unfold CNF.tseitinFormula
  apply List.nodup_flatMap.mpr
  refine ⟨fun v _ => parity_rows_nodup _ _,(Finset.nodup_toList univ).imp ?_⟩
  intro v w apart
  apply List.disjoint_left.mpr
  intro r hv hw
  obtain ⟨a,ha⟩ := CNF.exists_eq_exclude_of_mem_parityOnEq hv
  obtain ⟨b,hb⟩ := CNF.exists_eq_exclude_of_mem_parityOnEq hw
  have incidence (B : Finset E) (y : E → Bool) : ((Clause.exclude B y).map Prod.fst).toFinset = B := by
    simp [Clause.exclude,List.map_map,Function.comp_def]
  have scopes := congrArg (fun x : Clause E => (x.map Prod.fst).toFinset) (ha.symm.trans hb)
  rw [incidence,incidence] at scopes
  exact apart (incidence_injective ends connected many scopes)

private theorem aux_every {A : Type*} (aux : A → Prop) (fresh : Nat → A) (j : Nat)
    (carry : Literal A) (rest : Clause A) (head : aux carry.1 ∨ 3 ≤ rest.length)
    (all : ∀ k, aux (fresh k)) :
    ∀ q ∈ Clause.splitAux fresh j carry rest, ∃ l ∈ q, aux l.1 := by
  fun_induction Clause.splitAux fresh j carry rest with
  | case1 j carry a b c rs ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | tail
    · exact ⟨(fresh j,true),by simp,all j⟩
    · exact ih (Or.inl (all j)) q tail
  | case2 j carry rest small =>
    intro q hq
    obtain rfl := List.mem_singleton.mp hq
    refine ⟨carry,List.mem_cons_self,head.resolve_right ?_⟩
    rcases rest with _ | ⟨a,_ | ⟨b,_ | ⟨c,rs⟩⟩⟩
    · simp
    · simp
    · simp
    · exact (small a b c rs rfl).elim

private theorem coded_has_aux (name : SplitName ↪ Nat) (i : Nat) (r : Clause Nat) (large : 3 < r.length)
    {q : Clause Nat} (used : q ∈ coded name i r) : ∃ j b, (name (.inr (i,j)),b) ∈ q := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp used
  cases r with
  | nil => simp at large
  | cons l rest =>
    have enough : 3 ≤ (Clause.relabel (Sum.inl : Nat → SplitName) rest).length := by
      rw [Clause.length_relabel]
      simp only [List.length_cons] at large
      omega
    obtain ⟨⟨x,b⟩,hl,j,hj⟩ := aux_every (fun x : SplitName => ∃ j, x = .inr (i,j))
      (fun j => Sum.inr (i,j)) 0 (Sum.inl l.1,l.2) (Clause.relabel Sum.inl rest) (Or.inr enough)
      (fun j => ⟨j,rfl⟩) p hp
    change x = Sum.inr (i,j) at hj
    subst x
    exact ⟨j,b,List.mem_map_of_mem (f := Prod.map (name : SplitName → Nat) id) hl⟩

private theorem coded_aux_pos (name : SplitName ↪ Nat) {i p j : Nat} {b : Bool} {r q : Clause Nat}
    (used : q ∈ coded name i r) (occurs : (name (.inr (p,j)),b) ∈ q) : p = i ∧ j < r.length-3 := by
  have appears := (coded_flatten name i r).mem_iff.mp (List.mem_flatten.mpr ⟨q,used,occurs⟩)
  rcases List.mem_append.mp appears with old | link
  · obtain ⟨⟨x,s⟩,_,eq⟩ := List.mem_map.mp old
    exact (Sum.inl_ne_inr (name.injective (congrArg Prod.fst eq))).elim
  · obtain ⟨k,hk,hl⟩ := List.mem_flatMap.mp link
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    have h : name (.inr (p,j)) = name (.inr (i,k)) := hl.elim (congrArg Prod.fst) (congrArg Prod.fst)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inr.inj (name.injective h))
    exact ⟨rfl,List.mem_range.mp hk⟩

private theorem coded_short (name : SplitName ↪ Nat) (i : Nat) (r : Clause Nat) (short : r.length ≤ 3) :
    coded name i r = [base name r] := by
  rcases r with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,rs⟩⟩⟩⟩
  all_goals first | rfl | (simp only [List.length_cons] at short; omega)

private theorem count_le_rowCount (f : CNF Nat) (r : Clause Nat) (l : Literal Nat) (hl : l ∈ r) :
    f.count r ≤ rowCount f l := by
  induction f with
  | nil => rfl
  | cons q qs ih =>
    by_cases eq : q = r
    · subst q
      simpa only [List.count_cons,beq_self_eq_true,ite_true,rowCount,List.countP_cons,
        List.contains_iff_mem.mpr hl] using Nat.add_le_add_right ih 1
    · simp only [List.count_cons,beq_iff_eq,eq,ite_false,rowCount,List.countP_cons]
      exact ih.trans (Nat.le_add_right ..)

theorem nodup_split (name : SplitName ↪ Nat) {s : CNF Nat} (nodup : s.Nodup) :
    (s.to3CNF.relabel name).Nodup := by
  rw [← encoded_formula]
  apply List.nodup_flatMap.mpr
  constructor
  · rintro ⟨r,i⟩ hi
    change (coded name i r).Nodup
    by_cases long : 3 < r.length
    · apply List.nodup_iff_count.mpr
      intro p
      by_cases used : p ∈ coded name i r
      · obtain ⟨j,b,h⟩ := coded_has_aux name i r long used
        have fit := (coded_aux_pos name used h).2
        have freq := split_aux_rowCount name s i j r (List.mem_zipIdx_iff_getElem?.mp hi) fit b
        have included : (coded name i r).Sublist (encoded name s.zipIdx) := by
          have one : [(r,i)].Sublist s.zipIdx := List.singleton_sublist.mpr hi
          simpa [encoded] using one.flatMap (fun p => coded name p.2 p.1)
        rw [← encoded_formula] at freq
        exact ((included.count_le p).trans (count_le_rowCount _ _ _ h)).trans_eq freq
      · simp [List.count_eq_zero_of_not_mem used]
    · simp [coded_short name i r (by omega)]
  · have distinct : s.zipIdx.Pairwise (fun x y => x.2 ≠ y.2) := by
      simpa only [List.Nodup,List.pairwise_map] using List.nodup_zipIdx_map_snd s
    apply distinct.imp_of_mem
    intro a d ha hd apart
    apply List.disjoint_left.mpr
    intro q hq hOther
    by_cases longA : 3 < a.1.length
    · obtain ⟨j,b,l⟩ := coded_has_aux name a.2 a.1 longA hq
      exact apart (coded_aux_pos name hOther l).1
    by_cases longD : 3 < d.1.length
    · obtain ⟨j,b,l⟩ := coded_has_aux name d.2 d.1 longD hOther
      exact apart (coded_aux_pos name hq l).1.symm
    have baseInj : Function.Injective (base name) := by
      unfold base Clause.relabel
      apply List.map_injective_iff.mpr
      rintro ⟨p,b⟩ ⟨t,c⟩ equal
      obtain ⟨same,sign⟩ := Prod.mk.inj equal
      exact Prod.ext (Sum.inl.inj (name.injective same)) sign
    change q ∈ coded name a.2 a.1 at hq
    change q ∈ coded name d.2 d.1 at hOther
    rw [coded_short name a.2 a.1 (by omega)] at hq
    rw [coded_short name d.2 d.1 (by omega)] at hOther
    have same := baseInj ((List.mem_singleton.mp hq).symm.trans (List.mem_singleton.mp hOther))
    obtain ⟨insideA,atA⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp ha)
    obtain ⟨insideD,atD⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hd)
    exact apart (nodup.getElem_inj_iff.mp (atA.trans (same.trans atD.symm)))

end CanonicalResidual.SemanticSupport.SplitRetag
