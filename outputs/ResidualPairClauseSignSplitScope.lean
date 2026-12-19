import ResidualPairClauseSignSplit

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.PairBatch.SignSplit

open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 2000000

def signedScope (b : ClauseBlock) : Clause Nat := (rows b).flatten

def Separate (bs : List ClauseBlock) : Prop :=
  bs.Pairwise (fun b c => (signedScope b).Disjoint (signedScope c))

private theorem positive_inj : Function.Injective positive := by
  intro i j same
  have eq := congrArg Prod.fst same
  change 3*i+1 = 3*j+1 at eq
  omega

private theorem relay_inj : Function.Injective relay := by
  intro i j same
  have eq := congrArg Prod.fst same
  change 3*i+2 = 3*j+2 at eq
  omega

private theorem root_inj : Function.Injective root := by
  rintro ⟨u,b⟩ ⟨v,c⟩ eq
  simp only [root,Prod.mk.injEq] at eq ⊢
  exact ⟨by omega,eq.2⟩

private theorem pair_inj {i j p q : Nat} (eq : Nat.pair i j = Nat.pair p q) : i = p ∧ j = q := by
  simpa only [Nat.unpair_pair,Prod.mk.injEq] using congrArg Nat.unpair eq

private theorem feed_used {i : Nat} {target l : L} :
    l ∈ signedScope (feed i target) ↔
      l = neg (positive i) ∨ l = neg (relay i) ∨ l = target := by
  simp [signedScope,rows,feed,or_comm,or_left_comm]

theorem chain_used {target l : L} {ids : List Nat} {b : ClauseBlock}
    (hb : b ∈ chain target ids) (hit : l ∈ signedScope b) :
    (∃ i ∈ ids, l = neg (positive i) ∨ l = neg (relay i)) ∨
      (∃ i ∈ ids.drop 1, l = relay i) ∨ l = target := by
  induction ids with
  | nil => simp [chain_nil] at hb
  | cons i tail ih =>
    rw [chain_cons] at hb
    rcases List.mem_cons.mp hb with rfl | other
    · rcases feed_used.mp hit with h | h | h
      · exact Or.inl ⟨i,List.mem_cons_self,Or.inl h⟩
      · exact Or.inl ⟨i,List.mem_cons_self,Or.inr h⟩
      · cases tail with
        | nil => exact Or.inr (Or.inr h)
        | cons j js => exact Or.inr (Or.inl ⟨j,List.mem_cons_self,h⟩)
    · rcases ih other with ⟨j,hj,h⟩ | ⟨j,hj,h⟩ | h
      · exact Or.inl ⟨j,List.mem_cons_of_mem _ hj,h⟩
      · exact Or.inr (Or.inl ⟨j,List.mem_of_mem_drop hj,h⟩)
      · exact Or.inr (Or.inr h)

theorem chain_separate (l : L) (ids : List Nat) (nd : ids.Nodup) : Separate (chain (root l) ids) := by
  induction ids with
  | nil => simp [Separate,chain_nil]
  | cons i tail ih =>
    obtain ⟨free,distinct⟩ := List.nodup_cons.mp nd
    rw [chain_cons]
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih distinct⟩
    cases tail with
    | nil => simp [chain_nil]
    | cons j js =>
      intro b hb
      apply List.disjoint_left.mpr
      intro x hx hy
      rcases feed_used.mp hx with h | h | h <;> rw [h] at hy
      · rcases chain_used hb hy with ⟨k,hk,same | same⟩ | ⟨k,hk,same⟩ | same
        · exact free ((positive_inj (congrArg neg same)) ▸ hk)
        · have eq := congrArg Prod.fst same
          simp [positive,relay,neg] at eq
          omega
        · have eq := congrArg Prod.snd same
          simp [positive,relay,neg] at eq
        · have eq := congrArg Prod.fst same
          simp [positive,root,neg] at eq
          omega
      · rcases chain_used hb hy with ⟨k,hk,same | same⟩ | ⟨k,hk,same⟩ | same
        · have eq := congrArg Prod.fst same
          simp [positive,relay,neg] at eq
          omega
        · exact free ((relay_inj (congrArg neg same)) ▸ hk)
        · have eq := congrArg Prod.snd same
          simp [relay,neg] at eq
        · have eq := congrArg Prod.fst same
          simp [relay,root,neg] at eq
          omega
      · change relay j ∈ signedScope b at hy
        rcases chain_used hb hy with ⟨k,hk,same | same⟩ | ⟨k,hk,same⟩ | same
        · have eq := congrArg Prod.snd same
          simp [positive,relay,neg] at eq
        · have eq := congrArg Prod.snd same
          simp [relay,neg] at eq
        · exact (List.nodup_cons.mp distinct).1 ((relay_inj same) ▸ hk)
        · have eq := congrArg Prod.fst same
          simp [relay,root] at eq
          omega

private theorem row_scope {p : Clause Nat × Nat} {x : L} (hx : x ∈ signedScope (rowBlock p)) :
    ∃ j, x = positive (Nat.pair p.2 j) := by
  simp only [signedScope,rows,rowBlock,Option.toList_none,List.flatten_cons,
    List.flatten_nil,List.append_nil] at hx
  obtain ⟨_,ht,rfl⟩ := List.mem_map.mp hx
  obtain ⟨⟨k,j⟩,_,rfl⟩ := List.mem_map.mp ht
  exact ⟨j,rfl⟩

private theorem chain_key {l x : L} {ids : List Nat} {b : ClauseBlock}
    (hb : b ∈ chain (root l) ids) (hx : x ∈ signedScope b) :
    (x.1 % 3 = 0 ∧ x = root l) ∨ (x.1 % 3 ≠ 0 ∧ x.1 / 3 ∈ ids) := by
  rcases chain_used hb hx with ⟨j,hj,rfl | rfl⟩ | ⟨j,hj,rfl⟩ | rfl
  · exact Or.inr ⟨by simp only [positive,neg]; omega,by simpa only [positive,neg,show (3*j+1)/3 = j by omega] using hj⟩
  · exact Or.inr ⟨by simp only [relay,neg]; omega,by simpa only [relay,neg,show (3*j+2)/3 = j by omega] using hj⟩
  · exact Or.inr ⟨by simp only [relay]; omega,
      by simpa only [relay,show (3*j+2)/3 = j by omega] using List.mem_of_mem_drop hj⟩
  · exact Or.inl ⟨by simp [root],rfl⟩

private theorem row_chain_disjoint (p : Clause Nat × Nat) {l : L} {ids : List Nat} {b : ClauseBlock}
    (hb : b ∈ chain (root l) ids) : (signedScope (rowBlock p)).Disjoint (signedScope b) := by
  apply List.disjoint_left.mpr
  intro x hx hy
  obtain ⟨j,rfl⟩ := row_scope hx
  rcases chain_used hb hy with ⟨k,hk,same | same⟩ | ⟨k,hk,same⟩ | same
  · have eq := congrArg Prod.snd same
    simp [positive,neg] at eq
  · have eq := congrArg Prod.snd same
    simp [positive,relay,neg] at eq
  · have eq := congrArg Prod.fst same
    simp [positive,relay] at eq
    omega
  · have eq := congrArg Prod.fst same
    simp [positive,root] at eq
    omega

theorem tagged_addresses (f : CNF Nat) : ((tagged f).map Prod.snd).Nodup := by
  have compare (p : Clause Nat × Nat) :
      (markRow p).map Prod.snd = (p.1.zipIdx.map Prod.snd).map (Nat.pair p.2) := by
    simp only [markRow,List.map_map,Function.comp_def]
  rw [tagged,List.map_flatMap,List.nodup_flatMap]
  constructor
  · intro p _
    rw [compare]
    exact (List.nodup_zipIdx_map_snd p.1).map (fun _ _ h => (pair_inj h).2)
  · have nd : f.zipIdx.Pairwise (fun p q => p.2 ≠ q.2) := by
      simpa only [List.Nodup,List.pairwise_map] using List.nodup_zipIdx_map_snd f
    apply nd.imp
    intro p q diff
    apply List.disjoint_left.mpr
    intro j hp hq
    change j ∈ (markRow p).map Prod.snd at hp
    change j ∈ (markRow q).map Prod.snd at hq
    rw [compare] at hp hq
    obtain ⟨a,_,same⟩ := List.mem_map.mp hp
    obtain ⟨b,_,eq⟩ := List.mem_map.mp hq
    exact diff (pair_inj (same.trans eq.symm)).1

theorem group_addresses (f : CNF Nat) (l : L) : (group (tagged f) l).Nodup :=
  (tagged_addresses f).sublist (List.filter_sublist.map _)

theorem compile_separate (f : CNF Nat) : Separate (compile f) := by
  unfold Separate compile
  rw [List.pairwise_append]
  refine ⟨?_,?_,?_⟩
  · rw [List.pairwise_map]
    have nd : f.zipIdx.Pairwise (fun p q => p.2 ≠ q.2) := by
      simpa only [List.Nodup,List.pairwise_map] using List.nodup_zipIdx_map_snd f
    apply nd.imp
    intro p q neq
    apply List.disjoint_left.mpr
    intro j first second
    obtain ⟨a,rfl⟩ := row_scope first
    obtain ⟨b,same⟩ := row_scope second
    exact neq (pair_inj (positive_inj same)).1
  · rw [List.pairwise_flatMap]
    refine ⟨fun l _ => chain_separate l _ (group_addresses f l),?_⟩
    apply (List.nodup_dedup f.flatten).imp
    intro l m distinct b hb c hc
    apply List.disjoint_left.mpr
    intro x hx hy
    rcases chain_key hb hx with ⟨zero,h⟩ | ⟨nonzero,h⟩ <;>
      rcases chain_key hc hy with ⟨zero',h'⟩ | ⟨nonzero',h'⟩
    · exact distinct (root_inj (h.symm.trans h'))
    · exact nonzero' zero
    · exact nonzero zero'
    · exact distinct (Option.some.inj ((tagged_lookup (mem_group.mp h)).symm.trans (tagged_lookup (mem_group.mp h'))))
  · intro b hb c hc
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hb
    obtain ⟨l,_,hl⟩ := List.mem_flatMap.mp hc
    exact row_chain_disjoint p hl

theorem compile_shape (f : CNF Nat) {b : ClauseBlock} (hb : b ∈ compile f) :
    (∃ p ∈ f.zipIdx, b = rowBlock p) ∨ ∃ i l, b = feed i l := by
  rcases List.mem_append.mp hb with left | right
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp left
    exact Or.inl ⟨p,hp,rfl⟩
  · obtain ⟨l,_,hm⟩ := List.mem_flatMap.mp right
    obtain ⟨⟨i,k⟩,_,rfl⟩ := List.mem_map.mp hm
    exact Or.inr ⟨i,k,rfl⟩

theorem compile_width (f : CNF Nat) (width : ∀ r ∈ f,r.length ≤ 3) :
    ∀ r ∈ flatten (compile f),r.length ≤ 3 := by
  intro r hr
  obtain ⟨b,hb,which⟩ := List.mem_flatMap.mp hr
  rcases compile_shape f hb with ⟨p,hp,rfl⟩ | ⟨i,l,rfl⟩
  · simp [rows,rowBlock] at which
    simpa [which,rowBlock,markRow] using width p.1 (List.fst_mem_of_mem_zipIdx hp)
  · simp [rows,feed] at which
    rcases which with rfl | rfl <;> exact (show 2 ≤ 3 by decide)

def PairForm (b : ClauseBlock) : Prop :=
  (b.2 = none ∧ b.1.length ≤ 3) ∨ ∃ x y z : L, b = ([x,z],some [y,z])

def PairedSAT : Set (List ClauseBlock) :=
  {bs | Separate bs ∧ (∀ b ∈ bs, PairForm b) ∧ (flatten bs).Satisfiable}

theorem compile_paired_iff (f : CNF Nat) : compile f ∈ PairedSAT ↔ f ∈ ThreeSAT := by
  change (Separate (compile f) ∧ (∀ b ∈ compile f, PairForm b) ∧ (flatten (compile f)).Satisfiable) ↔
    (∀ c ∈ f, c.length ≤ 3) ∧ f.Satisfiable
  rw [compile_models]
  constructor
  · rintro ⟨_,form,sat⟩
    refine ⟨?_,sat⟩
    intro c hc
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hc
    have hp : (f[i],i) ∈ f.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi)
    have included : rowBlock (f[i],i) ∈ compile f := List.mem_append_left _ (List.mem_map_of_mem hp)
    rcases form _ included with ⟨_,bound⟩ | ⟨x,y,z,impossible⟩
    · simpa [rowBlock,markRow] using bound
    · cases congrArg Prod.snd impossible
  · rintro ⟨width,sat⟩
    refine ⟨compile_separate f,?_,sat⟩
    intro b hb
    rcases compile_shape f hb with ⟨p,hp,rfl⟩ | ⟨i,l,rfl⟩
    · exact Or.inl ⟨rfl,by simpa [rowBlock,markRow] using width p.1 (List.fst_mem_of_mem_zipIdx hp)⟩
    · exact Or.inr ⟨neg (positive i),neg (relay i),l,rfl⟩

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.PairBatch.SignSplit
