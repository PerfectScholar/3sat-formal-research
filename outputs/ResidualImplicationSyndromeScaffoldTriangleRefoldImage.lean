import ResidualImplicationSyndromeScaffoldTriangleRefold
import ResidualImplicationSyndromeScaffoldTriangleCellFixed

namespace CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.TriangleCell.Refold

open Cslib.Logic.PL
open Barrier (Triple render)

set_option maxHeartbeats 2500000
set_option maxRecDepth 15000

def encodePorts (t : Triple) : Triple := (port t.1,port t.2.1,port t.2.2)

def encoded (t : Triple) (i : Nat) : Cell :=
  (encodePorts t,(edge i 0,edge i 1,edge i 2),(edge i 3,edge i 4,edge i 5),(edge i 6,edge i 7,edge i 8))

private def center (i : Nat) : Triple := (edge i 0,edge i 1,edge i 2)

private def mates (t : Triple) (i : Nat) (j : Fin 3) : Triple :=
  ![(port t.1,edge i 0,edge i 3),(port t.2.1,edge i 1,edge i 4),(port t.2.2,edge i 2,edge i 5)] j

private def lower (i : Nat) (j : Fin 3) : Triple :=
  ![(edge i 3,edge i 6,edge i 8),(edge i 4,edge i 6,edge i 7),(edge i 5,edge i 7,edge i 8)] j

private theorem edge_eq {i j : Nat} {a b : Fin 9} : edge i a = edge j b ↔ i = j ∧ a = b := by
  constructor
  · intro h
    have e : (Sum.inr (i,a) : Label) = Sum.inr (j,b) := name_injective h
    simpa using e
  · rintro ⟨rfl,rfl⟩
    rfl

private theorem port_ne_edge (v i : Nat) (j : Fin 9) : port v ≠ edge i j := by
  intro h
  have e : (Sum.inl v : Label) = Sum.inr (i,j) := name_injective h
  cases e

private theorem center_eq {i j : Nat} : center i = center j ↔ i = j := by
  constructor
  · intro eq
    exact (edge_eq.mp (congrArg Prod.fst eq)).1
  · rintro rfl
    rfl

theorem rows_encoded (t : Triple) (i : Nat) : rows (encoded t i) = cell t i := rfl

private theorem private_encoded (t : Triple) (i : Nat) :
    privateNames (encoded t i) = List.ofFn (edge i) := by
  have eq : wire (encoded t i) = edge i := by
    funext j
    fin_cases j <;> rfl
  rw [privateNames,eq]

private theorem indexed_unique {ts : List Triple} {t u : Triple} {i : Nat}
    (ht : (t,i) ∈ ts.zipIdx) (hu : (u,i) ∈ ts.zipIdx) : t = u :=
  (indexed_value ht).symm.trans (indexed_value hu)

private theorem findGet_unique {α : Type} (ls : List α) (test : α → Bool) (default a : α)
    (ha : a ∈ ls) (yes : test a = true) (unique : ∀ b ∈ ls,test b = true → b = a) :
    (ls.find? test).getD default = a := by
  cases h : ls.find? test with
  | none => exact (List.find?_eq_none.mp h a ha yes).elim
  | some b => exact unique b (List.mem_of_find?_eq_some h) (List.find?_some h)

private theorem mate_only {ts : List Triple} {t : Triple} {i : Nat} (ht : (t,i) ∈ ts.zipIdx)
    (j : Fin 3) {r : Triple} (hr : r ∈ expand ts)
    (keyed : r.2.1 = edge i (Fin.castLE (by decide) j)) (different : r ≠ center i) :
    r = mates t i j := by
  obtain ⟨⟨u,k⟩,hu,inside⟩ := List.mem_flatMap.mp hr
  simp only [cell,List.mem_cons,List.not_mem_nil,or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases j <;>
    simp [edge_eq,Fin.castLE] at keyed
  all_goals
    subst k
    first
    | exact (different rfl).elim
    | rw [indexed_unique ht hu]
      rfl

private theorem lower_only {ts : List Triple} {i : Nat} (j : Fin 3) {r : Triple}
    (hr : r ∈ expand ts) (keyed : r.1 = edge i ⟨j.val+3,by omega⟩) :
    r = lower i j := by
  obtain ⟨⟨t,k⟩,_,inside⟩ := List.mem_flatMap.mp hr
  simp only [cell,List.mem_cons,List.not_mem_nil,or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases j <;>
    simp [edge_eq,port_ne_edge] at keyed
  all_goals subst k; rfl

private theorem mate_lookup {ts input : List Triple} (same : ∀ r,r ∈ input ↔ r ∈ expand ts)
    {t : Triple} {i : Nat} (ht : (t,i) ∈ ts.zipIdx) (j : Fin 3) :
    secondAt input (center i) (edge i (Fin.castLE (by decide) j)) = mates t i j := by
  have used : mates t i j ∈ expand ts := by
    apply List.mem_flatMap.mpr
    refine ⟨(t,i),ht,?_⟩
    fin_cases j <;> simp [mates,cell]
  have second : (mates t i j).2.1 = edge i (Fin.castLE (by decide) j) := by
    fin_cases j <;> rfl
  have different : mates t i j ≠ center i := by
    intro eq
    have e := congrArg Prod.fst eq
    fin_cases j <;> exact port_ne_edge _ _ _ e
  apply findGet_unique input _ _ _ ((same _).mpr used) (by simp [different,second])
  intro r hr ok
  have ⟨ne,eq⟩ : r ≠ center i ∧ r.2.1 = edge i (Fin.castLE (by decide) j) := by simpa using ok
  exact mate_only ht j ((same _).mp hr) eq ne

private theorem lower_lookup {ts input : List Triple} (same : ∀ r,r ∈ input ↔ r ∈ expand ts)
    {t : Triple} {i : Nat} (ht : (t,i) ∈ ts.zipIdx) (j : Fin 3) :
    firstAt input (edge i ⟨j.val+3,by omega⟩) = lower i j := by
  have used : lower i j ∈ expand ts := by
    apply List.mem_flatMap.mpr
    refine ⟨(t,i),ht,?_⟩
    fin_cases j <;> simp [lower,cell]
  have first : (lower i j).1 = edge i ⟨j.val+3,by omega⟩ := by fin_cases j <;> rfl
  apply findGet_unique input _ _ _ ((same _).mpr used) (by simp [first])
  intro r hr ok
  exact lower_only j ((same _).mp hr) (beq_iff_eq.mp ok)

private theorem propose_center {ts input : List Triple} (same : ∀ r,r ∈ input ↔ r ∈ expand ts)
    {t : Triple} {i : Nat} (ht : (t,i) ∈ ts.zipIdx) :
    propose input (center i) = encoded t i := by
  let a0 := secondAt input (center i) (edge i 0)
  let b0 := secondAt input (center i) (edge i 1)
  let c0 := secondAt input (center i) (edge i 2)
  change ((a0.1,b0.1,c0.1),center i,(a0.2.2,b0.2.2,c0.2.2),
    ((firstAt input a0.2.2).2.1,(firstAt input b0.2.2).2.2,(firstAt input a0.2.2).2.2)) = encoded t i
  have a : secondAt input (center i) (edge i 0) = mates t i 0 := mate_lookup same ht 0
  have b : secondAt input (center i) (edge i 1) = mates t i 1 := mate_lookup same ht 1
  have c : secondAt input (center i) (edge i 2) = mates t i 2 := mate_lookup same ht 2
  have x : firstAt input (edge i 3) = lower i 0 := lower_lookup same ht 0
  have y : firstAt input (edge i 4) = lower i 1 := lower_lookup same ht 1
  dsimp only [a0,b0,c0]
  rw [a,b,c]
  simp [mates,x,y,lower,encoded,encodePorts,center]

private theorem no_mate_key {ts : List Triple} {r : Triple} (hr : r ∈ expand ts)
    {x : Nat} (bad : (∃ v,x = port v) ∨ (∃ (i : Nat) (j : Fin 3), x = edge i ⟨j.val+3,by omega⟩)) :
    r.2.1 ≠ x := by
  obtain ⟨⟨t,k⟩,_,inside⟩ := List.mem_flatMap.mp hr
  simp only [cell,List.mem_cons,List.not_mem_nil,or_false] at inside
  rcases bad with ⟨v,rfl⟩ | ⟨i,j,rfl⟩
  · rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact (port_ne_edge _ _ _).symm
  · rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases j <;>
      simp [edge_eq]

private theorem other_anchor_bad {ts input : List Triple} (same : ∀ r,r ∈ input ↔ r ∈ expand ts)
    (r : Triple)
    (bad : (∃ v,r.1 = port v) ∨ (∃ (i : Nat) (j : Fin 3), r.1 = edge i ⟨j.val+3,by omega⟩)) :
    plausible input (propose input r) ≠ true := by
  intro h
  have noMate : secondAt input r r.1 = (0,0,0) := by
    unfold secondAt
    rw [List.find?_eq_none.mpr (fun w hw ok =>
      no_mate_key ((same _).mp hw) bad (by simpa using (Bool.and_eq_true_iff.mp ok).2))]
    rfl
  have separated : ∀ v ∈ Barrier.names (ports (propose input r)), v ∉ privateNames (propose input r) :=
    (avoids_exact _ _).mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
  have pub : 0 ∈ Barrier.names (ports (propose input r)) := by simp [propose,noMate,Barrier.names]
  have priv : 0 ∈ privateNames (propose input r) := by
    rw [privateNames_fields]
    simp [propose,noMate,Barrier.names]
  exact separated 0 pub priv

private theorem plausible_encoded {ts input : List Triple} (same : ∀ r,r ∈ input ↔ r ∈ expand ts)
    {t : Triple} {i : Nat} (hi : (t,i) ∈ ts.zipIdx) : plausible input (encoded t i) = true := by
  simp only [plausible,Bool.and_eq_true,nodupTest_exact,avoids_exact,subsetRows_exact,rows_encoded,private_encoded]
  refine ⟨⟨List.nodup_ofFn.mpr (fun _ _ h => (edge_eq.mp h).2),?_⟩,?_⟩
  · intro v hp he
    obtain ⟨j,eq⟩ := List.mem_ofFn.mp he
    simp [encoded,encodePorts,Barrier.names] at hp
    rcases hp with e | e | e <;> exact port_ne_edge _ _ _ (e.symm.trans eq.symm)
  · intro r used
    exact (same r).mpr (List.mem_flatMap.mpr ⟨(t,i),hi,used⟩)

private theorem expanded_row_kind {t : Triple} {i : Nat} {r : Triple} (hr : r ∈ cell t i) :
    r = center i ∨ (∃ v,r.1 = port v) ∨ (∃ (k : Nat) (j : Fin 3), r.1 = edge k ⟨j.val+3,by omega⟩) := by
  simp only [cell,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨t.1,rfl⟩)
  · exact Or.inr (Or.inl ⟨t.2.1,rfl⟩)
  · exact Or.inr (Or.inl ⟨t.2.2,rfl⟩)
  · exact Or.inr (Or.inr ⟨i,0,rfl⟩)
  · exact Or.inr (Or.inr ⟨i,1,rfl⟩)
  · exact Or.inr (Or.inr ⟨i,2,rfl⟩)

private theorem collect_mem {ts input : List Triple} (same : ∀ r,r ∈ input ↔ r ∈ expand ts) (c : Cell) :
    c ∈ collect input ↔ ∃ t i,(t,i) ∈ ts.zipIdx ∧ c = encoded t i := by
  constructor
  · intro hc
    obtain ⟨made,check⟩ := List.mem_filter.mp hc
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp made
    obtain ⟨⟨t,i⟩,hi,used⟩ := List.mem_flatMap.mp ((same _).mp hr)
    rcases expanded_row_kind used with rfl | wrong
    · exact ⟨t,i,hi,propose_center same hi⟩
    · exact (other_anchor_bad same r wrong check).elim
  · rintro ⟨t,i,hi,rfl⟩
    have centerMem : center i ∈ input := (same _).mpr (List.mem_flatMap.mpr
      ⟨(t,i),hi,by simp [center,cell]⟩)
    have proposed : encoded t i ∈ input.map (propose input) :=
      List.mem_map.mpr ⟨center i,centerMem,propose_center same hi⟩
    exact List.mem_filter.mpr ⟨proposed,plausible_encoded same hi⟩

theorem refold_complete {ts input : List Triple} (nd : input.Nodup)
    (same : ∀ r,r ∈ input ↔ r ∈ expand ts) :
    ∃ out,refold input = some out ∧ out.Perm (ts.map encodePorts) := by
  let cs := collect input
  have collected (c : Cell) : c ∈ cs ↔ ∃ t i,(t,i) ∈ ts.zipIdx ∧ c = encoded t i := collect_mem same c
  have distinct : cs.Nodup := by
    unfold cs collect
    exact (nd.map (fun _ _ h => congrArg spokes h)).filter _
  have cellsPrivate : (allPrivate cs).Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨?_,?_⟩
    · intro c hc
      obtain ⟨t,i,_,rfl⟩ := (collected _).mp hc
      rw [private_encoded,List.nodup_ofFn]
      exact fun _ _ h => (edge_eq.mp h).2
    · apply List.Pairwise.imp_mem.mpr
      refine distinct.imp ?_
      intro c d ne hc hd
      obtain ⟨t,i,hi,rfl⟩ := (collected c).mp hc
      obtain ⟨u,k,hk,rfl⟩ := (collected d).mp hd
      apply List.disjoint_left.mpr
      intro v a b
      rw [private_encoded] at a b
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp a
      obtain ⟨l,e⟩ := List.mem_ofFn.mp b
      have ik := (edge_eq.mp e).1
      subst k
      exact ne (congrArg (fun r => encoded r i) (indexed_unique hi hk))
  have apart : ∀ v ∈ allPorts cs,v ∉ allPrivate cs := by
    intro v p e
    obtain ⟨c,hc,hp⟩ := List.mem_flatMap.mp p
    obtain ⟨d,hd,he⟩ := List.mem_flatMap.mp e
    obtain ⟨t,i,_,rfl⟩ := (collected c).mp hc
    obtain ⟨u,k,_,rfl⟩ := (collected d).mp hd
    rw [private_encoded] at he
    obtain ⟨j,eq⟩ := List.mem_ofFn.mp he
    simp [encoded,encodePorts,Barrier.names] at hp
    rcases hp with h | h | h <;> exact port_ne_edge _ _ _ (h.symm.trans eq.symm)
  have covers (r : Triple) : r ∈ allRows cs ↔ r ∈ input := by
    constructor
    · intro all
      obtain ⟨c,hc,hr⟩ := List.mem_flatMap.mp all
      obtain ⟨t,i,hi,rfl⟩ := (collected _).mp hc
      exact (same _).mpr (List.mem_flatMap.mpr ⟨(t,i),hi,rows_encoded t i ▸ hr⟩)
    · intro hr
      obtain ⟨⟨t,i⟩,hi,inside⟩ := List.mem_flatMap.mp ((same _).mp hr)
      exact List.mem_flatMap.mpr ⟨encoded t i,(collected _).mpr ⟨t,i,hi,rfl⟩, (rows_encoded t i).symm ▸ inside⟩
  have ok : verified input cs = true := by
    simp only [verified,Bool.and_eq_true,nodupTest_exact,avoids_exact,subsetRows_exact]
    exact ⟨⟨cellsPrivate,apart⟩,fun r hr => (covers _).mpr hr,fun r hr => (covers _).mp hr⟩
  refine ⟨cs.map ports,?_,?_⟩
  · change (if verified input cs then some (cs.map ports) else none) = _
    rw [ite_eq_left ok]
  have indexedNodup : ts.zipIdx.Nodup := List.Nodup.of_map Prod.snd (List.nodup_zipIdx_map_snd ts)
  let reference := ts.zipIdx.map fun p => encoded p.1 p.2
  have refNodup : reference.Nodup := by
    apply indexedNodup.map
    rintro ⟨t,i⟩ ⟨u,j⟩ eq
    have two : i = j := center_eq.mp (congrArg spokes eq)
    have portsEq : encodePorts t = encodePorts u := congrArg ports eq
    have t_eq : t = u := by
      rcases t with ⟨a,b,c⟩
      rcases u with ⟨x,y,z⟩
      simp only [encodePorts,Prod.mk.injEq] at portsEq ⊢
      simp only [port] at portsEq
      exact ⟨by omega,by omega,by omega⟩
    exact Prod.ext t_eq two
  have perm : cs.Perm reference := (List.perm_ext_iff_of_nodup distinct refNodup).mpr fun c => by
    rw [collected,List.mem_map]
    exact ⟨fun ⟨t,i,hi,h⟩ => ⟨(t,i),hi,h.symm⟩,fun ⟨⟨t,i⟩,hi,h⟩ => ⟨t,i,hi,h.symm⟩⟩
  have out := perm.map ports
  have rhs : reference.map ports = ts.map encodePorts := by
    change (ts.zipIdx.map _).map ports = _
    rw [List.map_map]
    change ts.zipIdx.map (encodePorts ∘ Prod.fst) = _
    rw [← List.map_map,List.zipIdx_map_fst]
  rwa [rhs] at out

theorem rawFold_complete (ts : List Triple) :
    ∃ out : List Triple,rawFold (render (expand ts)) = some (render out) ∧
      out.Perm (ts.map encodePorts) := by
  let body := expand ts
  let raw := render body
  obtain ⟨out,h,perm⟩ := refold_complete (List.nodup_dedup _) (recover_render body)
  refine ⟨out,?_,perm⟩
  have incl : coversRaw raw (recover raw) = true := by
    apply List.all_eq_true.mpr
    intro r used
    apply List.contains_iff_mem.mpr
    rcases List.mem_append.mp used with hp | hb
    · obtain ⟨t,ht,hr⟩ := List.mem_flatMap.mp hp
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨t,(recover_render body t).mpr ht,hr⟩)
    · obtain ⟨t,ht,hr⟩ := List.mem_flatMap.mp hb
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨t,(recover_render body t).mpr ht,hr⟩)
  change (if coversRaw raw (recover raw) then (refold (recover raw)).map render else none) = _
  change refold (recover raw) = some out at h
  rw [ite_eq_left incl,h]
  rfl

theorem rawFold_image (f : CNF Nat) :
    ∃ out : List Triple,rawFold (TriangleCell.image f) = some (render out) ∧
      out.Perm ((Hardness.source f).map encodePorts) :=
  rawFold_complete _

theorem incompatible_source_decided (ts : List Triple) (no : compatible ts = false) (k cap : Nat) :
    decideCNF k cap (render (expand ts)) = some false := by
  obtain ⟨out,folded,perm⟩ := rawFold_complete ts
  let p := recover (render out)
  have rejected : compatible p ≠ true := by
    intro yes
    obtain ⟨a,model⟩ := (compatible_exact p).mp yes
    have original : Models ts (a ∘ port) := by
      intro t ht
      have present : encodePorts t ∈ out := (perm.mem_iff).mpr (List.mem_map_of_mem ht)
      exact model _ ((recover_render out _).mpr present)
    have conflict := (compatible_exact ts).mpr ⟨_,original⟩
    rw [no] at conflict
    contradiction
  have width : ModThreeDense.Width (compile p).width (compile p).rows := by
    intro r hr
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hr
    exact List.length_map _
  have none : Differences.ZeroSums.bankFor (render out) = none := by
    change ModThreeDense.decide (compile p) ≠ true at rejected
    change (ModThreeDense.Signatures.prepare (compile p)).map _ = none
    rw [ModThreeDense.Signatures.prepare_exact _ width,ite_eq_right rejected]
    rfl
  simp [decideCNF,folded,finish,Differences.ZeroSums.decideCNF,none]

end CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.TriangleCell.Refold
