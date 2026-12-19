import ResidualTwoPinChoiceChainsDecode

namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Recovery
  (sameClauses representedBy_exact)

set_option maxRecDepth 8500
set_option maxHeartbeats 2600000

private theorem pair_order {p q : Pair} (same : (pairNames p).Perm (pairNames q)) :
    p = q ∨ p = (q.2,q.1) := by
  have forms := List.perm_pair.mp same
  rcases forms with h | h
  · exact .inl (Prod.ext (List.cons.inj h).1 (List.cons.inj (List.cons.inj h).2).1)
  · exact .inr (Prod.ext (List.cons.inj h).1 (List.cons.inj (List.cons.inj h).2).1)

private theorem selector_head_apart {p : Pair} {ks : List Packet} (ok : fresh p ks = true)
    {k : Packet} (used : k ∈ ks) : k.1.1 ∉ pairNames p :=
  fun here => ((fresh_exact ..).mp ok).2.2.1 _ here (List.mem_map.mpr ⟨k,used,rfl⟩)

private theorem selector_tail_apart {p : Pair} {ks : List Packet} (ok : fresh p ks = true)
    {k : Packet} (used : k ∈ ks) : k.1.2 ∉ pairNames p :=
  fun here => ((fresh_exact ..).mp ok).2.2.2.1 _ (List.mem_append_left _ here)
    (List.mem_map.mpr ⟨k,used,rfl⟩)

private theorem head_tail_apart {p : Pair} {ks : List Packet} (ok : fresh p ks = true)
    {x y : Packet} (hx : x ∈ ks) (hy : y ∈ ks) : x.1.1 ≠ y.1.2 := by
  intro eq
  apply ((fresh_exact ..).mp ok).2.2.2.1 x.1.1 (List.mem_append_right _ (List.mem_map.mpr ⟨x,hx,rfl⟩))
  exact List.mem_map.mpr ⟨y,hy,eq.symm⟩

private theorem find_unique_negative {g : CNF Nat} {n : Nat} {r : Clause Nat}
    (member : r ∈ g) (reads : read r 0 = (n,false))
    (unique : ∀ q ∈ g,read q 0 = (n,false) → q = r) :
    findNegative (g,n) = some r := by
  unfold findNegative
  cases found : g.find? (fun q => read q 0 == (n,false)) with
  | none => exact ((List.find?_eq_none.mp found) r member (beq_iff_eq.mpr reads)).elim
  | some q =>
      have passes := List.find?_some (p := fun q : Clause Nat => read q 0 == (n,false)) found
      exact congrArg some (unique q (List.mem_of_find?_eq_some found) (beq_iff_eq.mp passes))

private theorem visible_rows {p : Pair} {ks : List Packet} {g : CNF Nat}
    (perm : g.Perm (rebuild p ks)) {r : Clause Nat} (member : r ∈ g) :
    r = [(p.1,true)] ∨ r = [(p.2,true)] ∨
      ∃ k ∈ ks,r = top p k.1 ∨ r = middle k ∨ r = bottom k := by
  have here := perm.mem_iff.mp member
  simpa only [rebuild,List.mem_cons,List.mem_flatMap,gadgetRows,List.not_mem_nil,or_false] using here

private theorem find_middle {p : Pair} {ks : List Packet} {g : CNF Nat}
    (perm : g.Perm (rebuild p ks)) (ok : fresh p ks = true) {k : Packet} (used : k ∈ ks) :
    findNegative (g,k.1.1) = some (middle k) := by
  apply find_unique_negative
  · apply perm.mem_iff.mpr
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨k,used,by simp [gadgetRows]⟩))
  · rfl
  · intro r here head
    rcases visible_rows perm here with rfl | rfl | ⟨q,hq,rfl | rfl | rfl⟩
    · exact (Bool.false_ne_true (congrArg Prod.snd head).symm).elim
    · exact (Bool.false_ne_true (congrArg Prod.snd head).symm).elim
    · have nameEq : p.1 = k.1.1 := congrArg (fun l : Literal Nat => l.1) head
      exact (selector_head_apart ok used (nameEq ▸ List.mem_cons_self)).elim
    · have nameEq : q.1.1 = k.1.1 := congrArg (fun l : Literal Nat => l.1) head
      have same : q = k := unique_packet (fun k => k.1.1) ((fresh_exact ..).mp ok).1 hq used nameEq
      rw [same]
    · exact (head_tail_apart ok used hq (congrArg (fun l : Literal Nat => l.1) head).symm).elim

private theorem find_bottom {p : Pair} {ks : List Packet} {g : CNF Nat}
    (perm : g.Perm (rebuild p ks)) (ok : fresh p ks = true) {k : Packet} (used : k ∈ ks) :
    findNegative (g,k.1.2) = some (bottom k) := by
  apply find_unique_negative
  · apply perm.mem_iff.mpr
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨k,used,by simp [gadgetRows]⟩))
  · rfl
  · intro r here tail
    rcases visible_rows perm here with rfl | rfl | ⟨q,hq,rfl | rfl | rfl⟩
    · exact (Bool.false_ne_true (congrArg Prod.snd tail).symm).elim
    · exact (Bool.false_ne_true (congrArg Prod.snd tail).symm).elim
    · have nameEq : p.1 = k.1.2 := congrArg (fun l : Literal Nat => l.1) tail
      exact (selector_tail_apart ok used (nameEq ▸ List.mem_cons_self)).elim
    · exact (head_tail_apart ok hq used (congrArg (fun l : Literal Nat => l.1) tail)).elim
    · have nameEq : q.1.2 = k.1.2 := congrArg (fun l : Literal Nat => l.1) tail
      have same : q = k := unique_packet (fun k => k.1.2) ((fresh_exact ..).mp ok).2.1 hq used nameEq
      rw [same]

private theorem topHead_no {p : Pair} {r : Clause Nat} (apart : (read r 0).1 ∉ pairNames p) :
    topHead (p,r) = [] := by
  have off (l : Nat) (member : l ∈ pairNames p) (v : Nat) :
      ((read r 0,read r 1) == ((l,false),(v,false))) = false := by
    apply Bool.eq_false_iff.mpr
    intro hf
    have one := congrArg (fun t : Literal Nat × Literal Nat => t.1.1) (beq_iff_eq.mp hf)
    exact apart (one.symm ▸ member)
  simp only [topHead,off _ List.mem_cons_self,off _ (by simp [pairNames] : p.2 ∈ pairNames p),
    Bool.false_or,Bool.false_and,Bool.and_false,Bool.false_eq_true,ite_false]

theorem readPackets_reaches {p q : Pair} {ks : List Packet} {g : CNF Nat}
    (pair : (pairNames p).Perm (pairNames q))
    (perm : g.Perm (rebuild q ks)) (ok : fresh q ks = true) :
    (readPackets (p,g)).Perm ks := by
  let readRow (r : Clause Nat) := (topHead (p,r)).flatMap fun h => packetAt (g,h)
  have each (k : Packet) (used : k ∈ ks) : (gadgetRows q k).flatMap readRow = [k] := by
    have htop : topHead (p,top q k.1) = [k.1.1] := by
      rcases pair_order pair with rfl | rfl <;>
        simp [topHead,top,read]
    have hmid : topHead (p,middle k) = [] := by
      apply topHead_no
      exact fun h => selector_head_apart ok used (pair.mem_iff.mp h)
    have htail : topHead (p,bottom k) = [] := by
      apply topHead_no
      exact fun h => selector_tail_apart ok used (pair.mem_iff.mp h)
    have packet : packetAt (g,k.1.1) = [k] := by
      unfold packetAt
      rw [find_middle perm ok used]
      change (match findNegative (g,k.1.2) with
        | none => []
        | some two => [assemblePacket (k.1.1,middle k,two)]) = _
      rw [find_bottom perm ok used]
      rfl
    simp [gadgetRows,readRow,htop,hmid,htail,packet]
  have all : (rebuild q ks).flatMap readRow = ks := by
    unfold rebuild
    have units (n : Nat) : readRow [(n,true)] = [] := rfl
    rw [List.flatMap_cons,List.flatMap_cons,units,units,List.nil_append,List.nil_append,List.flatMap_assoc]
    rw [List.flatMap_congr (fun k used => each k used)]
    simp
  have carried := perm.flatMap (f := readRow) (g := readRow) (fun _ _ => .refl _)
  rw [all] at carried
  exact carried

private theorem fresh_perm {p q : Pair} (ps : (pairNames p).Perm (pairNames q))
    {ks ls : List Packet} (perm : ks.Perm ls) (ok : fresh p ks = true) : fresh q ls = true := by
  have facts := (fresh_exact ..).mp ok
  have hp : (heads ks).Perm (heads ls) := perm.map _
  have tp : (tails ks).Perm (tails ls) := perm.map _
  have fp : (fixedTrue p ks).Perm (fixedTrue q ls) := ps.append hp
  have sp : (sourceRows ks).Perm (sourceRows ls) := perm.map _
  have symbols (n : Nat) : n ∈ (sourceRows ks).vars ↔ n ∈ (sourceRows ls).vars := by
    simp only [CNF.mem_vars,sp.mem_iff]
  apply (fresh_exact ..).mpr
  exact ⟨hp.nodup facts.1,tp.nodup facts.2.1,
    fun n x y => facts.2.2.1 _ (ps.mem_iff.mpr x) (hp.mem_iff.mpr y),
    fun n x y => facts.2.2.2.1 _ (fp.mem_iff.mpr x) (tp.mem_iff.mpr y),
    fun n x y => facts.2.2.2.2 _ ((fp.append tp).mem_iff.mpr x) ((symbols n).mpr y)⟩

private theorem swap_rows {p q : Pair} (pair : (pairNames p).Perm (pairNames q))
    {ks : List Packet} {r : Clause Nat} (used : r ∈ rebuild p ks) :
    ∃ s ∈ rebuild q ks,r.Perm s := by
  rcases pair_order pair with rfl | h
  · exact ⟨r,used,.refl _⟩
  · subst p
    rcases visible_rows (.refl _) used with rfl | rfl | ⟨k,hk,rfl | rfl | rfl⟩
    · exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,.refl _⟩
    · exact ⟨_,List.mem_cons_self,.refl _⟩
    · refine ⟨top q k.1,List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_flatMap.mpr ⟨k,hk,List.mem_cons_self⟩)),?_⟩
      exact List.Perm.swap ..
    · exact ⟨_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_flatMap.mpr ⟨k,hk,by simp [gadgetRows]⟩)),.refl _⟩
    · exact ⟨_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_flatMap.mpr ⟨k,hk,by simp [gadgetRows]⟩)),.refl _⟩

private theorem rebuild_perm (p : Pair) {ks ls : List Packet} (same : ks.Perm ls) :
    (rebuild p ks).Perm (rebuild p ls) := .cons _ (.cons _
      (same.flatMap (f := gadgetRows p) (g := gadgetRows p) (fun _ _ => .refl _)))

theorem recover_reaches {p q : Pair} {ks : List Packet} {g : CNF Nat}
    (pair : (pairNames p).Perm (pairNames q))
    (perm : g.Perm (rebuild q ks)) (ok : fresh q ks = true) :
    ∃ h : CNF Nat, recover (p,g) = some h ∧ h.Perm (sourceRows ks) := by
  let read := readPackets (p,g)
  have list := readPackets_reaches pair perm ok
  have freshFound : fresh p read = true := fresh_perm pair.symm list.symm ok
  have image := rebuild_perm p list
  have same : sameClauses (g,rebuild p read) = true := by
    apply Bool.and_eq_true_iff.mpr
    constructor
    · apply (representedBy_exact ..).mpr
      intro r used
      obtain ⟨y,inFrame,rp⟩ := swap_rows pair.symm (perm.mem_iff.mp used)
      exact ⟨y,image.mem_iff.mpr inFrame,fun _ => rp.mem_iff⟩
    · apply (representedBy_exact ..).mpr
      intro r used
      obtain ⟨y,inFrame,rp⟩ := swap_rows pair (image.mem_iff.mp used)
      exact ⟨y,perm.mem_iff.mpr inFrame,fun _ => rp.mem_iff⟩
  have well : validates ((p,g),read) = true := Bool.and_eq_true_iff.mpr ⟨freshFound,same⟩
  refine ⟨sourceRows read,?_,list.map clause⟩
  change (if validates ((p,g),read) then some (sourceRows read) else none) = some (sourceRows read)
  rw [ite_eq_left well]

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains
