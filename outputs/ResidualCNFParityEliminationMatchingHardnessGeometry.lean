import ResidualCNFParityEliminationMatchingHardnessNative

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.AffineRows (Eqn)

set_option maxHeartbeats 3600000
set_option maxRecDepth 10400

def physical (p : Slot) : Edge :=
  let u := 3*p.1
  if p.2 = 0 then (u+1,u+2) else if p.2 = 1 then (u+1,u+3) else (u+2,u+3)

def group (v : Nat) : Nat := (v-1)/3

theorem physical_group (p : Slot) : group (physical p).1 = p.1 ∧ group (physical p).2 = p.1 := by
  rcases p with ⟨i,c⟩
  by_cases zero : c = 0 <;> by_cases one : c = 1 <;>
    simp [physical,group,zero,one] <;> omega

theorem physical_injective {p q : Slot} (smallP : p.2 < 3) (smallQ : q.2 < 3)
    (same : physical p = physical q) : p = q := by
  have groupEq := (physical_group p).1.symm.trans
    ((congrArg (fun e : Edge => group e.1) same).trans (physical_group q).1)
  rcases p with ⟨i,c⟩
  rcases q with ⟨j,d⟩
  change i = j at groupEq
  subst j
  change c < 3 at smallP
  change d < 3 at smallQ
  interval_cases c <;> interval_cases d <;> simp [physical] at same ⊢

theorem edgeOf_support (p : Slot) : edgeOf (support p) = some (physical p) := by
  rcases p with ⟨i,c⟩
  by_cases zero : c = 0 <;> by_cases one : c = 1 <;>
    simp [support,physical,edgeOf,zero,one]

def binaryRow (p q : Slot) : Clause Nat := [(Fundamental.key (physical p),true),(Fundamental.key (physical q),true)]

def PairOrigin (f : CNF Nat) (p q : Slot) : Prop :=
  (∃ a ∈ occurrences f, ∃ b ∈ occurrences f,a.1 = p ∧ b.1 = q ∧ opposite a b = true) ∨
  ∃ i < f.length,
    (p = (i,0) ∧ q = (i,1)) ∨ (p = (i,0) ∧ q = (i,2)) ∨ (p = (i,1) ∧ q = (i,2))

theorem emit_origin {f : CNF Nat} {r : List ParityLiteral} :
    r ∈ emit f ↔ ∃ p q : Slot, PairOrigin f p q ∧ r = row p q := by
  constructor
  · intro used
    rcases List.mem_append.mp used with across | localRow
    · obtain ⟨p,hp,q,hq,forbid,rfl⟩ := cross_mem.mp across
      exact ⟨p.1,q.1,Or.inl ⟨p,hp,q,hq,rfl,rfl,forbid⟩,rfl⟩
    · obtain ⟨d,present,someRow⟩ := List.mem_flatMap.mp localRow
      obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp present)
      simp only [triangleRows,List.mem_cons,List.not_mem_nil,or_false] at someRow
      rcases someRow with rfl | rfl | rfl
      · exact ⟨_,_,Or.inr ⟨_,bound,Or.inl ⟨rfl,rfl⟩⟩,rfl⟩
      · exact ⟨_,_,Or.inr ⟨_,bound,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,rfl⟩
      · exact ⟨_,_,Or.inr ⟨_,bound,Or.inr (Or.inr ⟨rfl,rfl⟩)⟩,rfl⟩
  · rintro ⟨p,q,origin,rfl⟩
    rcases origin with ⟨a,ha,b,hb,rfl,rfl,h⟩ | ⟨i,hi,slots⟩
    · exact List.mem_append_left _ (cross_mem.mpr ⟨a,ha,b,hb,h,rfl⟩)
    · apply List.mem_append_right _
      have packet : (f[i],i) ∈ f.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi)
      apply List.mem_flatMap.mpr ⟨(f[i],i),packet,?_⟩
      rcases slots with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [triangleRows]

theorem origin_bounds {f : CNF Nat} (shape : WidthThree f) {p q : Slot} (h : PairOrigin f p q) :
    p.1 < f.length ∧ p.2 < 3 ∧ q.1 < f.length ∧ q.2 < 3 ∧ p ≠ q := by
  rcases h with ⟨a,ha,b,hb,rfl,rfl,bad⟩ | ⟨i,hi,slots⟩
  · obtain ⟨boundA,posA,_⟩ := occurrences_mem.mp ha
    obtain ⟨boundB,posB,_⟩ := occurrences_mem.mp hb
    have threeA := shape _ (List.getElem_mem boundA)
    have threeB := shape _ (List.getElem_mem boundB)
    have diff := (opposite_exact _ _).mp bad
    exact ⟨boundA,by omega,boundB,by omega,fun eq => (Nat.ne_of_lt diff.1) (congrArg Prod.fst eq)⟩
  · rcases slots with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [hi]

theorem active_emit (f : CNF Nat) : activeRows (emit f) = emit f := by
  unfold activeRows
  apply List.filter_eq_self.mpr
  intro r used
  obtain ⟨p,q,_,rfl⟩ := emit_origin.mp used
  simp [row,constantTrue]

theorem frame_origin {f : CNF Nat} {r : Clause Nat} :
    r ∈ labelFrame (emit f) ↔ ∃ p q : Slot, PairOrigin f p q ∧ r = binaryRow p q := by
  unfold labelFrame toTwoCNF CNF.relabel
  rw [active_emit,List.map_map]
  have translates (p q : Slot) :
      (Clause.relabel port ∘ List.flatMap emitLiteral) (row p q) = binaryRow p q := by
    simp [Function.comp_apply,Clause.relabel,row,emitLiteral,edgeOf_support,binaryRow,Fundamental.key]
  constructor
  · rintro used
    obtain ⟨src,hs,rfl⟩ := List.mem_map.mp used
    obtain ⟨p,q,h,rfl⟩ := emit_origin.mp hs
    exact ⟨p,q,h,translates _ _⟩
  · rintro ⟨p,q,h,rfl⟩
    exact List.mem_map.mpr ⟨row p q,emit_origin.mpr ⟨p,q,h,rfl⟩,translates _ _⟩

theorem emitted_positive (f : CNF Nat) : Positive (labelFrame (emit f)) := by
  intro r used
  obtain ⟨p,q,_,rfl⟩ := frame_origin.mp used
  simp [binaryRow]

theorem support_catalog {f : CNF Nat} (shape : WidthThree f) {e : Edge} :
    e ∈ supportEdges (emit f) ↔ ∃ p : Slot,p.1 < f.length ∧ p.2 < 3 ∧ e = physical p := by
  simp only [supportEdges,active_emit,List.mem_dedup,List.mem_flatMap,List.mem_flatten]
  constructor
  · rintro ⟨l,⟨r,used,lit⟩,edgeSeen⟩
    obtain ⟨p,q,h,rfl⟩ := emit_origin.mp used
    have box := origin_bounds shape h
    simp only [row,List.mem_cons,List.not_mem_nil,or_false] at lit
    rcases lit with rfl | rfl
    · exact ⟨p,box.1,box.2.1,by simpa [edgeOf_support] using edgeSeen⟩
    · exact ⟨q,box.2.2.1,box.2.2.2.1,by simpa [edgeOf_support] using edgeSeen⟩
  · rintro ⟨⟨i,c⟩,hi,hc,rfl⟩
    change i < f.length at hi
    change c < 3 at hc
    have local01 : row (i,0) (i,1) ∈ emit f :=
      emit_origin.mpr ⟨_,_,Or.inr ⟨i,hi,Or.inl ⟨rfl,rfl⟩⟩,rfl⟩
    have local02 : row (i,0) (i,2) ∈ emit f :=
      emit_origin.mpr ⟨_,_,Or.inr ⟨i,hi,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩,rfl⟩
    interval_cases c
    · exact ⟨(support (i,0),true),⟨_,local01,by simp [row]⟩,by simp [edgeOf_support]⟩
    · exact ⟨(support (i,1),true),⟨_,local01,by simp [row]⟩,by simp [edgeOf_support]⟩
    · exact ⟨(support (i,2),true),⟨_,local02,by simp [row]⟩,by simp [edgeOf_support]⟩

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness
