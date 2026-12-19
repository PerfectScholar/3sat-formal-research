import ResidualSemanticSupportChoiceMatchingCapacity
import ResidualChainResourceMatchingOrder

namespace CanonicalResidual.SemanticSupport.ChoiceMatching.Relations.Capacity

open Cslib.Logic.PL ProjectionWidth

set_option maxHeartbeats 1600000
set_option maxRecDepth 19000

abbrev Witnesses := Choice → Option (Choice × Choice)

/-- A class with two slots stores one compatible pair covering its two rows. -/
structure OpenPair (compat : Choice → Choice → Bool) (pool : List Choice)
    (color : Choice → Choice) (k : Choice) (p : Choice × Choice) : Prop where
  first_live : p.1 ∈ pool
  second_live : p.2 ∈ pool
  first_color : color p.1 = k
  second_color : color p.2 = k
  apart : p.1.1 ≠ p.2.1
  compatible : compat p.1 p.2 = true
  rows : ∀ a ∈ pool, color a = k → a.1 = p.1.1 ∨ a.1 = p.2.1

structure Plan (compat : Choice → Choice → Bool) (pool : List Choice)
    (color : Choice → Choice) (witness : Witnesses) : Prop where
  all_conflicts : ∀ a ∈ pool, ∀ b ∈ pool, Edge compat a b → color a = color b
  closed : ∀ a ∈ pool, ∀ b ∈ pool, a.1 ≠ b.1 → color a = color b →
    witness (color a) = none → Edge compat a b
  open_pair : ∀ k p, witness k = some p → OpenPair compat pool color k p

def key (c : Choice) (second : Bool) : Choice := (2*c.1 + second.toNat,c.2)

private theorem key_eq {a b : Choice} {p q : Bool} (equal : key a p = key b q) :
    a = b ∧ p = q := by
  have row := congrArg Prod.fst equal
  have lit := congrArg Prod.snd equal
  change 2*a.1 + p.toNat = 2*b.1 + q.toNat at row
  have bit : p = q := by
    cases p <;> cases q <;> simp_all <;> omega
  subst q
  exact ⟨Prod.ext (by omega) lit,rfl⟩

def slot (color : Choice → Choice) (witness : Witnesses) (a : Choice) : Choice :=
  key (color a) ((witness (color a)).elim false (fun p => a.1 == p.1.1))

def restore (color : Choice → Choice) (witness : Witnesses) (a : Choice) : Choice :=
  (witness (color a)).elim a (fun p => if a.1 = p.1.1 then p.1 else p.2)

private theorem restore_properties {compat : Choice → Choice → Bool} {pool : List Choice}
    {color : Choice → Choice} {witness : Witnesses} (plan : Plan compat pool color witness)
    {a : Choice} (ha : a ∈ pool) :
    restore color witness a ∈ pool ∧ (restore color witness a).1 = a.1 ∧
      color (restore color witness a) = color a := by
  unfold restore
  cases found : witness (color a) with
  | none => exact ⟨ha,rfl,rfl⟩
  | some p =>
    have pair := plan.open_pair _ _ found
    simp only [Option.elim_some]
    split
    · rename_i first
      exact ⟨pair.first_live,first.symm,pair.first_color⟩
    · rename_i different
      exact ⟨pair.second_live,((pair.rows a ha rfl).resolve_left different).symm,pair.second_color⟩

private theorem slot_ne_of_compatible {compat : Choice → Choice → Bool} {pool : List Choice}
    {color : Choice → Choice} {witness : Witnesses} (plan : Plan compat pool color witness)
    {a b : Choice} (ha : a ∈ pool) (hb : b ∈ pool) (apart : a.1 ≠ b.1)
    (compatible : compat a b = true) : slot color witness a ≠ slot color witness b := by
  intro eq
  obtain ⟨same,bit⟩ := key_eq eq
  cases found : witness (color a) with
  | none =>
    have h := plan.closed a ha b hb apart same found
    simp [Edge,conflict,compatible] at h
  | some p =>
    have pair := plan.open_pair _ _ found
    have bFound : witness (color b) = some p := same ▸ found
    have bits : (a.1 == p.1.1) = (b.1 == p.1.1) := by
      simpa only [found,bFound,Option.elim_some] using bit
    rcases pair.rows a ha rfl with a₁ | a₂ <;>
      rcases pair.rows b hb same.symm with b₁ | b₂
    · exact apart (a₁.trans b₁.symm)
    · simp [a₁,b₂,pair.apart.symm] at bits
    · simp [a₂,b₁,pair.apart.symm] at bits
    · exact apart (a₂.trans b₂.symm)

private theorem restored_compatible {compat : Choice → Choice → Bool} {pool : List Choice}
    (symm : ∀ a b, compat a b = compat b a)
    {color : Choice → Choice} {witness : Witnesses} (plan : Plan compat pool color witness)
    {a b : Choice} (ha : a ∈ pool) (hb : b ∈ pool) (apart : a.1 ≠ b.1)
    (distinct : slot color witness a ≠ slot color witness b) :
    compat (restore color witness a) (restore color witness b) = true := by
  by_cases eq : color a = color b
  · cases found : witness (color a) with
    | none =>
      have bFound : witness (color b) = none := eq ▸ found
      exact (distinct (by simp [slot,bFound,eq])).elim
    | some p =>
      have pair := plan.open_pair _ _ found
      have bFound : witness (color b) = some p := eq ▸ found
      rcases pair.rows a ha rfl with a₁ | a₂ <;>
        rcases pair.rows b hb eq.symm with b₁ | b₂
      · exact (apart (a₁.trans b₁.symm)).elim
      · simpa [restore,found,bFound,a₁,b₂,pair.apart.symm] using pair.compatible
      · simpa [restore,found,bFound,a₂,b₁,pair.apart.symm] using
          ((symm p.2 p.1).trans pair.compatible)
      · exact (apart (a₂.trans b₂.symm)).elim
  · obtain ⟨liveA,rowA,colorA⟩ := restore_properties plan ha
    obtain ⟨liveB,rowB,colorB⟩ := restore_properties plan hb
    apply Bool.eq_true_of_not_eq_false
    intro bad
    have crosses : (restore color witness a).1 ≠ (restore color witness b).1 := by
      simpa only [rowA,rowB] using apart
    have edge : Edge compat (restore color witness a) (restore color witness b) :=
      Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr crosses,by simp [bad]⟩
    exact eq (colorA.symm.trans ((plan.all_conflicts _ liveA _ liveB edge).trans colorB))

def capacityLists (rows : CNF Nat) (color : Choice → Choice) (witness : Witnesses) :
    ChoiceMatching.Lists :=
  rows.zipIdx.map fun d => d.1.map fun l => slot color witness (ChoicePair.offer d l)

def Selects (compat : Choice → Choice → Bool) (rows : CNF Nat) : Prop :=
  ∃ pick : Nat → Literal Nat,
    (∀ i : Fin rows.length, pick i.val ∈ rows[i.val]) ∧
      ∀ i j : Fin rows.length, i ≠ j → compat (i.val,pick i.val) (j.val,pick j.val) = true

private theorem offer_mem_at {rows : CNF Nat} (i : Fin rows.length) {l : Literal Nat}
    (used : l ∈ rows[i.val]) : (i.val,l) ∈ ChoicePair.options rows.zipIdx :=
  ChoicePair.offer_mem (at_zip rows i) used

private theorem row_mem_offer {rows : CNF Nat} {p : Choice}
    (used : p ∈ ChoicePair.options rows.zipIdx) (i : Fin rows.length) (row : p.1 = i.val) :
    p.2 ∈ rows[i.val] := by
  obtain ⟨h,seen⟩ := ChainMatching.Resources.option_index.mp used
  simpa only [row] using seen

theorem selects_iff_matching {compat : Choice → Choice → Bool} {rows : CNF Nat}
    (symm : ∀ a b, compat a b = compat b a)
    {color : Choice → Choice} {witness : Witnesses}
    (plan : Plan compat (ChoicePair.options rows.zipIdx) color witness) :
    Selects compat rows ↔ Matchable (capacityLists rows color witness) := by
  let ds := capacityLists rows color witness
  have sizes : ds.length = rows.length := by simp [ds,capacityLists]
  have fromList (i : Fin rows.length) (s : Choice) :
      s ∈ ds[(Fin.cast sizes.symm i).val] ↔
        ∃ l ∈ rows[i.val], slot color witness (i.val,l) = s := by
    simp only [ds,capacityLists,List.getElem_map,List.getElem_zipIdx,ChoicePair.offer,List.mem_map,Nat.zero_add]
    rfl
  constructor
  · rintro ⟨pick,valid,pairs⟩
    let assigned (i : Fin ds.length) := slot color witness (i.val,pick i.val)
    refine ⟨assigned,?_,fun i => ?_⟩
    · intro i j eq
      by_contra diff
      let p := Fin.cast sizes i
      let q := Fin.cast sizes j
      have distinct : p.val ≠ q.val := fun h => diff (Fin.ext h)
      have pq : p ≠ q := fun h => distinct (congrArg Fin.val h)
      exact slot_ne_of_compatible plan (offer_mem_at p (valid p)) (offer_mem_at q (valid q))
        distinct (pairs p q pq) eq
    · exact (fromList (Fin.cast sizes i) _).mpr ⟨pick i.val,valid (Fin.cast sizes i),rfl⟩
  · rintro ⟨picked,inj,used⟩
    classical
    have found (i : Fin rows.length) :=
      (fromList i (picked (Fin.cast sizes.symm i))).mp (used (Fin.cast sizes.symm i))
    let offer (i : Fin rows.length) : Choice := (i.val,Classical.choose (found i))
    have live (i : Fin rows.length) : offer i ∈ ChoicePair.options rows.zipIdx :=
      offer_mem_at i (Classical.choose_spec (found i)).1
    have keeps (i : Fin rows.length) : slot color witness (offer i) = picked (Fin.cast sizes.symm i) :=
      (Classical.choose_spec (found i)).2
    let pick (j : Nat) : Literal Nat :=
      if h : j < rows.length then (restore color witness (offer ⟨j,h⟩)).2 else (0,false)
    have restored (i : Fin rows.length) : (i.val,pick i.val) = restore color witness (offer i) := by
      have same := (restore_properties plan (live i)).2.1
      exact Prod.ext same.symm (by simp [pick,i.isLt])
    refine ⟨pick,?_,?_⟩
    · intro i
      have props := restore_properties plan (live i)
      simpa [pick,i.isLt] using row_mem_offer props.1 i props.2.1
    · intro i j different
      rw [restored i,restored j]
      apply restored_compatible symm plan (live i) (live j) (fun eq => different (Fin.ext eq))
      rw [keeps i,keeps j]
      exact fun eq => different (Fin.ext (congrArg (fun k : Fin ds.length => k.val) (inj eq)))

end CanonicalResidual.SemanticSupport.ChoiceMatching.Relations.Capacity
