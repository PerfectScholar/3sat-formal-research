import ResidualConditionalPartitionPartialProjectionNative

/-! The normalized width of a residual clause is intrinsic to its signed
block coordinates. Changing the selected representative names only
changes the names and the origins of those coordinates. -/
namespace CanonicalResidual.ConditionalPartitionParity.Transversal

open Cslib.Logic.PL
open SignedPropagationSubstitution (signedValue)

set_option maxRecDepth 9000
set_option maxHeartbeats 2300000

def blockLiteral (s : Switch) (b : Bool) (l : Literal Nat) : Literal Tag :=
  (tagAt s b l.1,l.2 ^^ base (atPhase s b) l.1)

def imageLiteral (s : Switch) (ks : Keys) (b : Bool) (l : Literal Nat) : Literal Nat :=
  SignedPropagationSubstitution.rename (substAt s ks b) l

theorem blockLiteral_after_image (s : Switch) (ks : Keys) (b : Bool) (l : Literal Nat) :
    blockLiteral s b (imageLiteral s ks b l) = blockLiteral s b l := by
  refine Prod.ext (chosen_ties s ks b l.1) ?_
  change (signedValue l.2 (base (atPhase s b) l.1 ^^ base (atPhase s b) (chosen s ks b l.1)) ^^
    base (atPhase s b) (chosen s ks b l.1)) = (l.2 ^^ base (atPhase s b) l.1)
  cases l.2 <;> cases base (atPhase s b) l.1 <;> cases base (atPhase s b) (chosen s ks b l.1) <;> rfl

private theorem blockLiteral_opposite (s : Switch) (b : Bool) (l : Literal Nat) :
    blockLiteral s b (PropagationRepair.opposite l) =
      PropagationRepair.opposite (blockLiteral s b l) := by
  change (tagAt s b l.1,(!l.2) ^^ base (atPhase s b) l.1) =
    (tagAt s b l.1,!(l.2 ^^ base (atPhase s b) l.1))
  cases l.2 <;> cases base (atPhase s b) l.1 <;> rfl

private theorem imageLiteral_opposite (s : Switch) (ks : Keys) (b : Bool) (l : Literal Nat) :
    imageLiteral s ks b (PropagationRepair.opposite l) =
      PropagationRepair.opposite (imageLiteral s ks b l) := by
  change (chosen s ks b l.1,signedValue (!l.2) (substAt s ks b l.1).2) =
    (chosen s ks b l.1,!(signedValue l.2 (substAt s ks b l.1).2))
  cases l.2 <;> cases (substAt s ks b l.1).2 <;> rfl

theorem chosen_eq_iff_block_eq {s : Switch} {ks : Keys} {b : Bool} (ok : PhaseKeys s b ks)
    {u v : Nat} (ug : u ≠ s.1) (vg : v ≠ s.1) :
    chosen s ks b u = chosen s ks b v ↔ tagAt s b u = tagAt s b v := by
  constructor
  · intro same
    exact (chosen_ties s ks b u).symm.trans
      ((congrArg (tagAt s b) same).trans (chosen_ties s ks b v))
  · intro tie
    by_cases eq : u = v
    · rw [eq]
    · obtain ⟨ul,vl⟩ := tied_different_are_listed ug vg eq tie
      exact ok.2.2 _ _ (chosen_for_cover ul (ok.2.1 u ul))
        (chosen_for_cover vl (ok.2.1 v vl))
        ((chosen_ties s ks b u).trans (tie.trans (chosen_ties s ks b v).symm))

theorem image_eq_iff_blockLiteral_eq {s : Switch} {ks : Keys} {b : Bool} (ok : PhaseKeys s b ks)
    {l m : Literal Nat} (left : l.1 ≠ s.1) (right : m.1 ≠ s.1) :
    imageLiteral s ks b l = imageLiteral s ks b m ↔ blockLiteral s b l = blockLiteral s b m := by
  constructor
  · intro same
    rw [← blockLiteral_after_image s ks b l,← blockLiteral_after_image s ks b m,same]
  · intro same
    let x := imageLiteral s ks b l
    let y := imageLiteral s ks b m
    have tag := congrArg Prod.fst same
    have sameName : x.1 = y.1 := (chosen_eq_iff_block_eq ok left right).mpr tag
    have sameSign := congrArg Prod.snd ((blockLiteral_after_image s ks b l).trans
      (same.trans (blockLiteral_after_image s ks b m).symm))
    change (x.2 ^^ base (atPhase s b) x.1) = (y.2 ^^ base (atPhase s b) y.1) at sameSign
    rw [sameName] at sameSign
    have bit : x.2 = y.2 := by
      cases hx : x.2 <;> cases hy : y.2 <;> cases z : base (atPhase s b) y.1 <;> simp_all
    exact Prod.ext sameName bit

def blockRow (s : Switch) (b : Bool) (r : Clause Nat) : Clause Tag :=
  r.map (blockLiteral s b)

def imageRow (s : Switch) (ks : Keys) (b : Bool) (r : Clause Nat) : Clause Nat :=
  r.map (imageLiteral s ks b)

theorem image_taut_iff_block_taut {s : Switch} {ks : Keys} {b : Bool} (ok : PhaseKeys s b ks)
    {r : Clause Nat} (off : ∀ l ∈ r,l.1 ≠ s.1) :
    SignedPropagationSubstitution.tautology (imageRow s ks b r) =
      SignedPropagationSubstitution.tautology (blockRow s b r) := by
  apply Bool.eq_iff_iff.mpr
  simp only [SignedPropagationSubstitution.tautology,List.any_eq_true,List.contains_iff_mem,
    imageRow,blockRow,List.mem_map]
  constructor
  · rintro ⟨_,⟨l,hl,rfl⟩,m,hm,eq⟩
    rw [← imageLiteral_opposite] at eq
    have same := (image_eq_iff_blockLiteral_eq ok (l := m) (m := PropagationRepair.opposite l)
      (off m hm) (off l hl)).mp eq
    exact ⟨_,⟨l,hl,rfl⟩,m,hm,by simpa only [blockLiteral_opposite] using same⟩
  · rintro ⟨_,⟨l,hl,rfl⟩,m,hm,eq⟩
    rw [← blockLiteral_opposite] at eq
    have same := (image_eq_iff_blockLiteral_eq ok (l := m) (m := PropagationRepair.opposite l)
      (off m hm) (off l hl)).mpr eq
    exact ⟨_,⟨l,hl,rfl⟩,m,hm,by simpa only [imageLiteral_opposite] using same⟩

private theorem dedup_length_of_same_equality {α β γ : Type} [DecidableEq β] [DecidableEq γ]
    (xs : List α) (f : α → β) (g : α → γ)
    (kernel : ∀ u ∈ xs,∀ v ∈ xs, f u = f v ↔ g u = g v) :
    (xs.map f).dedup.length = (xs.map g).dedup.length := by
  induction xs with
  | nil => rfl
  | cons x tail ih =>
    have sizes := ih (fun u hu v hv => kernel u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv))
    have head : f x ∈ tail.map f ↔ g x ∈ tail.map g := by
      simp only [List.mem_map]
      constructor
      · rintro ⟨u,hu,eq⟩
        exact ⟨u,hu,(kernel u (List.mem_cons_of_mem _ hu) x List.mem_cons_self).mp eq⟩
      · rintro ⟨u,hu,eq⟩
        exact ⟨u,hu,(kernel u (List.mem_cons_of_mem _ hu) x List.mem_cons_self).mpr eq⟩
    simp only [List.map_cons]
    by_cases h : f x ∈ tail.map f
    · rw [List.dedup_cons_of_mem h,List.dedup_cons_of_mem (head.mp h),sizes]
    · rw [List.dedup_cons_of_notMem h,List.dedup_cons_of_notMem (fun j => h (head.mpr j))]
      simp only [List.length_cons,sizes]

theorem image_width_from_blocks {s : Switch} {ks : Keys} {b : Bool} (ok : PhaseKeys s b ks)
    {r : Clause Nat} (off : ∀ l ∈ r,l.1 ≠ s.1) :
    (imageRow s ks b r).dedup.length = (blockRow s b r).dedup.length :=
  dedup_length_of_same_equality r (imageLiteral s ks b) (blockLiteral s b)
    (fun u hu v hv => image_eq_iff_blockLiteral_eq ok (off u hu) (off v hv))

end CanonicalResidual.ConditionalPartitionParity.Transversal
