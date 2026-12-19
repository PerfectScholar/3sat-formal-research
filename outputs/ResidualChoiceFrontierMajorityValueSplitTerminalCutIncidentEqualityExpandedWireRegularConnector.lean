import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityExpandedWireSingleScopeNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage.RegularScope

open SignedSharing (Form Triple Source rowHolds)
open SingleScope (coreName coreName_injective)

abbrev Tag := Fin 6
abbrev Pattern := Tag × Tag × Tag

def patternNames (r : Pattern) : List Tag := [r.1,r.2.1,r.2.2]

def pattern : List Pattern := [(1,2,3),(1,4,5),(0,2,4),(0,3,5)]

def name (n : Nat) (k : Tag) : Nat :=
  if k.val = 0 then 0 else if k.val = 1 then coreName n else 8*n + 2*(k.val-2) + 5

def placement (n : Nat) (r : Pattern) : Triple := (name n r.1,name n r.2.1,name n r.2.2)

def connector (n : Nat) : Form := pattern.map (placement n)

@[simp] theorem name_hub (n : Nat) : name n 0 = 0 := rfl

@[simp] theorem name_terminal (n : Nat) : name n 1 = coreName n := rfl

theorem core_low (n : Nat) : 4 ≤ coreName n := by unfold coreName; omega

theorem name_range (n : Nat) (k : Tag) : name n k = 0 ∨ 4 ≤ name n k := by
  unfold name
  split
  · exact .inl rfl
  · split
    · exact .inr (core_low _)
    · exact .inr (by omega)

private theorem name_cases (n : Nat) (k : Tag) :
    (k.val = 0 ∧ name n k = 0) ∨ (k.val = 1 ∧ name n k = 2*n+4) ∨
      (2 ≤ k.val ∧ name n k = 8*n+2*(k.val-2)+5) := by
  by_cases empty : k.val = 0
  · exact .inl ⟨empty,by simp [name,empty]⟩
  by_cases terminal : k.val = 1
  · exact .inr (.inl ⟨terminal,by simp [name,terminal,coreName]⟩)
  · exact .inr (.inr ⟨by omega,by simp [name,empty,terminal]⟩)

theorem name_eq_core {m n : Nat} {k : Tag} (eq : name m k = coreName n) :
    k = 1 ∧ m = n := by
  have bound := k.isLt
  rcases name_cases m k with ⟨at₁,read⟩ | ⟨at₁,read⟩ | ⟨at₁,read⟩ <;>
    rw [read,coreName] at eq <;> exact ⟨Fin.ext (by omega),by omega⟩

theorem name_eq {m n : Nat} {i j : Tag} (h : name m i = name n j) :
    i = j ∧ (i = 0 ∨ m = n) := by
  have left := i.isLt
  have right := j.isLt
  rcases name_cases m i with ⟨leftTag,readLeft⟩ | ⟨leftTag,readLeft⟩ | ⟨leftTag,readLeft⟩ <;>
    rcases name_cases n j with ⟨rightTag,readRight⟩ | ⟨rightTag,readRight⟩ | ⟨rightTag,readRight⟩
  all_goals rw [readLeft,readRight] at h
  all_goals refine ⟨Fin.ext (by omega),?_⟩
  all_goals first | exact .inl (Fin.ext (by omega)) | exact .inr (by omega)

theorem name_injective (n : Nat) : Function.Injective (name n) := fun _ _ h => (name_eq h).1

theorem placement_names (n : Nat) (r : Pattern) :
    Names (placement n r) = (patternNames r).map (name n) := rfl

theorem placement_injective (n : Nat) : Function.Injective (placement n) := by
  rintro ⟨a,b,c⟩ ⟨d,e,f⟩ eq
  simp only [placement,Prod.mk.injEq] at eq ⊢
  exact ⟨name_injective n eq.1,name_injective n eq.2.1,name_injective n eq.2.2⟩

theorem connector_mem {n : Nat} {r : Triple} :
    r ∈ connector n ↔ ∃ p ∈ pattern, placement n p = r := List.mem_map

theorem live_tag (n : Nat) {r : Pattern} (row : r ∈ pattern) {k : Tag} (used : k ∈ patternNames r) :
    ∃ t ∈ connector n, name n k ∈ Names t :=
  ⟨_,connector_mem.mpr ⟨r,row,rfl⟩,List.mem_map_of_mem used⟩

private theorem pattern_distinct : ∀ r ∈ pattern, (patternNames r).Nodup := by
  simp only [pattern,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  decide

private theorem pattern_linear : ∀ r ∈ pattern, ∀ s ∈ pattern, ∀ x ∈ patternNames r,
    ∀ y ∈ patternNames r, x ≠ y → x ∈ patternNames s → y ∈ patternNames s → r = s := by
  simp only [pattern,patternNames,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  repeat' apply And.intro
  all_goals decide

private theorem pattern_twice : ∀ k : Tag, ∃ r ∈ pattern, ∃ s ∈ pattern,
    r ≠ s ∧ k ∈ patternNames r ∧ k ∈ patternNames s := by
  intro k
  fin_cases k
  · exact ⟨(0,2,4),by decide,(0,3,5),by decide,by decide⟩
  · exact ⟨(1,2,3),by decide,(1,4,5),by decide,by decide⟩
  · exact ⟨(1,2,3),by decide,(0,2,4),by decide,by decide⟩
  · exact ⟨(1,2,3),by decide,(0,3,5),by decide,by decide⟩
  · exact ⟨(1,4,5),by decide,(0,2,4),by decide,by decide⟩
  · exact ⟨(1,4,5),by decide,(0,3,5),by decide,by decide⟩

theorem connector_linear (n : Nat) : Linear (connector n) := by
  refine ⟨?_,?_⟩
  · intro r hr
    obtain ⟨t,used,rfl⟩ := connector_mem.mp hr
    rw [placement_names]
    exact List.Nodup.map (name_injective n) (pattern_distinct t used)
  · intro r hr s hs x xr y yr apart xs ys
    obtain ⟨p,hp,rfl⟩ := connector_mem.mp hr
    obtain ⟨q,hq,rfl⟩ := connector_mem.mp hs
    simp only [placement_names,List.mem_map] at xr yr xs ys
    obtain ⟨u,up,rfl⟩ := xr
    obtain ⟨v,vp,rfl⟩ := yr
    obtain ⟨u',uq,ux⟩ := xs
    obtain ⟨v',vq,vy⟩ := ys
    obtain rfl := name_injective n ux
    obtain rfl := name_injective n vy
    exact congrArg (placement n) (pattern_linear p hp q hq _ up _ vp
      (fun eq => apart (congrArg (name n) eq)) uq vq)

theorem connector_repeats (n : Nat) (k : Tag) : ∃ r ∈ connector n, ∃ s ∈ connector n,
    r ≠ s ∧ name n k ∈ Names r ∧ name n k ∈ Names s := by
  obtain ⟨r,hr,s,hs,apart,one,two⟩ := pattern_twice k
  exact ⟨_,connector_mem.mpr ⟨r,hr,rfl⟩,_,connector_mem.mpr ⟨s,hs,rfl⟩,
    fun eq => apart (placement_injective n eq),List.mem_map_of_mem one,List.mem_map_of_mem two⟩

private theorem pattern_row_layout : ∀ r ∈ pattern, (r.1 = 0 ∨ r.1 = 1) ∧
    2 ≤ r.2.1.val ∧ 2 ≤ r.2.2.val := by
  simp only [pattern,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  decide

theorem each_row_has_aux {n : Nat} {r : Triple} (used : r ∈ connector n) :
    ∃ k : Tag, 2 ≤ k.val ∧ name n k ∈ Names r := by
  obtain ⟨p,hp,rfl⟩ := connector_mem.mp used
  exact ⟨p.2.1,(pattern_row_layout p hp).2.1,
    List.mem_map_of_mem (show p.2.1 ∈ patternNames p by simp [patternNames])⟩

private theorem pattern_hub : ∀ k : Tag, k ≠ 1 → ∃ r ∈ pattern, k ∈ patternNames r ∧ 0 ∈ patternNames r := by
  decide

theorem connector_hub {n : Nat} {k : Tag} (off : k ≠ 1) :
    ∃ r ∈ connector n, name n k ∈ Names r ∧ 0 ∈ Names r := by
  obtain ⟨r,used,hk,hh⟩ := pattern_hub k off
  exact ⟨_,connector_mem.mpr ⟨r,used,rfl⟩,List.mem_map_of_mem hk,
    by simpa only [name_hub,placement_names] using (List.mem_map_of_mem (f := name n) hh)⟩

theorem connector_entrance (n : Nat) :
    ∃ r ∈ connector n, coreName n ∈ Names r ∧ name n 2 ∈ Names r := by
  refine ⟨placement n (1,2,3),connector_mem.mpr ⟨_,by decide,rfl⟩,?_⟩
  constructor
  · simpa only [name_terminal,placement_names] using
      (List.mem_map_of_mem (f := name n) (show 1 ∈ patternNames (1,2,3) by decide))
  · exact List.mem_map_of_mem (show 2 ∈ patternNames (1,2,3) by decide)

theorem aux_avoids_core {n a : Nat} {k : Tag} (aux : 2 ≤ k.val) : name n k ≠ coreName a := by
  intro eq
  have same := congrArg Fin.val (name_eq_core eq).1
  omega

def followsTerminal (k : Tag) : Bool := k == 2 || k == 5

theorem connector_model (n : Nat) (a : Nat → Bool)
    (same : ∀ k : Tag, 2 ≤ k.val → a (name n k) =
      if followsTerminal k then a (coreName n) else a 0) :
    Source (connector n) a := by
  intro r hr
  obtain ⟨p,hp,rfl⟩ := connector_mem.mp hr
  simp only [pattern,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact .inl (same 2 (by decide)).symm
  · exact .inr (same 5 (by decide)).symm
  · exact .inr (same 4 (by decide)).symm
  · exact .inl (same 3 (by decide)).symm

theorem connector_uniform_obstruction (n : Nat) (bit : Bool) :
    ∃ a : Nat → Bool, (∀ k : Tag, 2 ≤ k.val → a (name n k) = bit) ∧
      ∀ r ∈ connector n, ¬ rowHolds r a := by
  let a (x : Nat) : Bool := if x = 0 ∨ x = coreName n then !bit else bit
  have aux (k : Tag) (hk : 2 ≤ k.val) : a (name n k) = bit := by
    have nonzero : name n k ≠ 0 := by
      intro h
      have bad : k = 0 := name_injective n (h.trans (name_hub n).symm)
      subst k
      contradiction
    simp [a,nonzero,aux_avoids_core hk]
  refine ⟨a,aux,?_⟩
  intro r used
  obtain ⟨q,hq,rfl⟩ := connector_mem.mp used
  obtain ⟨central,first,second⟩ := pattern_row_layout q hq
  have center : a (name n q.1) = !bit := by
    rcases central with h | h <;> simp [h,a]
  change ¬ (a (name n q.1) = a (name n q.2.1) ∨ a (name n q.1) = a (name n q.2.2))
  rw [center,aux _ first,aux _ second]
  cases bit <;> decide

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage.RegularScope
