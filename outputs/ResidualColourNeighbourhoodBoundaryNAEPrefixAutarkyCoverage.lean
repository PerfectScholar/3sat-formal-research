import ResidualColourNeighbourhoodBoundaryNAEPrefixAutarky

namespace CanonicalResidual.NAE.LowOccurrence.PrefixAutarky

open Cslib.Logic.PL Cslib.Complexity
open TwoTerminal (touches localRows)
open RetainedBoundary (merge)

set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

def PrefixWitness (f : Formula) (h : List Nat) (b : Nat → Bool) : Prop :=
  ∀ r ∈ localRows f h, ∃ l k t, r = l :: k :: t ∧ l.1 ∈ h ∧ k.1 ∈ h ∧ Mix b [l,k]

theorem accepts_iff (f : Formula) (h : List Nat) : accepts f h = true ↔ ∃ b, PrefixWitness f h b := by
  rw [accepts,PhaseEnvelopes.twoSAT_correct (binary_test f h)]
  exact exists_congr (fun b => (CNF.eval_flatMap_eq_true_iff ..).trans
    (forall₂_congr (fun r _ => pair_test_exact h b r)))

def PrefixClosed (f : Formula) (h : List Nat) : Prop :=
  ∀ r ∈ localRows f h, ∀ l ∈ r.take 2, l.1 ∈ h

private theorem prefix_forced {f : Formula} {h : List Nat} {x : Nat} :
    x ∈ (pairRows (localRows f h)).vars ↔ ∃ r ∈ localRows f h, ∃ l ∈ r.take 2, l.1 = x := by
  constructor
  · intro used
    obtain ⟨q,listed,b,found⟩ := CNF.mem_vars.mp used
    obtain ⟨r,src,rfl⟩ := List.mem_map.mp listed
    exact ⟨r,src,(x,b),found,rfl⟩
  · rintro ⟨r,src,⟨x,b⟩,found,rfl⟩
    exact CNF.mem_vars.mpr ⟨r.take 2,List.mem_map_of_mem (f := List.take 2) src,b,found⟩

private theorem grows_here {f : Formula} {h : List Nat} {x : Nat} :
    x ∈ grow f h ↔ x ∈ f.distinctVars ∧ (x ∈ h ∨ x ∈ (pairRows (localRows f h)).vars) := by
  simp [grow,Bool.or_eq_true]

private theorem forced_live {f : Formula} {h : List Nat} {r : Row} (used : r ∈ localRows f h)
    {l : Lit} (inside : l ∈ r.take 2) : l.1 ∈ f.distinctVars :=
  CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr
    ⟨r,(TwoTerminal.mem_local.mp used).1,l.2,(List.take_sublist 2 r).subset inside⟩)

theorem closed_iff_grow {f : Formula} {h : List Nat} : PrefixClosed f h ↔ grow f h ⊆ h := by
  constructor
  · intro closed x used
    rcases (grows_here.mp used).2 with old | required
    · exact old
    · obtain ⟨r,listed,l,inside,rfl⟩ := prefix_forced.mp required
      exact closed r listed l inside
  · intro stable r used l inside
    exact stable (grows_here.mpr ⟨forced_live used inside,Or.inr (prefix_forced.mpr ⟨r,used,l,inside,rfl⟩)⟩)

private theorem grow_live (f : Formula) (h : List Nat) : grow f h ⊆ f.distinctVars :=
  fun _ used => (grows_here.mp used).1

private theorem grow_extends {f : Formula} {h : List Nat} (valid : h ⊆ f.distinctVars) : h ⊆ grow f h :=
  fun _ used => grows_here.mpr ⟨valid used,Or.inl used⟩

private theorem grow_monotone (f : Formula) {h k : List Nat} (less : h ⊆ k) : grow f h ⊆ grow f k := by
  intro v used
  obtain ⟨live,old | required⟩ := grows_here.mp used
  · exact grows_here.mpr ⟨live,Or.inl (less old)⟩
  · obtain ⟨r,part,l,inside,eq⟩ := prefix_forced.mp required
    obtain ⟨source,u,hu,uIn⟩ := TwoTerminal.mem_local.mp part
    exact grows_here.mpr ⟨live,Or.inr
      (prefix_forced.mpr ⟨r,TwoTerminal.mem_local.mpr ⟨source,u,hu,less uIn⟩,l,inside,eq⟩)⟩

private theorem stable_iterate (f : Formula) (i : Nat) (h : List Nat) (stable : grow f h ⊆ h) :
    PrefixClosed f ((grow f)^[i] h) := by
  induction i generalizing h with
  | zero => exact closed_iff_grow.mpr stable
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    exact ih _ (grow_monotone f stable)

private theorem set_subset {h k : List Nat} (sub : h ⊆ k) : h.toFinset ⊆ k.toFinset :=
  fun _ used => List.mem_toFinset.mpr (sub (List.mem_toFinset.mp used))

private theorem enough_rounds (f : Formula) (i : Nat) (h : List Nat) (valid : h ⊆ f.distinctVars)
    (enough : f.distinctVars.toFinset.card ≤ i + h.toFinset.card) : PrefixClosed f ((grow f)^[i] h) := by
  induction i generalizing h with
  | zero =>
    have limit := Finset.card_le_card (set_subset (grow_live f h))
    have equal := Finset.eq_of_subset_of_card_le (set_subset (grow_extends valid))
      (show (grow f h).toFinset.card ≤ h.toFinset.card by omega)
    exact closed_iff_grow.mpr (fun _ used => List.mem_toFinset.mp (equal ▸ List.mem_toFinset.mpr used))
  | succ i ih =>
    by_cases equal : h.toFinset = (grow f h).toFinset
    · exact stable_iterate f _ h (fun _ used => List.mem_toFinset.mp (equal ▸ List.mem_toFinset.mpr used))
    · have more := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨set_subset (grow_extends valid),equal⟩)
      rw [Function.iterate_succ_apply]
      exact ih _ (grow_live f h) (by omega)

theorem seed_scope_closed {f : Formula} {v : Nat} (live : v ∈ f.distinctVars) : PrefixClosed f (seedScope f v) := by
  apply enough_rounds
  · simpa using live
  · have size := List.toFinset_card_le f.distinctVars
    omega

theorem seed_scope_contains {f : Formula} {v : Nat} (live : v ∈ f.distinctVars) : v ∈ seedScope f v := by
  have persist (i : Nat) : v ∈ (grow f)^[i] [v] := by
    induction i with
    | zero => exact List.mem_cons_self
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact grows_here.mpr ⟨live,Or.inl ih⟩
  exact persist _

theorem seed_scope_least {f : Formula} {h : List Nat} {v : Nat} (closed : PrefixClosed f h) (inside : v ∈ h) :
    seedScope f v ⊆ h := by
  have small (i : Nat) : (grow f)^[i] [v] ⊆ h := by
    induction i with
    | zero => simpa using inside
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact fun _ used => closed_iff_grow.mp closed (grow_monotone f ih used)
  exact small _

private theorem witness_closed {f : Formula} {h : List Nat} {b : Nat → Bool} (witness : PrefixWitness f h b) :
    PrefixClosed f h := by
  intro r listed u hu
  obtain ⟨l,k,t,rfl,hl,hk,_⟩ := witness r listed
  have two : u = l ∨ u = k := by simpa using hu
  rcases two with rfl | rfl
  · exact hl
  · exact hk

private theorem witness_seed_accepted {f : Formula} {h : List Nat} {b : Nat → Bool}
    (witness : PrefixWitness f h b) {v : Nat} (live : v ∈ f.distinctVars) (inside : v ∈ h) :
    seedScope f v ∈ accepted f := by
  let c := seedScope f v
  have smaller : c ⊆ h := seed_scope_least (witness_closed witness) inside
  have closed := seed_scope_closed live
  refine List.mem_filter.mpr ⟨List.mem_dedup.mpr (List.mem_map_of_mem (f := seedScope f) live),(accepts_iff ..).mpr ?_⟩
  refine ⟨b,?_⟩
  intro r used
  obtain ⟨source,u,hu,hit⟩ := TwoTerminal.mem_local.mp used
  obtain ⟨l,k,t,form,_,_,mix⟩ := witness r (TwoTerminal.mem_local.mpr ⟨source,u,hu,smaller hit⟩)
  exact ⟨l,k,t,form,closed r used l (by simp [form]),closed r used k (by simp [form]),mix⟩

theorem mask_covers_witness {f : Formula} {h : List Nat} {b : Nat → Bool}
    (witness : PrefixWitness f h b) {v : Nat} (live : v ∈ f.distinctVars) (inside : v ∈ h) : v ∈ mask f :=
  List.mem_flatten.mpr ⟨seedScope f v,witness_seed_accepted witness live inside,seed_scope_contains live⟩

theorem witness_rows_erased {f : Formula} {h : List Nat} {b : Nat → Bool}
    (witness : PrefixWitness f h b) {r : Row} (used : r ∈ localRows f h) : r ∉ reduce f := by
  obtain ⟨src,l,inR,hit⟩ := TwoTerminal.mem_local.mp used
  have live := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,src,l.2,inR⟩)
  exact fun remains => (TwoTerminal.mem_outside.mp remains).2 _ inR (mask_covers_witness witness live hit)

theorem witness_compose {f : Formula} {h k : List Nat} {a b : Nat → Bool}
    (first : PrefixWitness f h a) (second : PrefixWitness (TwoTerminal.outsideRows f h) k b) :
    PrefixWitness f (h ++ k) (merge h b a) := by
  intro r used
  obtain ⟨source,l,hl,inside⟩ := TwoTerminal.mem_local.mp used
  by_cases touched : touches h r = true
  · obtain ⟨u,v,t,rfl,left,right,mix⟩ := first r (List.mem_filter.mpr ⟨source,touched⟩)
    have agrees : ∀ x ∈ [u,v], merge h b a x.1 = a x.1 := by
      intro x hx
      rcases (by simpa using hx : x = u ∨ x = v) with rfl | rfl <;> simp [merge,left,right]
    exact ⟨u,v,t,rfl,List.mem_append_left _ left,List.mem_append_left _ right,(mix_congr agrees).mpr mix⟩
  · have outside (u : Lit) (hu : u ∈ r) : u.1 ∉ h := fun near => touched (touches_iff.mpr ⟨u,hu,near⟩)
    have remaining := TwoTerminal.mem_outside.mpr ⟨source,outside⟩
    have more := (List.mem_append.mp inside).resolve_left (outside l hl)
    obtain ⟨u,v,t,rfl,left,right,mix⟩ := second r (TwoTerminal.mem_local.mpr ⟨remaining,l,hl,more⟩)
    have agrees : ∀ x ∈ [u,v], merge h b a x.1 = b x.1 := by
      intro x hx
      have before : x ∈ u :: v :: t := by
        rcases (by simpa using hx : x = u ∨ x = v) with rfl | rfl <;> simp
      simp [merge,outside x before]
    exact ⟨u,v,t,rfl,List.mem_append_right _ left,List.mem_append_right _ right,(mix_congr agrees).mpr mix⟩

private theorem restrict_witness {f g : Formula} {h : List Nat} {a : Nat → Bool}
    (sub : g ⊆ f) (witness : PrefixWitness f h a) : PrefixWitness g h a := by
  intro r used
  obtain ⟨src,l,hl,hit⟩ := TwoTerminal.mem_local.mp used
  exact witness r (TwoTerminal.mem_local.mpr ⟨sub src,l,hl,hit⟩)

private theorem compose_scopes {f : Formula} (groups : List (List Nat))
    (models : ∀ h ∈ groups, ∃ a, PrefixWitness f h a) : ∃ a, PrefixWitness f groups.flatten a := by
  induction groups with
  | nil =>
    refine ⟨fun _ => false,?_⟩
    intro r used
    obtain ⟨_,l,_,illegal⟩ := TwoTerminal.mem_local.mp used
    exact (List.not_mem_nil illegal).elim
  | cons h rest ih =>
    obtain ⟨a,first⟩ := models h List.mem_cons_self
    obtain ⟨b,tail⟩ := ih (fun k used => models k (List.mem_cons_of_mem _ used))
    exact ⟨merge h b a,witness_compose first (restrict_witness (fun _ used => (TwoTerminal.mem_outside.mp used).1) tail)⟩

theorem mask_witness (f : Formula) : ∃ a, PrefixWitness f (mask f) a :=
  compose_scopes (accepted f) (fun _ used => (accepts_iff ..).mp (List.mem_filter.mp used).2)

theorem mask_greatest (f : Formula) : accepts f (mask f) = true ∧
    ∀ h, accepts f h = true → ∀ v ∈ f.distinctVars, v ∈ h → v ∈ mask f := by
  refine ⟨(accepts_iff ..).mpr (mask_witness f),?_⟩
  intro h passes v live inside
  obtain ⟨a,witness⟩ := (accepts_iff ..).mp passes
  exact mask_covers_witness witness live inside

theorem residual_no_live_witness {f : Formula} {h : List Nat} {a : Nat → Bool}
    (witness : PrefixWitness (reduce f) h a) {x : Nat} (live : x ∈ (reduce f).vars) : x ∉ h := by
  intro included
  obtain ⟨b,prior⟩ := mask_witness f
  obtain ⟨r,listed,sign,used⟩ := CNF.mem_vars.mp live
  have before : r ∈ f := (TwoTerminal.mem_outside.mp listed).1
  have hit : r ∈ localRows f (mask f ++ h) :=
    TwoTerminal.mem_local.mpr ⟨before,(x,sign),used,List.mem_append_right _ included⟩
  exact witness_rows_erased (witness_compose prior witness) hit listed

theorem reduce_idempotent (f : Formula) : reduce (reduce f) = reduce f := by
  obtain ⟨a,witness⟩ := mask_witness (reduce f)
  apply List.filter_eq_self.mpr
  intro r used
  by_cases hit : touches (mask (reduce f)) r = true
  · obtain ⟨l,hl,inside⟩ := touches_iff.mp hit
    have live := CNF.mem_vars.mpr ⟨r,used,l.2,hl⟩
    exact (residual_no_live_witness witness live inside).elim
  · simpa using hit

#print axioms seed_scope_closed
#print axioms seed_scope_least
#print axioms mask_covers_witness
#print axioms witness_rows_erased
#print axioms witness_compose
#print axioms mask_greatest
#print axioms reduce_idempotent

end CanonicalResidual.NAE.LowOccurrence.PrefixAutarky
