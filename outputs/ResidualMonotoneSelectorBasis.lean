import ResidualTwoPinChoiceSelectorShort

/-! An explicit positive DNF represents the selector condition. Query
completion needs one candidate per allowed term; only the inclusion-minimal
sets of active, query-sensitive gates need to produce residual formulas. -/
namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.OppositeBinaryBalance (Assignment)
open SelectorModes (pairOn)

set_option maxRecDepth 8500
set_option maxHeartbeats 3000000

abbrev Terms := List (List Nat)
abbrev Keys := List Pair

def names (terms : Terms) : List Nat := terms.flatten

def enabled (terms : Terms) (a : Assignment) : Prop :=
  ∃ term ∈ terms, ∀ n ∈ term,a n = true

def base (terms : Terms) (pins : Pins) : List Nat :=
  (names terms).filter fun n => pins.contains (n,true)

def obeys (terms : Terms) (pins : Pins) (live : List Nat) : Bool :=
  pins.all fun l => !(names terms).contains l.1 || (live.contains l.1 == l.2)

def candidates (terms : Terms) (pins : Pins) : List (List Nat) :=
  ((terms.map fun term => base terms pins ++ term).filter (obeys terms pins))

def patch (terms : Terms) (live : List Nat) (a : Assignment) : Assignment := fun n =>
  if (names terms).contains n then live.contains n else a n

theorem obeys_exact (terms : Terms) (pins : Pins) (live : List Nat) :
    obeys terms pins live = true ↔ ∀ l ∈ pins,l.1 ∈ names terms → live.contains l.1 = l.2 := by
  simp only [obeys,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq]
  constructor
  · intro okay l used selector
    exact (okay l used).resolve_left (fun no =>
      Bool.false_ne_true (no.symm.trans (List.contains_iff_mem.mpr selector)))
  · intro okay l used
    by_cases selector : l.1 ∈ names terms
    · exact .inr (okay l used selector)
    · exact .inl (Bool.eq_false_iff.mpr (fun yes => selector (List.contains_iff_mem.mp yes)))

theorem candidates_sound {terms : Terms} {pins : Pins} {live : List Nat}
    (made : live ∈ candidates terms pins) (a : Assignment) :
    enabled terms (patch terms live a) ∧ obeys terms pins live = true := by
  obtain ⟨before,fit⟩ := List.mem_filter.mp made
  obtain ⟨term,used,rfl⟩ := List.mem_map.mp before
  refine ⟨⟨term,used,fun n inTerm => ?_⟩,fit⟩
  have selected : n ∈ names terms := List.mem_flatten.mpr ⟨term,used,inTerm⟩
  have on : n ∈ base terms pins ++ term := List.mem_append_right _ inTerm
  simp only [patch,List.contains_iff_mem.mpr selected,ite_true,List.contains_iff_mem.mpr on]

theorem candidates_complete {terms : Terms} {pins : Pins} {a : Assignment}
    (seed : enabled terms a) (fixed : (unitRows pins).eval a = true) :
    ∃ live ∈ candidates terms pins, ∀ n ∈ live,a n = true := by
  obtain ⟨term,used,whole⟩ := seed
  let live := base terms pins ++ term
  have lower (n : Nat) (seen : n ∈ live) : a n = true := by
    rcases List.mem_append.mp seen with old | attached
    · have lit := List.contains_iff_mem.mp (List.mem_filter.mp old).2
      exact (unitRows_exact _ _).mp fixed (n,true) lit
    · exact whole n attached
  have respects : obeys terms pins live = true := by
    apply (obeys_exact ..).mpr
    intro l seen selector
    have eq := (unitRows_exact _ _).mp fixed l seen
    cases bit : l.2
    · apply Bool.eq_false_iff.mpr
      intro on
      exact Bool.false_ne_true (bit.symm.trans (eq.symm.trans (lower _ (List.contains_iff_mem.mp on))))
    · apply List.contains_iff_mem.mpr
      apply List.mem_append_left _
      exact List.mem_filter.mpr ⟨selector,List.contains_iff_mem.mpr (by
        obtain ⟨n,v⟩ := l
        change v = true at bit
        subst v
        exact seen)⟩
  exact ⟨live,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨term,used,rfl⟩,respects⟩,lower⟩

theorem candidates_count (terms : Terms) (pins : Pins) : (candidates terms pins).length ≤ terms.length :=
  (List.length_filter_le _ _).trans_eq (List.length_map _)

def sensitiveBits (h t : Option Bool) : Bool :=
  !(h == some true) && ((h == some false) || !(t == some true))

def sensitive (pins : Pins) (g : Gated) : Bool :=
  sensitiveBits (lookup pins (hiddenHead g)) (lookup pins (hiddenTail g))

def keys (gs : List Gated) (pins : Pins) : Keys :=
  ((gs.filter (sensitive pins)).map Prod.fst).dedup

def signature (ks : Keys) (live : List Nat) : Keys := ks.filter (pairOn live)

def observed (terms : Terms) (gs : List Gated) (pins : Pins) : List Keys :=
  ((candidates terms pins).map (signature (keys gs pins))).dedup

def inside (small large : Keys) : Bool := small.all large.contains

def strict (small large : Keys) : Bool := inside small large && !(inside large small)

def minimal (profiles : List Keys) : List Keys :=
  profiles.filter fun k => !(profiles.any fun smaller => strict smaller k)

def basis (terms : Terms) (gs : List Gated) (pins : Pins) : List Keys :=
  minimal (observed terms gs pins)

theorem inside_exact (small large : Keys) : inside small large = true ↔ small ⊆ large := by
  change inside small large = true ↔ ∀ p ∈ small,p ∈ large
  simp only [inside,List.all_eq_true,List.contains_iff_mem]

theorem strict_exact (small large : Keys) :
    strict small large = true ↔ small ⊆ large ∧ ¬ large ⊆ small := by
  rw [strict,Bool.and_eq_true,Bool.not_eq_true',inside_exact]
  exact and_congr_right fun _ => (Bool.eq_false_iff.trans (not_congr (inside_exact ..)))

private theorem strict_length {a b : Keys} (ndA : a.Nodup) (ndB : b.Nodup)
    (smaller : strict a b = true) : a.length < b.length := by
  classical
  have incl := (strict_exact ..).mp smaller
  have strictSets : a.toFinset ⊂ b.toFinset := by
    apply lt_of_le_not_ge
    · intro x used
      exact List.mem_toFinset.mpr (incl.1 (List.mem_toFinset.mp used))
    · intro back
      exact incl.2 (fun x used => List.mem_toFinset.mp (back (List.mem_toFinset.mpr used)))
  simpa only [List.toFinset_card_of_nodup ndA,List.toFinset_card_of_nodup ndB] using
    Finset.card_lt_card strictSets

theorem minimal_covers {profiles : List Keys} (nd : ∀ p ∈ profiles,p.Nodup)
    {k : Keys} (used : k ∈ profiles) : ∃ best ∈ minimal profiles,best ⊆ k := by
  classical
  have existsSize : ∃ n : Nat, ∃ b ∈ profiles,b ⊆ k ∧ b.length = n :=
    ⟨k.length,k,used,by intro n h; exact h,rfl⟩
  obtain ⟨best,among,below,measure⟩ := Nat.find_spec existsSize
  refine ⟨best,List.mem_filter.mpr ⟨among,?_⟩,below⟩
  rw [Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨p,inProfiles,dominated⟩ := List.any_eq_true.mp hit
  have lower : p ⊆ best := ((strict_exact ..).mp dominated).1
  have small := strict_length (nd p inProfiles) (nd best among) dominated
  have under : p ⊆ k := by
    intro n member
    exact below (lower member)
  have no := Nat.find_min' existsSize ⟨p,inProfiles,under,rfl⟩
  omega

theorem minimal_antichain {profiles : List Keys} {a b : Keys}
    (ha : a ∈ minimal profiles) (hb : b ∈ minimal profiles) : strict a b = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  have aRaw := (List.mem_filter.mp ha).1
  have bMin := (List.mem_filter.mp hb).2
  rw [Bool.not_eq_true'] at bMin
  exact Bool.false_ne_true (bMin.symm.trans (List.any_eq_true.mpr ⟨a,aRaw,yes⟩))

theorem observed_shape {terms : Terms} {gs : List Gated} {pins : Pins} {k : Keys}
    (used : k ∈ observed terms gs pins) : ∃ live ∈ candidates terms pins,k = signature (keys gs pins) live := by
  obtain ⟨live,chosen,eq⟩ := List.mem_map.mp (List.mem_dedup.mp used)
  exact ⟨live,chosen,eq.symm⟩

theorem observed_nodup {terms : Terms} {gs : List Gated} {pins : Pins} {k : Keys}
    (used : k ∈ observed terms gs pins) : k.Nodup := by
  obtain ⟨_,_,rfl⟩ := observed_shape used
  exact (List.nodup_dedup _).filter _

theorem basis_count (terms : Terms) (gs : List Gated) (pins : Pins) :
    (basis terms gs pins).length ≤ terms.length := by
  apply (List.length_filter_le _ _).trans
  apply (List.dedup_sublist _).length_le.trans
  simpa only [List.length_map] using candidates_count terms pins

theorem selected_of_sensitive {gs : List Gated} {pins : Pins} {g : Gated} (used : g ∈ gs)
    (changes : sensitive pins g = true) (live : List Nat) :
    (signature (keys gs pins) live).contains g.1 = pairOn live g.1 := by
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem]
  have included : g.1 ∈ keys gs pins :=
    List.mem_dedup.mpr (List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨used,changes⟩,rfl⟩)
  exact ⟨fun chosen => (List.mem_filter.mp chosen).2,fun on => List.mem_filter.mpr ⟨included,on⟩⟩

private theorem insensitive_truth :
    ∀ (h t : Option Bool) (a b first last : Bool),
      sensitiveBits h t = false → residualBit a first last h t = residualBit b first last h t := by
  decide +kernel

theorem insensitive_eliminates {pins : Pins} {g : Gated} (same : sensitive pins g = false)
    (a b first last : Bool) :
    residualBit a first last (lookup pins (hiddenHead g)) (lookup pins (hiddenTail g)) =
      residualBit b first last (lookup pins (hiddenHead g)) (lookup pins (hiddenTail g)) := by
  exact insensitive_truth _ _ a b first last same

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone
