import ResidualAffineBoundarySyndromeGuardReachNative

namespace CanonicalResidual.PhaseJoin.GuardPathProjection

open Cslib.Logic.PL
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.GuardReach (Wire ReachEnd active active_mono bySet clash clash_exact guards on active_mem)

set_option maxHeartbeats 1300000

def Fires (ws : List Wire) (r : Clause Nat) : Prop := ReachEnd (bySet ws r)

def Enables (flag : Literal Nat → Bool) (r : Clause Nat) : Prop :=
  ∀ l ∈ r, flag l = true

def Covers (ws : List Wire) (f : CNF Nat) : Prop :=
  ∀ flag : Literal Nat → Bool, ReachEnd (active ws flag) ↔ ∃ r ∈ f, Enables flag r

theorem fires_mono {ws : List Wire} {r s : Clause Nat} (sub : r ⊆ s) (route : Fires ws r) :
    Fires ws s :=
  CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.GuardReach.reach_mono
    (active_mono ws fun _ h => List.contains_iff_mem.mpr (sub (List.contains_iff_mem.mp h))) route

theorem fires_leads {ws : List Wire} {r : Clause Nat} (route : Fires ws r)
    {flag : Literal Nat → Bool} (enabled : Enables flag r) : ReachEnd (active ws flag) :=
  CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.GuardReach.reach_mono
    (active_mono ws fun l h => enabled l (List.contains_iff_mem.mp h)) route

theorem cover_fires {ws : List Wire} {f : CNF Nat} (cover : Covers ws f) {r : Clause Nat}
    (mem : r ∈ f) : Fires ws r :=
  (cover r.contains).mpr ⟨r,mem,fun _ h => List.contains_iff_mem.mpr h⟩

def prependChoices (head : Clause Nat) (tails : CNF Nat) : CNF Nat :=
  head.flatMap fun l => tails.map (l :: ·)

def choices : Nat → CNF Nat → CNF Nat
  | 0, rows => if rows.isEmpty then [[]] else []
  | n+1, rows => if rows.isEmpty then [[]]
    else prependChoices (rows.headD []) (choices n rows.tail)

def available (ws : List Wire) (omitted : Clause Nat) : Clause Nat :=
  (guards ws).filter fun l => !omitted.contains l

def testDrop (ws : List Wire) (omitted : Clause Nat) : Option (Clause Nat) :=
  let bag := available ws omitted
  if clash (bySet ws bag) then some bag else none

def search (cap : Nat) (ws : List Wire) (known : CNF Nat) : Option (Clause Nat) :=
  (choices cap known).findSome? (testDrop ws)

theorem choices_hit {cap : Nat} {known : CNF Nat} {drop : Clause Nat}
    (picked : drop ∈ choices cap known) {r : Clause Nat} (mem : r ∈ known) :
    ∃ l ∈ r, l ∈ drop := by
  induction cap generalizing known drop with
  | zero =>
    cases known <;> simp [choices] at picked mem
  | succ cap ih =>
    cases known with
    | nil => simp at mem
    | cons c cs =>
      obtain ⟨l,hl,tail,hTail,rfl⟩ : ∃ l ∈ c, ∃ tail ∈ choices cap cs, l :: tail = drop := by
        simpa [choices,prependChoices,List.mem_flatMap,List.mem_map] using picked
      rcases List.mem_cons.mp mem with rfl | rest
      · exact ⟨l,hl,List.mem_cons_self⟩
      · obtain ⟨k,hk,hDrop⟩ := ih hTail rest
        exact ⟨k,hk,List.mem_cons_of_mem _ hDrop⟩

theorem choices_find {cap : Nat} {known : CNF Nat} (few : known.length ≤ cap)
    (flag : Literal Nat → Bool) (absent : ∀ r ∈ known, ¬ Enables flag r) :
    ∃ drop ∈ choices cap known, ∀ l ∈ drop, flag l = false := by
  induction cap generalizing known with
  | zero =>
    have empty : known = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero few)
    subst known
    exact ⟨[],by simp [choices],by simp⟩
  | succ cap ih =>
    cases known with
    | nil => exact ⟨[],by simp [choices],by simp⟩
    | cons r rs =>
      obtain ⟨l,hl,off⟩ : ∃ l ∈ r, flag l = false := by
        by_contra no
        apply absent r List.mem_cons_self
        intro l hl
        cases h : flag l with
        | false => exact (no ⟨l,hl,h⟩).elim
        | true => rfl
      obtain ⟨tail,picked,disabled⟩ := ih (by simpa using few)
        (fun c hc => absent c (List.mem_cons_of_mem _ hc))
      exact ⟨l::tail,by simp only [choices,List.isEmpty_cons,Bool.false_eq_true,ite_false,List.headD_cons,
        List.tail_cons,prependChoices,List.mem_flatMap,List.mem_map]; exact ⟨l,hl,tail,picked,rfl⟩,
        fun k hk => (List.mem_cons.mp hk).elim (fun same => same.symm ▸ off) (disabled k)⟩

theorem testDrop_some {ws : List Wire} {drop r : Clause Nat} (found : testDrop ws drop = some r) :
    r = available ws drop ∧ Fires ws r := by
  simp only [testDrop] at found
  split at found
  · rename_i yes
    cases found
    exact ⟨rfl,(clash_exact _).mp yes⟩
  · contradiction

theorem available_exact {ws : List Wire} {drop : Clause Nat} {flag : Literal Nat → Bool}
    (off : ∀ l ∈ drop, flag l = false) : active ws flag ⊆ bySet ws (available ws drop) := by
  intro e he
  obtain ⟨w,hw,live,rfl⟩ := active_mem.mp he
  apply active_mem.mpr
  refine ⟨w,hw,?_,rfl⟩
  cases tag : w.1 with
  | none => rfl
  | some l =>
    have yes : flag l = true := by simpa [on,tag] using live
    have h : l ∈ guards ws := by
      apply List.mem_dedup.mpr
      exact List.mem_flatMap.mpr ⟨w,hw,by simp [tag]⟩
    have nd : l ∉ drop := fun h => Bool.noConfusion (yes.symm.trans (off l h))
    simpa [on,tag,available,List.contains_iff_mem] using And.intro h nd

theorem search_some {cap : Nat} {ws : List Wire} {known : CNF Nat} {r : Clause Nat}
    (found : search cap ws known = some r) : Fires ws r ∧ ∀ c ∈ known, ¬ c ⊆ r := by
  obtain ⟨drop,used,queried⟩ := List.exists_of_findSome?_eq_some found
  obtain ⟨rfl,live⟩ := testDrop_some queried
  refine ⟨live,fun c hc sub => ?_⟩
  obtain ⟨l,hl,off⟩ := choices_hit used hc
  have never : l ∉ drop := by
    have keep := (List.mem_filter.mp (sub hl)).2
    simpa [List.contains_iff_mem] using keep
  exact never off

theorem search_none {cap : Nat} {ws : List Wire} {known : CNF Nat} (few : known.length ≤ cap)
    (found : search cap ws known = none) (knownLive : ∀ c ∈ known, Fires ws c) : Covers ws known := by
  intro flag
  refine ⟨fun route => ?_,fun ⟨r,hr,live⟩ => fires_leads (knownLive r hr) live⟩
  by_contra none
  obtain ⟨drop,used,off⟩ := choices_find few flag (fun r hr yes => none ⟨r,hr,yes⟩)
  have reaches := CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.GuardReach.reach_mono (available_exact (ws := ws) off) route
  have missing := List.findSome?_eq_none_iff.mp found drop used
  simp [testDrop,(clash_exact _).mpr reaches] at missing

def withoutLabel (r : Clause Nat) (l : Literal Nat) : Clause Nat := r.filter (· != l)

def trimStep (ws : List Wire) (r : Clause Nat) (l : Literal Nat) : Clause Nat :=
  let smaller := withoutLabel r l
  if clash (bySet ws smaller) then smaller else r

def minimize (ws : List Wire) (r : Clause Nat) : Clause Nat := r.foldl (trimStep ws) r

theorem withoutLabel_mem {r : Clause Nat} {l x : Literal Nat} :
    x ∈ withoutLabel r l ↔ x ∈ r ∧ x ≠ l := by
  simp [withoutLabel,List.mem_filter]

theorem trimStep_sublist (ws : List Wire) (r : Clause Nat) (l : Literal Nat) :
    (trimStep ws r l).Sublist r := by
  simp only [trimStep]
  split
  · exact List.filter_sublist
  · exact List.Sublist.refl _

private theorem trimStep_fires {ws : List Wire} {r : Clause Nat} (live : Fires ws r) (l : Literal Nat) :
    Fires ws (trimStep ws r l) := by
  simp only [trimStep]
  split
  · rename_i yes
    exact (clash_exact _).mp yes
  · exact live

private theorem fold_subset (ws : List Wire) (keys r : Clause Nat) :
    keys.foldl (trimStep ws) r ⊆ r := by
  induction keys generalizing r with
  | nil => exact fun _ h => h
  | cons l ls ih => exact fun _ h => (trimStep_sublist ws r l).subset (ih _ h)

private theorem fold_fires {ws : List Wire} (keys : Clause Nat) {r : Clause Nat} (live : Fires ws r) :
    Fires ws (keys.foldl (trimStep ws) r) := by
  induction keys generalizing r with
  | nil => exact live
  | cons l ls ih => exact ih (trimStep_fires live l)

private theorem fold_kept_necessary (ws : List Wire) (keys : Clause Nat)
    {r : Clause Nat} {l : Literal Nat} (tested : l ∈ keys)
    (kept : l ∈ keys.foldl (trimStep ws) r) :
    ¬ Fires ws (withoutLabel (keys.foldl (trimStep ws) r) l) := by
  induction keys generalizing r with
  | nil => simp at tested
  | cons k ks ih =>
    change ¬ Fires ws (withoutLabel (ks.foldl (trimStep ws) (trimStep ws r k)) l)
    refine (List.mem_cons.mp tested).elim (fun same => ?_) (fun rest => ih rest kept)
    subst k
    intro live
    have stepKept := fold_subset ws ks (trimStep ws r l) kept
    have subset : withoutLabel (ks.foldl (trimStep ws) (trimStep ws r l)) l ⊆ withoutLabel r l :=
      fun _ h => withoutLabel_mem.mpr
        ⟨(trimStep_sublist ws r l).subset (fold_subset ws ks _ (withoutLabel_mem.mp h).1),
          (withoutLabel_mem.mp h).2⟩
    have opens := (clash_exact _).mpr (fires_mono subset live)
    have impossible : l ∈ withoutLabel r l := by simpa [trimStep,opens] using stepKept
    exact (withoutLabel_mem.mp impossible).2 rfl

theorem minimize_subset (ws : List Wire) (r : Clause Nat) : minimize ws r ⊆ r := fold_subset ws r r

theorem minimize_fires {ws : List Wire} {r : Clause Nat} (live : Fires ws r) :
    Fires ws (minimize ws r) := fold_fires r live

theorem minimize_least {ws : List Wire} {r s : Clause Nat} (sub : s ⊆ minimize ws r)
    (live : Fires ws s) : minimize ws r ⊆ s := by
  intro l hl
  by_contra missing
  have smaller : s ⊆ withoutLabel (minimize ws r) l :=
    fun k hk => withoutLabel_mem.mpr ⟨sub hk,fun same => missing (same ▸ hk)⟩
  exact fold_kept_necessary ws r (minimize_subset ws r hl) hl (fires_mono smaller live)

end CanonicalResidual.PhaseJoin.GuardPathProjection
