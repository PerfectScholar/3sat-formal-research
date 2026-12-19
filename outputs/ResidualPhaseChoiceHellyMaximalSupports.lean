import ResidualPhaseChoiceHellyShortTail

/-! A surviving pivot value is needed only through the exterior offers it
supports. Keep one representative of each inclusion-maximal support set. -/
namespace CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.MaximalSupports

open ChoicePair (Choice Domain State Model Unique)
open BinaryAffine (Lit)
open Anchored (Data Triple supports)
open WideRelativeCompletion.PairCompatibility

abbrev Signature := List Choice
abbrev Tagged := List (Lit × Signature)

def supportOn (ctx : (ChoicePair.Relation × Domain) × List Choice) (w : Lit) : Signature :=
  ctx.2.filter (supports ctx.1 w)

def signature (d : Data) (w : Lit) : Signature := supportOn (d.1,d.2.2.dedup) w

def tagged (d : Data) : Tagged :=
  let ctx := (d.1,d.2.2.dedup)
  d.1.2.1.map fun w => (w,supportOn ctx w)

def keys (xs : Tagged) : List Signature := (xs.map Prod.snd).dedup

def strictlyExtends (small large : Signature) : Bool :=
  decide (small.length < large.length) && small.all large.contains

def maxima (xs : List Signature) : List Signature :=
  xs.filter (fun s => !(xs.any (strictlyExtends s)))

def representative (xs : Tagged) (s : Signature) : Option Lit :=
  (xs.find? (fun p => p.2 == s)).map Prod.fst

def retained (d : Data) : List Lit :=
  let entries := tagged d
  (maxima (keys entries)).filterMap (representative entries)

def compress (d : Data) : Data := ((d.1.1,(retained d,d.1.2.2)),d.2)

def resolves (d : Data) (t : Triple) (z : Witnesses) : Bool :=
  let compact := compress (narrow d t z)
  decide (compact.1.2.1.length ≤ 3) && short compact

def refined := refinedWith resolves
def eligible (s : State) (r : Domain) : Bool := Local.eligible s r || refined s r
def pick (s : State) : Option Domain := s.1.find? (eligible s)
def advance (s : State) : State :=
  if ChoicePair.emptyDomain s then s else (pick s).elim s (project s)
def sweep (s : State) : State := advance^[s.1.length] s
def finish (s : State) : Option Bool := ChoicePair.decideResidual (sweep s)

set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

theorem mem_signature {d : Data} {w : Lit} {a : Choice} :
    a ∈ signature d w ↔ a ∈ d.2.2 ∧ supports d.1 w a = true := by
  simp [signature,supportOn]

private theorem tagged_mem {d : Data} {w : Lit} {s : Signature} :
    (w,s) ∈ tagged d ↔ w ∈ d.1.2.1 ∧ s = signature d w := by
  constructor
  · intro live
    obtain ⟨v,hv,e⟩ := List.mem_map.mp live
    have same : v = w := congrArg Prod.fst e
    subst v
    exact ⟨hv,(congrArg Prod.snd e).symm⟩
  · rintro ⟨live,rfl⟩
    exact List.mem_map_of_mem live

private theorem keys_mem {d : Data} {s : Signature} :
    s ∈ keys (tagged d) ↔ ∃ w ∈ d.1.2.1, signature d w = s := by
  constructor
  · intro live
    obtain ⟨⟨w,m⟩,first,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp live)
    have link := tagged_mem.mp first
    exact ⟨w,link.1,link.2.symm⟩
  · rintro ⟨w,hw,rfl⟩
    exact List.mem_dedup.mpr (List.mem_map_of_mem (tagged_mem.mpr ⟨hw,rfl⟩))

private theorem strictly_extends_exact {s t : Signature} :
    strictlyExtends s t = true ↔ s.length < t.length ∧ s ⊆ t := by
  simp only [strictlyExtends,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem]
  rfl

private theorem maximal_above {xs : List Signature} {s : Signature} (seen : s ∈ xs)
    {cap : Nat} (bounded : ∀ t ∈ xs, t.length ≤ cap) : ∃ t ∈ maxima xs, s ⊆ t := by
  have seek (fuel : Nat) (u : Signature) (hu : u ∈ xs) (rank : cap - u.length ≤ fuel) :
      ∃ t ∈ maxima xs, u ⊆ t := by
    induction fuel generalizing u with
    | zero =>
      have no : xs.any (strictlyExtends u) = false := by
        apply Bool.eq_false_iff.mpr
        intro found
        obtain ⟨v,hv,more⟩ := List.any_eq_true.mp found
        have size := bounded v hv
        have larger := (strictly_extends_exact.mp more).1
        omega
      exact ⟨u,List.mem_filter.mpr ⟨hu,by simp [no]⟩,fun _ h => h⟩
    | succ fuel ih =>
      cases h : xs.any (strictlyExtends u) with
      | false => exact ⟨u,List.mem_filter.mpr ⟨hu,by simp [h]⟩,fun _ p => p⟩
      | true =>
        obtain ⟨v,hv,more⟩ := List.any_eq_true.mp h
        obtain ⟨larger,includes⟩ := strictly_extends_exact.mp more
        have size := bounded v hv
        obtain ⟨t,ht,super⟩ := ih v hv (by omega)
        exact ⟨t,ht,fun _ p => super (includes p)⟩
  exact seek _ s seen le_rfl

private theorem representative_exact {d : Data} {s : Signature} {w : Lit}
    (hit : representative (tagged d) s = some w) : w ∈ d.1.2.1 ∧ signature d w = s := by
  obtain ⟨p,present,eq⟩ := Option.map_eq_some_iff.mp hit
  have inTags := List.mem_of_find?_eq_some present
  have found : (p.2 == s) = true := List.find?_some (p := fun entry : Lit × Signature => entry.2 == s) present
  have equalKey : p.2 = s := beq_iff_eq.mp found
  have key := tagged_mem.mp (show (p.1,p.2) ∈ tagged d from inTags)
  rw [← eq]
  exact ⟨key.1,key.2.symm.trans equalKey⟩

private theorem representative_exists {d : Data} {s : Signature} (live : s ∈ keys (tagged d)) :
    ∃ w, representative (tagged d) s = some w := by
  obtain ⟨v,hv,same⟩ := keys_mem.mp live
  have seen : (v,s) ∈ tagged d := tagged_mem.mpr ⟨hv,same.symm⟩
  unfold representative
  cases h : (tagged d).find? (fun p => p.2 == s) with
  | some p => exact ⟨p.1,rfl⟩
  | none => exact ((List.find?_eq_none.mp h) _ seen (by simp)).elim

theorem retained_subset (d : Data) : retained d ⊆ d.1.2.1 := by
  intro w hw
  obtain ⟨s,_,eq⟩ := List.mem_filterMap.mp hw
  exact (representative_exact eq).1

theorem retained_count (d : Data) : (retained d).length = (maxima (keys (tagged d))).length := by
  have count (ss : List Signature) (sub : ss ⊆ keys (tagged d)) :
      (ss.filterMap (representative (tagged d))).length = ss.length := by
    induction ss with
    | nil => rfl
    | cons s rest ih =>
      obtain ⟨w,chosen⟩ := representative_exists (sub (List.mem_cons_self (a := s)))
      have tail := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
      simp [chosen,tail]
  exact count _ List.filter_sublist.subset

theorem some_retained_extends {d : Data} {w : Lit} (used : w ∈ d.1.2.1) :
    ∃ v ∈ retained d, signature d w ⊆ signature d v := by
  have seen : signature d w ∈ keys (tagged d) := keys_mem.mpr ⟨w,used,rfl⟩
  have bound (s : Signature) (hs : s ∈ keys (tagged d)) : s.length ≤ d.2.2.dedup.length := by
    obtain ⟨v,_,rfl⟩ := keys_mem.mp hs
    exact List.filter_sublist.length_le
  obtain ⟨s,hs,includes⟩ := maximal_above seen bound
  obtain ⟨v,hv⟩ := representative_exists (List.mem_filter.mp hs).1
  refine ⟨v,List.mem_filterMap.mpr ⟨s,hs,hv⟩,?_⟩
  simpa only [(representative_exact hv).2] using includes

theorem compress_common {d : Data} {q : List Choice} (live : ∀ a ∈ q, a ∈ d.2.2) :
    Helly.Common (compress d).1.2.1 (supports (compress d).1) q ↔ Helly.Common d.1.2.1 (supports d.1) q := by
  constructor
  · rintro ⟨w,hw,good⟩
    exact ⟨w,retained_subset d hw,good⟩
  · rintro ⟨w,hw,good⟩
    obtain ⟨v,hv,includes⟩ := some_retained_extends hw
    exact ⟨v,hv,fun a ha => (mem_signature.mp (includes (mem_signature.mpr ⟨live a ha,good a ha⟩))).2⟩

theorem compress_all_coherent (d : Data) : AllCoherent (compress d) ↔ AllCoherent d := by
  constructor
  · intro pass q live pairs
    exact (compress_common (d := d) live).mp (pass q live pairs)
  · intro pass q live pairs
    exact (compress_common (d := d) live).mpr (pass q live pairs)

private theorem filter_sublist_of_subset {α : Type} (xs : List α) (p q : α → Bool)
    (included : xs.filter p ⊆ xs.filter q) : (xs.filter p).Sublist (xs.filter q) := by
  induction xs with
  | nil => exact List.Sublist.refl _
  | cons x xs ih =>
    have small : xs.filter p ⊆ xs.filter q := by
      intro a ha
      have live := List.mem_filter.mp ha
      have good := (List.mem_filter.mp (included (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ live.1,live.2⟩))).2
      exact List.mem_filter.mpr ⟨live.1,good⟩
    have sub := ih small
    cases hp : p x <;> cases hq : q x
    · simpa [hp,hq] using sub
    · simpa [hp,hq] using List.Sublist.cons x sub
    · have impossible := List.mem_filter.mp (included (List.mem_filter.mpr ⟨List.mem_cons_self,by simp [hp]⟩))
      simp [hq] at impossible
    · simpa [hp,hq] using List.Sublist.cons_cons x sub

theorem retained_minimal (d : Data) (other : List Lit) (usesOriginal : other ⊆ d.1.2.1)
    (covers : ∀ w ∈ d.1.2.1, ∃ v ∈ other, signature d w ⊆ signature d v) : (retained d).length ≤ other.length := by
  have nd : (maxima (keys (tagged d))).Nodup := List.filter_sublist.nodup (List.nodup_dedup _)
  have represented : maxima (keys (tagged d)) ⊆ other.map (signature d) := by
    intro s hs
    obtain ⟨w,hw,rfl⟩ := keys_mem.mp (List.mem_filter.mp hs).1
    obtain ⟨v,hv,inc⟩ := covers w hw
    have seen : signature d v ∈ keys (tagged d) := keys_mem.mpr ⟨v,usesOriginal hv,rfl⟩
    have sub : (signature d w).Sublist (signature d v) := filter_sublist_of_subset _ _ _ inc
    have lengthEq : (signature d w).length = (signature d v).length := by
      apply le_antisymm sub.length_le
      by_contra bad
      have longer : (signature d w).length < (signature d v).length := by omega
      have more := List.any_eq_true.mpr ⟨signature d v,seen,strictly_extends_exact.mpr ⟨longer,inc⟩⟩
      have stop := (List.mem_filter.mp hs).2
      simp [more] at stop
    rw [sub.eq_of_length lengthEq]
    exact List.mem_map_of_mem hv
  simpa only [retained_count,List.length_map] using nd.length_le_of_subset represented

theorem retained_length_le (d : Data) : (retained d).length ≤ d.1.2.1.length :=
  retained_minimal d _ (fun _ h => h) (fun w hw => ⟨w,hw,fun _ h => h⟩)

theorem resolves_exact_when_small {d : Data} {t : Triple} {z : Witnesses}
    (width : (retained (narrow d t z)).length ≤ 3) : resolves d t z = true ↔ TailLift d t z := by
  have bound : (compress (narrow d t z)).1.2.1.length ≤ 3 := width
  have test : decide ((compress (narrow d t z)).1.2.1.length ≤ 3) = true := decide_eq_true bound
  simp only [resolves,test,Bool.true_and]
  exact (short_exact bound).trans ((compress_all_coherent (narrow d t z)).trans narrow_exact)

theorem resolves_sound {d : Data} {t : Triple} {z : Witnesses} (pass : resolves d t z = true) : TailLift d t z :=
  (resolves_exact_when_small (of_decide_eq_true (Bool.and_eq_true_iff.mp pass).1)).mp pass

theorem resolves_of_short_tail {d : Data} {t : Triple} {z : Witnesses} (old : ShortTail.resolves d t z = true) :
    resolves d t z = true := by
  by_cases width : (narrow d t z).1.2.1.length ≤ 3
  · exact (resolves_exact_when_small ((retained_length_le _).trans width)).mpr (ShortTail.resolves_sound old)
  · have raw : Critical.covers d t z = true := by simpa only [ShortTail.resolves,ite_eq_right width] using old
    have lift := tail_lift_of_covers raw
    let n := narrow d t z
    have each (a : Choice) (ha : a ∈ n.2.2) : a ∈ d.2.2 ∧ keepTail d t z a = true := List.mem_filter.mp ha
    have all : ∃ w ∈ n.1.2.1, ∀ a ∈ n.2.2, supports n.1 w a = true := by
      unfold Critical.covers at raw
      obtain ⟨w,hw,pass⟩ := List.any_eq_true.mp raw
      have links := Bool.and_eq_true_iff.mp pass
      refine ⟨w,List.mem_filter.mpr ⟨hw,links.1⟩,?_⟩
      intro a ha
      have pair := each a ha
      have ok := List.all_eq_true.mp links.2 a pair.1
      change supports d.1 w a = true
      simpa [pair.2] using ok
    obtain ⟨w,hw,extensions⟩ := all
    have one : (retained n).length ≤ 1 := by
      apply retained_minimal n [w] (fun v hv => (List.mem_singleton.mp hv).symm ▸ hw)
      intro v _
      refine ⟨w,by simp,fun a ha => ?_⟩
      have inPool := (mem_signature.mp ha).1
      exact mem_signature.mpr ⟨inPool,extensions a inPool⟩
    exact (resolves_exact_when_small (one.trans (by decide))).mpr lift

theorem refined_project_exact {s : State} {r : Domain} (unique : Unique s) (used : r ∈ s.1)
    (nonempty : r.1 ≠ []) (pass : refined s r = true) : Model (project s r) ↔ Model s :=
  refined_with_project_exact resolves_sound unique used nonempty pass

theorem advance_exact {s : State} (unique : Unique s) : Unique (advance s) ∧ (Model (advance s) ↔ Model s) := by
  by_cases empty : ChoicePair.emptyDomain s = true
  · simpa [advance,empty] using unique
  cases selected : pick s with
  | none => simpa [advance,empty,selected] using unique
  | some r =>
    have seen := List.mem_of_find?_eq_some selected
    have nonempty : r.1 ≠ [] := fun eq => empty (List.any_eq_true.mpr ⟨r,seen,by simp [eq]⟩)
    rw [advance,ite_eq_right empty,selected]
    refine ⟨project_unique unique,?_⟩
    rcases Bool.or_eq_true_iff.mp (List.find?_some selected : eligible s r = true) with old | added
    · exact project_exact unique seen nonempty ((Local.eligible_eq s r) ▸ old)
    · exact refined_project_exact unique seen nonempty added

theorem sweep_exact {s : State} (unique : Unique s) : Unique (sweep s) ∧ (Model (sweep s) ↔ Model s) := by
  have invariant (n : Nat) : Unique (advance^[n] s) ∧ (Model (advance^[n] s) ↔ Model s) := by
    induction n with
    | zero => exact ⟨unique,Iff.rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have step := advance_exact ih.1
      exact ⟨step.1,step.2.trans ih.2⟩
  exact invariant _

theorem finish_exact {s : State} (unique : Unique s) {b : Bool} (out : finish s = some b) :
    b = true ↔ ¬ Model s :=
  (ChoicePair.residual_exact out).trans (not_congr (sweep_exact unique).2)

end CanonicalResidual.ProjectionWidth.ChoiceHelly.Critical.ShortTail.MaximalSupports
