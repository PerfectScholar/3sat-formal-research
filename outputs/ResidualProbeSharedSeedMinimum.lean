import ResidualProbeSharedSeedLists
import Mathlib.Data.Finset.Max

/-! Supports for the same signed conclusion are ordered by inclusion. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Minimum

open Cslib.Logic.PL

def Covers (a b : Table) : Prop := ∀ l s, (l,s) ∈ b → ∃ t ⊆ s,(l,t) ∈ a

def Same (a b : Table) : Prop := Covers a b ∧ Covers b a

theorem Covers.of_subset {a b : Table} (included : b ⊆ a) : Covers a b :=
  fun _ s used => ⟨s,fun _ h => h,included used⟩

theorem Covers.trans {a b c : Table} (ab : Covers a b) (bc : Covers b c) : Covers a c := by
  intro l s used
  obtain ⟨bSub,hb,seen⟩ := bc l s used
  obtain ⟨aSub,ha,found⟩ := ab l bSub seen
  exact ⟨aSub,ha.trans hb,found⟩

theorem Same.refl (a : Table) : Same a a := ⟨Covers.of_subset (fun _ h => h),Covers.of_subset (fun _ h => h)⟩

theorem Same.symm {a b : Table} (ab : Same a b) : Same b a := ⟨ab.2,ab.1⟩

theorem Same.trans {a b c : Table} (ab : Same a b) (bc : Same b c) : Same a c :=
  ⟨ab.1.trans bc.1,bc.2.trans ab.2⟩

def minimal (facts : Table) : Table := facts.filter
  (fun e => ¬ ∃ t ∈ facts, t.1 = e.1 ∧ t.2 ⊂ e.2)

theorem minimal_iff {facts : Table} {l : Lit} {s : Support} :
    (l,s) ∈ minimal facts ↔ (l,s) ∈ facts ∧ ¬ ∃ t ⊂ s,(l,t) ∈ facts := by
  rw [minimal,Finset.mem_filter]
  apply and_congr_right
  intro _
  apply not_congr
  constructor
  · rintro ⟨⟨x,t⟩,used,equal,sub⟩
    change x = l at equal
    subst x
    exact ⟨t,sub,used⟩
  · rintro ⟨t,sub,used⟩
    exact ⟨(l,t),used,rfl,sub⟩

theorem minimal_subset (facts : Table) : minimal facts ⊆ facts := Finset.filter_subset _ _

theorem minimal_covers (facts : Table) : Covers (minimal facts) facts := by
  intro l s used
  let candidates := facts.filter fun e => e.1 = l ∧ e.2 ⊆ s
  have present : (l,s) ∈ candidates := Finset.mem_filter.mpr ⟨used,rfl,fun _ h => h⟩
  obtain ⟨⟨x,t⟩,chosen,smallest⟩ := Finset.exists_min_image candidates (fun e => e.2.card) ⟨(l,s),present⟩
  obtain ⟨found,same,sub⟩ := Finset.mem_filter.mp chosen
  change x = l at same
  subst x
  refine ⟨t,sub,minimal_iff.mpr ⟨found,?_⟩⟩
  rintro ⟨q,less,inFacts⟩
  have possible : (l,q) ∈ candidates := Finset.mem_filter.mpr ⟨inFacts,rfl,less.subset.trans sub⟩
  exact (Nat.not_lt_of_ge (smallest _ possible)) (Finset.card_lt_card less)

theorem minimal_same (facts : Table) : Same (minimal facts) facts := ⟨minimal_covers facts,Covers.of_subset (minimal_subset facts)⟩

def Irredundant (facts : Table) : Prop := ∀ l s t,(l,s) ∈ facts → (l,t) ∈ facts → s ⊆ t → s = t

theorem minimal_irredundant (facts : Table) : Irredundant (minimal facts) := by
  intro l s t left right sub
  by_contra unequal
  exact (minimal_iff.mp right).2 ⟨s,Finset.ssubset_iff_subset_ne.mpr ⟨sub,unequal⟩,minimal_subset facts left⟩

theorem same_irredundant_eq {a b : Table} (aMin : Irredundant a) (bMin : Irredundant b) (same : Same a b) : a = b := by
  have leOf (x y : Table) (minimal : Irredundant x) (xy : Same x y) : x ⊆ y := by
    rintro ⟨l,s⟩ used
    obtain ⟨v,sub,visible⟩ := xy.2 l s used
    obtain ⟨t,inside,put⟩ := xy.1 l v visible
    have equal := minimal l t s put used (inside.trans sub)
    have agree : v = s := Finset.Subset.antisymm sub (equal ▸ inside)
    exact agree ▸ visible
  exact Finset.Subset.antisymm (leOf a b aMin same) (leOf b a bMin same.symm)

private theorem combine_capacity {cap : Nat} {facts : Table} {body : Clause Nat} {s : Support}
    (used : s ∈ combine cap facts body) : s.card ≤ cap := by
  cases body with
  | nil =>
    have empty : s = ∅ := Finset.mem_singleton.mp used
    simp [empty]
  | cons _ _ => exact (Finset.mem_filter.mp used).2

theorem combine_covers {a b : Table} (cover : Covers a b) (cap : Nat) (body : Clause Nat) {s : Support}
    (used : s ∈ combine cap b body) : ∃ t ∈ combine cap a body,t ⊆ s := by
  apply combine_complete body (combine_capacity used)
  intro l hl
  obtain ⟨v,vs,fromB⟩ := combine_sound used l hl
  obtain ⟨t,tv,fromA⟩ := cover l v fromB
  exact ⟨t,tv.trans vs,fromA⟩

theorem advance_covers {a b : Table} (cover : Covers a b) (cap : Nat) (vocab : Support) (pool : Finset Rule) :
    Covers (advance cap vocab pool a) (advance cap vocab pool b) := by
  intro l s used
  rcases Finset.mem_union.mp used with old | new
  · obtain ⟨t,sub,visible⟩ := cover l s old
    exact ⟨t,sub,Finset.mem_union_left _ visible⟩
  · obtain ⟨inRules,valid⟩ := Finset.mem_filter.mp new
    obtain ⟨⟨x,bs⟩,offered,combined⟩ := Finset.mem_biUnion.mp inRules
    obtain ⟨v,active,equal⟩ := Finset.mem_image.mp combined
    change (x,v) = (l,s) at equal
    cases equal
    obtain ⟨t,ready,inside⟩ := combine_covers cover cap bs active
    have fits' : fits cap vocab (l,t) := ⟨valid.1,inside.trans valid.2.1,(Finset.card_le_card inside).trans valid.2.2⟩
    exact ⟨t,inside,Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
      ⟨(l,bs),offered,Finset.mem_image.mpr ⟨t,ready,rfl⟩⟩,fits'⟩)⟩

theorem advance_same {a b : Table} (same : Same a b) (cap : Nat) (vocab : Support) (pool : Finset Rule) :
    Same (advance cap vocab pool a) (advance cap vocab pool b) :=
  ⟨advance_covers same.1 cap vocab pool,advance_covers same.2 cap vocab pool⟩

theorem conflict_covers {a b : Table} (cover : Covers a b) (cap : Nat) {s : Support}
    (used : s ∈ conflicts cap b) : ∃ t ∈ conflicts cap a,t ⊆ s := by
  obtain ⟨small,l,x,y,left,right,rfl⟩ := conflicts_iff.mp used
  obtain ⟨v,hv,later⟩ := cover l x left
  obtain ⟨w,hw,other⟩ := cover (opposite l) y right
  have sub := Finset.union_subset_union hv hw
  exact ⟨v ∪ w,conflicts_iff.mpr ⟨(Finset.card_le_card sub).trans small,l,v,w,later,other,rfl⟩,sub⟩

theorem decided_same {a b : Table} (same : Same a b) (cap : Nat) (empty : Bool) (pins : Clause Nat) :
    decided empty (conflicts cap a) pins = decided empty (conflicts cap b) pins := by
  rw [Bool.eq_iff_iff]
  simp only [decided,Bool.or_eq_true,decide_eq_true_eq]
  apply or_congr_right
  constructor
  · rintro ⟨s,used,inside⟩
    obtain ⟨t,found,sub⟩ := conflict_covers same.2 cap used
    exact ⟨t,found,sub.trans inside⟩
  · rintro ⟨s,used,inside⟩
    obtain ⟨t,found,sub⟩ := conflict_covers same.1 cap used
    exact ⟨t,found,sub.trans inside⟩

theorem minimal_unique_of_same {a b : Table} (same : Same a b) : minimal a = minimal b :=
  same_irredundant_eq (minimal_irredundant a) (minimal_irredundant b)
    ((minimal_same a).trans (same.trans (minimal_same b).symm))

theorem minimal_required {facts subtable : Table} (inside : subtable ⊆ facts) (kept : Covers subtable facts) :
    minimal facts ⊆ subtable := by
  rintro ⟨l,s⟩ used
  obtain ⟨source,noSmaller⟩ := minimal_iff.mp used
  obtain ⟨t,sub,visible⟩ := kept l s source
  have same : t = s := by
    by_contra unequal
    exact noSmaller ⟨t,Finset.ssubset_iff_subset_ne.mpr ⟨sub,unequal⟩,inside visible⟩
  exact same ▸ visible

end CanonicalResidual.Probe.SharedSeedConsequences.Minimum
