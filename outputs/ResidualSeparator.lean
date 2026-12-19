import ResidualMatching
import Mathlib.Data.Finset.Powerset

/-! A bounded interior whose touched clauses can be solved for every
boundary assignment can be removed by exact existential projection. -/
namespace CanonicalResidual.Separator

open Cslib.Logic.PL Finset

def IsBoundary (f : Key) (fence inside : Finset Nat) : Prop :=
  vars (touched f inside) ⊆ inside ∪ fence

instance (f : Key) (fence inside : Finset Nat) : Decidable (IsBoundary f fence inside) :=
  inferInstanceAs (Decidable (vars (touched f inside) ⊆ inside ∪ fence))

def Compatible (f : Key) (fence inside : Finset Nat) : Prop :=
  ∀ bits ∈ fence.powerset, ∃ localBits ∈ inside.powerset,
    ∀ row ∈ touched f inside, ∃ lit ∈ row, decide (lit.1 ∈ localBits ∪ bits) = lit.2

instance (f : Key) (fence inside : Finset Nat) : Decidable (Compatible f fence inside) := by
  unfold Compatible
  infer_instance

def cutCheck (cap : Nat) (f : Key) (fence inside : Finset Nat) : Bool :=
  if inside.Nonempty ∧ inside ⊆ vars f ∧ Disjoint inside fence ∧
      inside.card ≤ cap ∧ IsBoundary f fence inside then
    decide (Compatible f fence inside)
  else false

theorem cutCheck_iff {cap : Nat} {f : Key} {fence inside : Finset Nat} :
    cutCheck cap f fence inside = true ↔
      inside.Nonempty ∧ inside ⊆ vars f ∧ Disjoint inside fence ∧
        inside.card ≤ cap ∧ IsBoundary f fence inside ∧ Compatible f fence inside := by
  unfold cutCheck
  split <;> simp_all

def outside (f : Key) (inside : Finset Nat) : Key := f \ touched f inside

theorem lift_outside {f : Key} {fence inside : Finset Nat}
    (separate : Disjoint inside fence) (boundary : IsBoundary f fence inside)
    (compatible : Compatible f fence inside) {a : Nat → Bool} (valid : Holds a (outside f inside)) :
    ∃ b : Nat → Bool, (∀ v ∉ inside, b v = a v) ∧ Holds b f := by
  let bits := fence.filter fun v => a v = true
  obtain ⟨localBits, localSub, witness⟩ := compatible bits
    (Finset.mem_powerset.mpr (Finset.filter_subset _ _))
  have sub := Finset.mem_powerset.mp localSub
  let b (v : Nat) := if v ∈ inside then decide (v ∈ localBits) else a v
  have agrees (v : Nat) (old : v ∉ inside) : b v = a v := ite_eq_right old
  refine ⟨b, agrees, ?_⟩
  intro row present
  by_cases cut : row ∈ touched f inside
  · obtain ⟨lit, hl, yes⟩ := witness row cut
    refine ⟨lit, hl, ?_⟩
    have scope := boundary (mem_vars.mpr ⟨row, cut, lit.2, hl⟩)
    by_cases picked : lit.1 ∈ inside
    · have notBorder : lit.1 ∉ fence :=
        fun touch => Finset.disjoint_left.mp separate picked touch
      simpa only [b, ite_eq_left picked, Finset.mem_union, bits, Finset.mem_filter,
        notBorder, false_and, or_false] using yes
    · have onBorder := (Finset.mem_union.mp scope).resolve_left picked
      have notLocal : lit.1 ∉ localBits := fun h => picked (sub h)
      simpa only [b, ite_eq_right picked, Finset.mem_union, bits, Finset.mem_filter,
        onBorder, notLocal, false_or, true_and, Bool.decide_eq_true] using yes
  · obtain ⟨lit, hl, yes⟩ := valid row (Finset.mem_sdiff.mpr ⟨present, cut⟩)
    have notPicked : lit.1 ∉ inside := fun h => cut (mem_touched.mpr ⟨present, lit, hl, h⟩)
    exact ⟨lit, hl, (agrees _ notPicked).trans yes⟩

theorem cut_sat {cap : Nat} {f : Key} {fence inside : Finset Nat}
    (checked : cutCheck cap f fence inside = true) : Sat (outside f inside) ↔ Sat f := by
  obtain ⟨_, _, disjoint, _, boundary, compatible⟩ := cutCheck_iff.mp checked
  constructor
  · rintro ⟨a, valid⟩
    obtain ⟨b, _, yes⟩ := lift_outside disjoint boundary compatible valid
    exact ⟨b, yes⟩
  · rintro ⟨a, yes⟩
    exact ⟨a, fun row present => yes row (Finset.mem_sdiff.mp present).1⟩

theorem vars_outside_subset (f : Key) (inside : Finset Nat) :
    vars (outside f inside) ⊆ vars f \ inside := by
  intro v present
  obtain ⟨row, kept, s, lit⟩ := mem_vars.mp present
  obtain ⟨original, away⟩ := Finset.mem_sdiff.mp kept
  exact Finset.mem_sdiff.mpr ⟨mem_vars.mpr ⟨row, original, s, lit⟩, fun h =>
    away (mem_touched.mpr ⟨original, (v,s), lit, h⟩)⟩

theorem cut_decreases {cap : Nat} {f : Key} {fence inside : Finset Nat}
    (checked : cutCheck cap f fence inside = true) :
    (vars (outside f inside)).card < (vars f).card := by
  obtain ⟨⟨v, hv⟩, sub, _⟩ := cutCheck_iff.mp checked
  apply (Finset.card_le_card (vars_outside_subset f inside)).trans_lt
  apply (Finset.card_le_card (t := (vars f).erase v) ?_).trans_lt
    (Finset.card_erase_lt_of_mem (sub hv))
  intro w present
  obtain ⟨old, away⟩ := Finset.mem_sdiff.mp present
  exact Finset.mem_erase.mpr ⟨fun eq => away (eq.symm ▸ hv), old⟩

theorem cut_table_size (fence inside : Finset Nat) :
    fence.powerset.card * inside.powerset.card = 2 ^ (fence.card + inside.card) := by
  simp only [Finset.card_powerset, pow_add]

theorem extend_inside {f : Key} {fence inside : Finset Nat} (boundary : IsBoundary f fence inside)
    {row : Row} (present : row ∈ f) {p q : Literal Nat} (hp : p ∈ row) (hq : q ∈ row)
    (entered : p.1 ∈ inside) (outsideFence : q.1 ∉ fence) : q.1 ∈ inside := by
  have touchedRow := mem_touched.mpr ⟨present, p, hp, entered⟩
  exact (Finset.mem_union.mp (boundary (mem_vars.mpr ⟨row,touchedRow,q.2,hq⟩))).resolve_right outsideFence

theorem compatible_of_closed_subset {f : Key} {fence inside larger : Finset Nat}
    (included : inside ⊆ larger) (separate : Disjoint larger fence)
    (closed : IsBoundary f fence inside) (witness : Compatible f fence larger) :
    Compatible f fence inside := by
  intro bits present
  obtain ⟨localBits, hlocal, hits⟩ := witness bits present
  refine ⟨localBits ∩ inside, Finset.mem_powerset.mpr Finset.inter_subset_right, ?_⟩
  intro row seen
  obtain ⟨original, p, hp, placed⟩ := mem_touched.mp seen
  have seenLarger := mem_touched.mpr ⟨original,p,hp,included placed⟩
  obtain ⟨l, hl, yes⟩ := hits row seenLarger
  refine ⟨l, hl, ?_⟩
  have equal : l.1 ∈ (localBits ∩ inside) ∪ bits ↔ l.1 ∈ localBits ∪ bits := by
    constructor
    · intro member
      exact (Finset.mem_union.mp member).elim
        (fun h => Finset.mem_union_left _ (Finset.mem_inter.mp h).1) (Finset.mem_union_right _)
    · intro member
      rcases Finset.mem_union.mp member with insideLarger | boundaryBit
      · have active := Finset.mem_powerset.mp hlocal insideLarger
        have disjoint : l.1 ∉ fence := fun on => Finset.disjoint_left.mp separate active on
        have scope := closed (mem_vars.mpr ⟨row,seen,l.2,hl⟩)
        exact Finset.mem_union_left _ (Finset.mem_inter.mpr
          ⟨insideLarger,(Finset.mem_union.mp scope).resolve_right disjoint⟩)
      · exact Finset.mem_union_right _ boundaryBit
  simpa only [equal] using yes

end CanonicalResidual.Separator

#print axioms CanonicalResidual.Separator.lift_outside
#print axioms CanonicalResidual.Separator.cut_sat
#print axioms CanonicalResidual.Separator.cut_decreases
