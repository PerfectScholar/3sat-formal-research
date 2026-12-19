import ResidualTwoPivotScope
import DistinctSupports

namespace CanonicalResidual.FourLiteralCollapse

open Cslib.Logic.PL
open ThreeLiteralClosure (alphabet ordered in_ordered alphabet_contains)
open DistinctSupports (support support_mem)
open BoundedInputResolution (without opposite)
open FourLiteralReturn (rowMarks flipMark)

def UniqueWidthFour (f : CNF Nat) (r : Row) : Prop :=
  r.length = 4 ∧ ∀ s ∈ f,support s = support r → s = r

private theorem kept_literals {f : CNF Nat} {r : Row} (used : r ∈ f) {l : Literal Nat} :
    l ∈ ordered (alphabet f) r ↔ l ∈ r :=
  ⟨fun h => (in_ordered.mp h).2,fun h => in_ordered.mpr ⟨alphabet_contains used h,h⟩⟩

theorem normal_length {f : CNF Nat} {r : Row} (used : r ∈ f) (unique : r.Nodup) :
    (ordered (alphabet f) r).length = r.length := by
  have nodup : (ordered (alphabet f) r).Nodup := (List.nodup_dedup _).filter _
  exact Nat.le_antisymm (nodup.length_le_of_subset fun _ h => (kept_literals used).mp h)
    (unique.length_le_of_subset fun _ h => (kept_literals used).mpr h)

theorem normal_support {f : CNF Nat} {r : Row} (used : r ∈ f) :
    support (ordered (alphabet f) r) = support r := by
  ext v
  simp only [support_mem,kept_literals used]

theorem compact_keeps_wide {f : CNF Nat} {r : Row} (used : r ∈ f) (unique : r.Nodup)
    (wide : 5 ≤ r.length) : ∃ s ∈ compact f,5 ≤ s.length := by
  let s := ordered (alphabet f) r
  have width : s.length = r.length := normal_length used unique
  have no : s.length ≠ 4 := by omega
  have plain : s ∈ normal f := List.mem_map_of_mem used
  have stays : !replaceable (pool (normal f)) s = true := by simp [replaceable,no]
  refine ⟨s,List.mem_append_left _ (List.mem_filter.mpr ⟨plain,stays⟩),?_⟩
  omega

private theorem support_without {r : Row} {l : Literal Nat} (used : l ∈ r) :
    support r = insert l.1 (support (without l r)) := by
  ext v
  constructor
  · intro present
    obtain ⟨p,hp,eq⟩ := support_mem.mp present
    by_cases same : p = l
    · exact Finset.mem_insert.mpr (.inl (eq.symm.trans (congrArg Prod.fst same)))
    · exact Finset.mem_insert.mpr (.inr (support_mem.mpr ⟨p,List.mem_filter.mpr ⟨hp,bne_iff_ne.mpr same⟩,eq⟩))
  · rintro present
    rcases Finset.mem_insert.mp present with atPivot | after
    · exact support_mem.mpr ⟨l,used,atPivot.symm⟩
    · obtain ⟨p,hp,eq⟩ := support_mem.mp after
      exact support_mem.mpr ⟨p,(List.mem_filter.mp hp).1,eq⟩

private theorem mark_in_pool {g : CNF Nat} {l : Literal Nat} {d : Row} (used : (d,l) ∈ pool g) :
    ∃ s ∈ g, l ∈ s ∧ without l s = d := by
  obtain ⟨s,hs,m⟩ := List.mem_flatMap.mp (List.mem_dedup.mp used)
  obtain ⟨p,hp,eq⟩ := List.mem_map.mp m
  obtain ⟨same,rfl⟩ := (Prod.mk.injEq ..).mp eq
  exact ⟨s,(List.mem_filter.mp hs).1,hp,same⟩

theorem compact_keeps_unique {f : CNF Nat} {r : Row} (used : r ∈ f) (nodup : r.Nodup)
    (unique : UniqueWidthFour f r) : ∃ s ∈ compact f,s.length = 4 := by
  let t := ordered (alphabet f) r
  have present : t ∈ normal f := List.mem_map_of_mem used
  have width : t.length = 4 := (normal_length used nodup).trans unique.1
  have noMate : !replaceable (pool (normal f)) t = true := by
    cases found : replaceable (pool (normal f)) t
    · rfl
    · exfalso
      have marked : (rowMarks t).any (fun p => (pool (normal f)).contains (flipMark p)) = true :=
        (Bool.and_eq_true_iff.mp found).2
      obtain ⟨mark,membership,contains⟩ := List.any_eq_true.mp marked
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp membership
      obtain ⟨s,hs,op,matchErased⟩ := mark_in_pool (List.contains_iff_mem.mp contains)
      have same : support s = support t := by
        rw [support_without op,support_without hp]
        change insert p.1 (support (without (opposite p) s)) = insert p.1 (support (without p t))
        rw [matchErased]
      obtain ⟨raw,source,rfl⟩ := List.mem_map.mp hs
      rw [normal_support source,normal_support used] at same
      obtain rfl := unique.2 raw source same
      have neq : p ≠ opposite p := by
        obtain ⟨v,b⟩ := p
        cases b <;> simp [opposite]
      have still : p ∈ without (opposite p) t := List.mem_filter.mpr ⟨hp,bne_iff_ne.mpr neq⟩
      rw [matchErased] at still
      exact ((bne_iff_ne.mp (List.mem_filter.mp still).2) rfl)
  exact ⟨t,List.mem_append_left _ (List.mem_filter.mpr ⟨present,noMate⟩),width⟩

end CanonicalResidual.FourLiteralCollapse
