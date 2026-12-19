import ResidualWidePairCachedDenials
import Mathlib.Data.Finset.Prod

namespace CanonicalResidual.WidePairSupport.CachedDenials

open Cslib.Logic.PL Finset
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open TwoClauseConsequences (candidates candidates_exact)
open TwoWideBinaryClosure.Cached (Lit)

set_option maxHeartbeats 1600000

private def positivePairs (v : Finset Lit) : Finset (Lit × Lit) :=
  (v ×ˢ v).filter fun p => p.1.1 < p.2.1

private theorem paired_bound {v : Finset Lit} (flipClosed : ∀ l ∈ v,l.negate ∈ v) :
    2 * ((positivePairs v).card + v.card) ≤ v.card * v.card := by
  classical
  let asc := positivePairs v
  let desc := asc.image Prod.swap
  let same := (v ×ˢ (univ : Finset Bool)).image
    fun p => (p.1,if p.2 then p.1.negate else p.1)
  have rising {p : Lit × Lit} (h : p ∈ asc) : p.1.1 < p.2.1 := (mem_filter.mp h).2
  have falling {p : Lit × Lit} (h : p ∈ desc) : p.2.1 < p.1.1 := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    exact rising hq
  have equal {p : Lit × Lit} (h : p ∈ same) : p.1.1 = p.2.1 := by
    obtain ⟨⟨l,b⟩,_,rfl⟩ := mem_image.mp h
    cases b <;> rfl
  have apart : Disjoint asc desc := disjoint_left.mpr fun _ hp hq =>
    (Nat.lt_asymm (rising hp) (falling hq))
  have away : Disjoint (asc ∪ desc) same := disjoint_left.mpr fun p hp hq => by
    rcases mem_union.mp hp with up | down
    · exact (Nat.ne_of_lt (rising up)) (equal hq)
    · exact (Nat.ne_of_lt (falling down)) (equal hq).symm
  have descCount : desc.card = asc.card := card_image_of_injective _ Prod.swap_injective
  have diagCount : same.card = 2 * v.card := by
    have inject : Function.Injective (fun p : Lit × Bool => (p.1,if p.2 then p.1.negate else p.1)) := by
      rintro ⟨l,a⟩ ⟨m,b⟩ samePair
      have names : l = m := congrArg Prod.fst samePair
      subst m
      cases a <;> cases b <;> try rfl
      all_goals
        obtain ⟨u,c⟩ := l
        cases c <;> simp [Std.Sat.Literal.negate] at samePair
    rw [card_image_of_injective _ inject,card_product]
    simp [Nat.mul_comm]
  have sits : (asc ∪ desc) ∪ same ⊆ v ×ˢ v := by
    intro p hp
    rcases mem_union.mp hp with h | h
    · rcases mem_union.mp h with h | h
      · exact (mem_filter.mp h).1
      · obtain ⟨q,hq,rfl⟩ := mem_image.mp h
        obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp hq).1
        exact mem_product.mpr ⟨b,a⟩
    · obtain ⟨⟨l,b⟩,fromPool,rfl⟩ := mem_image.mp h
      have used := (mem_product.mp fromPool).1
      exact mem_product.mpr ⟨used,by
        cases b
        · exact used
        · exact flipClosed _ used⟩
  have bound := card_le_card sits
  rw [card_union_of_disjoint away,card_union_of_disjoint apart,descCount,diagCount,card_product] at bound
  change (positivePairs v).card + (positivePairs v).card + 2 * v.card ≤ v.card * v.card at bound
  omega

theorem keys_bound (f : CNF Nat) : (keys f).length ≤ 1 + 2 * f.numVars ^ 2 := by
  classical
  let lits := (GuardImplicationTable.vertices f).toFinset
  let pairs := positivePairs lits
  let singles := lits.image fun l => ([l] : Clause Nat)
  let doubles := pairs.image fun p => ([p.1,p.2] : Clause Nat)
  let total := insert ([] : Clause Nat) (singles ∪ doubles)
  have vertex {l : Lit} (used : l.1 ∈ f.vars) : l ∈ lits :=
    List.mem_toFinset.mpr ((GuardImplicationTable.vertices_mem f l).mpr used)
  have covered : (keys f).toFinset ⊆ total := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp (List.mem_toFinset.mp hp))
    have ⟨small,vars⟩ := candidates_exact.mp hq
    rcases q with _ | ⟨l,_ | ⟨r,_ | ⟨s,rest⟩⟩⟩
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ (vertex (vars l (by simp)))))
    · have hl := vertex (vars l (by simp))
      have hr := vertex (vars r (by simp))
      by_cases same : l.1 = r.1
      · exact mem_insert_of_mem (mem_union_left _ (mem_image.mpr ⟨l,hl,by simp [key,same]⟩))
      · have take (a b : Lit) (ha : a ∈ lits) (hb : b ∈ lits) (order : a.1 < b.1) :
            [a,b] ∈ total := mem_insert_of_mem (mem_union_right _
            (mem_image_of_mem _ (mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,order⟩ : (a,b) ∈ pairs)))
        by_cases increasing : l.1 < r.1
        · simpa [key,same,increasing] using take l r hl hr increasing
        · have decreasing : r.1 < l.1 := by omega
          simpa [key,same,increasing] using take r l hr hl decreasing
    · simp at small
  have short := (card_le_card covered).trans (card_insert_le _ _)
  have merged := card_union_le (s := singles) (t := doubles)
  have singleBound : singles.card ≤ lits.card := card_image_le
  have doubleBound : doubles.card ≤ pairs.card := card_image_le
  have loopCount := paired_bound (v := lits) (fun l hl =>
    vertex ((GuardImplicationTable.vertices_mem f l).mp (List.mem_toFinset.mp hl)))
  have letters : lits.card ≤ f.numVars + f.numVars := by
    rw [← GuardImplicationTable.vertices_size]
    exact (GuardImplicationTable.vertices f).toFinset_card_le
  have square : lits.card * lits.card ≤ 4 * f.numVars ^ 2 := by
    calc
      lits.card * lits.card ≤ (f.numVars + f.numVars) * (f.numVars + f.numVars) := Nat.mul_le_mul letters letters
      _ = _ := by ring
  have unique : (keys f).Nodup := List.nodup_dedup _
  rw [List.toFinset_card_of_nodup unique] at short
  change 2 * (pairs.card + lits.card) ≤ lits.card * lits.card at loopCount
  omega

theorem liveKeys_bound (f : CNF Nat) : (liveKeys f).length ≤ 1 + 2 * f.numVars ^ 2 :=
  (List.length_filter_le ..).trans (keys_bound f)

end CanonicalResidual.WidePairSupport.CachedDenials
