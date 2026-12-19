import ResidualSignedChoiceHallCuts
import Mathlib.Data.Finset.Powerset

/-! Full-row signed Hall obstructions on linear cores start at five variables. -/
namespace CanonicalResidual.SignedChoice.HallCuts

open Cslib.Logic.PL
open CanonicalResidual.SignedChoice.FixedRows (occurrenceRows mem_occurrenceRows)

private theorem read_row {f : CNF Nat} {r : Clause Nat} (here : r ∈ f) :
    ∃ i, i < f.length ∧ f.getD i [] = r := by
  obtain ⟨i,bound,atIndex⟩ := List.mem_iff_getElem.mp here
  exact ⟨i,bound,by simpa [List.getD_eq_getElem?_getD,bound] using atIndex⟩

theorem two_occurrences {f : CNF Nat} (unique : f.Nodup) {l : Literal Nat}
    (enough : 2 ≤ AutarkyProfile.occurrences f l) :
    ∃ i j, i ≠ j ∧ i ∈ occurrenceRows f (List.range f.length) l ∧
      j ∈ occurrenceRows f (List.range f.length) l := by
  let rows := f.filter (fun r => r.contains l)
  have many : 1 < rows.toFinset.card := by
    rw [List.toFinset_card_of_nodup (unique.filter _)]
    exact enough
  obtain ⟨r,hr,s,hs,apart⟩ := Finset.one_lt_card.mp many
  obtain ⟨origR,signR⟩ := List.mem_filter.mp (List.mem_toFinset.mp hr)
  obtain ⟨origS,signS⟩ := List.mem_filter.mp (List.mem_toFinset.mp hs)
  obtain ⟨i,inI,atI⟩ := read_row origR
  obtain ⟨j,inJ,atJ⟩ := read_row origS
  refine ⟨i,j,fun same => apart (atI.symm.trans (same ▸ atJ)),?_,?_⟩
  · exact mem_occurrenceRows.mpr ⟨List.mem_range.mpr inI,atI.symm ▸ (List.contains_iff_mem.mp signR)⟩
  · exact mem_occurrenceRows.mpr ⟨List.mem_range.mpr inJ,atJ.symm ▸ (List.contains_iff_mem.mp signS)⟩

private theorem same_name_of_shared_rows {f : CNF Nat} (linear : HornPair.LinearThree f) (unique : f.Nodup)
    {l k : Literal Nat} {i j : Nat} (apart : i ≠ j)
    (il : i ∈ occurrenceRows f (List.range f.length) l) (jl : j ∈ occurrenceRows f (List.range f.length) l)
    (ik : i ∈ occurrenceRows f (List.range f.length) k) (jk : j ∈ occurrenceRows f (List.range f.length) k) :
    l.1 = k.1 := by
  obtain ⟨ihi,il'⟩ := mem_occurrenceRows.mp il
  obtain ⟨jhj,jl'⟩ := mem_occurrenceRows.mp jl
  have hi := List.mem_range.mp ihi
  have hj := List.mem_range.mp jhj
  let ri := f[i]'hi
  let rj := f[j]'hj
  have rowI : f.getD i [] = ri := by simp [ri,List.getD_eq_getElem?_getD,hi]
  have rowJ : f.getD j [] = rj := by simp [rj,List.getD_eq_getElem?_getD,hj]
  have rowDistinct : ri ≠ rj := fun eq => apart (unique.eq_of_getElem_eq hi hj eq)
  have small := linear.2 ri (List.getElem_mem hi) rj (List.getElem_mem hj) rowDistinct
  have has (t : Literal Nat) (r : Clause Nat) (used : t ∈ r) : t.1 ∈ DistinctSupports.support r := by
    exact List.mem_toFinset.mpr (List.mem_map_of_mem used)
  refine Finset.card_le_one_iff.mp small ?_ ?_
  · exact Finset.mem_inter.mpr ⟨has _ _ (rowI ▸ il'),has _ _ (rowJ ▸ jl')⟩
  · exact Finset.mem_inter.mpr ⟨has _ _ (rowI ▸ (mem_occurrenceRows.mp ik).2),
      has _ _ (rowJ ▸ (mem_occurrenceRows.mp jk).2)⟩

theorem pairs_bound {f : CNF Nat} (linear : HornPair.LinearThree f) (rowUnique : f.Nodup) {pins : Pins}
    (unique : (names pins).Nodup) (enough : ∀ l ∈ pins,2 ≤ AutarkyProfile.occurrences f l) :
    pins.length ≤ (neighborhood (allPositions f) pins).toFinset.card.choose 2 := by
  classical
  let pool := pins.toFinset
  let near := (neighborhood (allPositions f) pins).toFinset
  have choosePair (l : {p // p ∈ pool}) := two_occurrences rowUnique (enough l.val (List.mem_toFinset.mp l.property))
  choose i j apart one two using choosePair
  have attends (l : {p // p ∈ pool}) (r : Nat) (used : r ∈ occurrenceRows f (List.range f.length) l.val) : r ∈ near := by
    obtain ⟨there,sign⟩ := mem_occurrenceRows.mp used
    exact List.mem_toFinset.mpr (mem_neighborhood.mpr ⟨there,l.val,List.mem_toFinset.mp l.property,sign⟩)
  let pair (l : {p // p ∈ pool}) : Finset Nat := {i l,j l}
  have inNear (l : {p // p ∈ pool}) : pair l ∈ near.powersetCard 2 := by
    apply Finset.mem_powersetCard.mpr
    refine ⟨Finset.insert_subset_iff.mpr ⟨attends l _ (one l),
      Finset.singleton_subset_iff.mpr (attends l _ (two l))⟩,?_⟩
    simp [pair,Finset.card_insert_of_notMem,apart l]
  have equalPair (l k : {p // p ∈ pool}) (same : pair l = pair k) : l = k := by
    have useK (r : Nat) (used : r ∈ pair l) : r ∈ occurrenceRows f (List.range f.length) k.val := by
      rw [same] at used
      rcases Finset.mem_insert.mp used with h | h
      · exact h.symm ▸ one k
      · exact (Finset.mem_singleton.mp h).symm ▸ two k
    have nameEq := same_name_of_shared_rows linear rowUnique (apart l) (one l) (two l)
      (useK _ (Finset.mem_insert_self _ _)) (useK _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    apply Subtype.ext
    exact List.inj_on_of_nodup_map unique (List.mem_toFinset.mp l.property) (List.mem_toFinset.mp k.property) nameEq
  have upper := Finset.card_le_card_of_injective (f := fun l : {p // p ∈ pool} => ⟨pair l,inNear l⟩)
    (fun l k same => equalPair l k (congrArg Subtype.val same))
  rwa [Finset.card_powersetCard,List.toFinset_card_of_nodup (List.Nodup.of_map Prod.fst unique)] at upper

theorem first_possible_full_cut {f : CNF Nat} (linear : HornPair.LinearThree f) (rowUnique : f.Nodup)
    {pins : Pins} (enough : ∀ l ∈ pins,2 ≤ AutarkyProfile.occurrences f l)
    (bad : deficient (allPositions f) pins = true) : 5 ≤ pins.length := by
  obtain ⟨unique,short⟩ := deficient_exact.mp bad
  have count := pairs_bound linear rowUnique unique enough
  by_contra! smaller
  let t := (neighborhood (allPositions f) pins).toFinset.card
  have small : t ≤ 3 := by dsimp [t]; omega
  change pins.length ≤ t.choose 2 at count
  change t < pins.length at short
  have n3 : pins.length ≤ 3 := count.trans (Nat.choose_le_choose 2 small)
  have t2 : t ≤ 2 := by omega
  have n1 : pins.length ≤ 1 := count.trans (Nat.choose_le_choose 2 t2)
  have t0 : t ≤ 0 := by omega
  have n0 : pins.length ≤ 0 := count.trans (Nat.choose_le_choose 2 t0)
  omega

theorem plan_width {cap : Nat} {ls pins : Pins} (used : pins ∈ plans cap ls) : pins.length ≤ cap := by
  induction cap generalizing ls pins with
  | zero => simpa [plans] using used
  | succ k ih =>
    rw [plans,List.mem_cons] at used
    rcases used with rfl | somewhere
    · simp
    · obtain ⟨_,_,below⟩ := List.mem_flatMap.mp somewhere
      obtain ⟨tail,seen,rfl⟩ := List.mem_map.mp below
      exact Nat.succ_le_succ (ih seen)

theorem no_small_full_cut {f : CNF Nat} (linear : HornPair.LinearThree f) (rowUnique : f.Nodup)
    (occurs : ∀ v ∈ f.distinctVars,∀ b : Bool,2 ≤ AutarkyProfile.occurrences f (v,b))
    {cap : Nat} (small : cap ≤ 4) : cuts cap (allPositions f) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro r used
  obtain ⟨pins,listed,bad,_⟩ := cuts_exact.mp used
  have five := first_possible_full_cut linear rowUnique
    (fun l hl => occurs _ (alphabet_exact.mp (plans_scope listed hl)) l.2) bad
  have four := (plan_width listed).trans small
  omega

end CanonicalResidual.SignedChoice.HallCuts
