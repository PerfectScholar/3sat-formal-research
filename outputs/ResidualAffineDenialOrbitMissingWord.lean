import ResidualAffineDenialOrbitPeriodQuotient

/-! Recover the unique unoccupied word from coordinate counts, without
enumerating words of the chart. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement

open Cslib.Logic.PL
open Cslib.BitString (enumList enumList_succ mem_enumList length_enumList nodup_enum)
open AffineRows (Equations)
open Cofactor (Assignment)
open PeriodQuotient (Good bit)

set_option maxRecDepth 17500
set_option maxHeartbeats 4200000

def ones (ws : List Word) (i : Nat) : Nat := (ws.filter (bit · i)).length

def recover (t : Table) : Word :=
  (List.range t.1.length).map fun i => decide (ones t.2 i < 2^(t.1.length-1))

def complement (t : Table) : Option Equations :=
  if t.2.isEmpty then some []
  else if t.2.length == 2^t.1.length then some [⟨[],true⟩]
  else if t.2.length + 1 == 2^t.1.length then some (TwoKernels.pinned t.1 (recover t))
  else none

private theorem ones_append (xs ys : List Word) (i : Nat) :
    ones (xs ++ ys) i = ones xs i + ones ys i := by
  simp only [ones,List.filter_append,List.length_append]

private theorem ones_extend_head (ws : List Word) :
    ones (ws.flatMap fun w => [false :: w,true :: w]) 0 = ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [List.flatMap_cons,ones_append,ih]
    change 1 + ws.length = ws.length + 1
    exact Nat.add_comm ..

private theorem ones_extend_tail (ws : List Word) (i : Nat) :
    ones (ws.flatMap fun w => [false :: w,true :: w]) (i+1) = 2 * ones ws i := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have two : ones [false :: w,true :: w] (i+1) = 2 * ones [w] i := by
      have same (b : Bool) : bit (b :: w) (i+1) = bit w i := by
        simp only [bit,List.getD_cons_succ]
      cases h : bit w i <;> simp [ones,same,h]
    rw [List.flatMap_cons,ones_append,ih,two,show w :: ws = [w] ++ ws from rfl,ones_append,Nat.mul_add]

private theorem ones_balanced {n i : Nat} (range : i < n) :
    ones (enumList n) i = 2^(n-1) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [enumList_succ,Nat.succ_sub_one]
    cases i with
    | zero => rw [ones_extend_head,length_enumList]
    | succ i =>
      have inside : i < n := by omega
      rw [ones_extend_tail,ih inside]
      have e : n = n-1+1 := by omega
      conv_rhs => rw [e,Nat.pow_succ,Nat.mul_comm]

theorem words_in_cube {t : Table} (good : Good t) :
    t.2.toFinset ⊆ (enumList t.1.length).toFinset := by
  intro w hw
  exact List.mem_toFinset.mpr (mem_enumList.mpr (good.2 w (List.mem_toFinset.mp hw)))

theorem enum_nodup (n : Nat) : (enumList n).Nodup :=
  (nodup_enum n).map List.ofFn_injective

private theorem bit_count (ws : List Word) (nd : ws.Nodup) (i : Nat) :
    (ws.toFinset.filter fun w => bit w i = true).card = ones ws i := by
  have same : (ws.toFinset.filter fun w => bit w i = true) = (ws.filter fun w => bit w i).toFinset := by
    ext w
    simp
  rw [same,List.toFinset_card_of_nodup (nd.filter _)]
  rfl

theorem recover_unique {t : Table} (good : Good t) (count : t.2.length+1 = 2^t.1.length) :
    ∀ w : Word, w.length = t.1.length → (w = recover t ↔ w ∉ t.2) := by
  classical
  let n := t.1.length
  let U := (enumList n).toFinset
  let filled := t.2.toFinset
  have portion : filled ⊆ U := words_in_cube good
  have whole : U.card = 2^n := by simp [U,List.toFinset_card_of_nodup (enum_nodup _)]
  have occupied : filled.card = t.2.length := List.toFinset_card_of_nodup good.1
  have size : (U \ filled).card = 1 := by
    rw [Finset.card_sdiff_of_subset portion,whole,occupied]
    change t.2.length+1 = 2^n at count
    omega
  obtain ⟨v,unique⟩ := Finset.card_eq_one.mp size
  have one : v ∈ U \ filled := by rw [unique]; exact Finset.mem_singleton_self _
  obtain ⟨inU,missing⟩ := Finset.mem_sdiff.mp one
  have vlen := mem_enumList.mp (List.mem_toFinset.mp inU)
  have assembled : U = insert v filled := by
    ext w
    rw [Finset.mem_insert]
    constructor
    · intro present
      by_cases old : w ∈ filled
      · exact Or.inr old
      · have other := Finset.mem_sdiff.mpr ⟨present,old⟩
        rw [unique,Finset.mem_singleton] at other
        exact Or.inl other
    · rintro (rfl | old)
      · exact inU
      · exact portion old
  have tally (i : Nat) : ones (enumList n) i = ones t.2 i + (if bit v i then 1 else 0) := by
    rw [← bit_count _ (enum_nodup _) _,← bit_count _ good.1 _]
    change (U.filter fun w => bit w i = true).card =
      (filled.filter fun w => bit w i = true).card + (if bit v i then 1 else 0)
    rw [assembled,Finset.filter_insert]
    cases on : bit v i
    · simp
    · simp [missing]
  have recovered : recover t = v := by
    apply List.ext_getElem?
    intro i
    simp only [recover,List.getElem?_map]
    by_cases bound : i < n
    · have entry : (List.range n)[i]? = some i := by
        rw [List.getElem?_eq_getElem (by simpa using bound),List.getElem_range]
      change (((List.range n)[i]?).map fun k => decide (ones t.2 k < 2^(n-1))) = v[i]?
      rw [entry]
      have step : decide (ones t.2 i < 2^(n-1)) = bit v i := by
        rw [← ones_balanced bound,tally i]
        cases bit v i <;> simp
      have hv : i < v.length := vlen.symm ▸ bound
      simp [step,bit,List.getD_eq_getElem?_getD,hv]
    · have absent : (List.range n)[i]? = none :=
        List.getElem?_eq_none (by simpa using Nat.le_of_not_gt bound)
      have other : v[i]? = none := List.getElem?_eq_none (vlen.symm ▸ Nat.le_of_not_gt bound)
      change (((List.range n)[i]?).map fun k => decide (ones t.2 k < 2^(n-1))) = v[i]?
      rw [absent,other]
      rfl
  intro w width
  rw [recovered]
  constructor
  · rintro rfl used
    exact missing (List.mem_toFinset.mpr used)
  · intro fresh
    have hw : w ∈ U \ filled := Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (mem_enumList.mpr width),
      fun h => fresh (List.mem_toFinset.mp h)⟩
    simpa only [unique,Finset.mem_singleton] using hw

theorem complement_exact {t : Table} (good : Good t) {out : Equations}
    (hit : complement t = some out) (a : Assignment) :
    out.Holds a ↔ signature t.1 a ∉ t.2 := by
  unfold complement at hit
  split at hit
  · rename_i empty
    obtain rfl := (Option.some.inj hit).symm
    have no : t.2 = [] := List.isEmpty_iff.mp empty
    simp [no,AffineSystem.Holds]
  · split at hit
    · rename_i full
      obtain rfl := (Option.some.inj hit).symm
      have all : t.2.toFinset = (enumList t.1.length).toFinset := by
        apply Finset.eq_of_subset_of_card_le (words_in_cube good)
        rw [List.toFinset_card_of_nodup good.1,List.toFinset_card_of_nodup (enum_nodup _),length_enumList]
        exact (beq_iff_eq.mp full).ge
      have one : signature t.1 a ∈ t.2 := List.mem_toFinset.mp
        (all.symm ▸ List.mem_toFinset.mpr (mem_enumList.mpr (signature_length ..)))
      simp [AffineSystem.Holds,AffineEquation.Holds,Bool.zero_eq_false,one]
    · split at hit
      · rename_i one
        obtain rfl := (Option.some.inj hit).symm
        have wide : (recover t).length = t.1.length := by simp [recover]
        exact (TwoKernels.pinned_exact wide a).trans (recover_unique good (beq_iff_eq.mp one) _ (signature_length ..))
      · contradiction

/-- The missing words, in ambient coordinates of the table, are empty or
closed under translation by differences of their own points. -/
def AffineOutside (t : Table) : Prop :=
  ∀ x y z : Word, x.length = t.1.length → y.length = t.1.length → z.length = t.1.length →
    x ∉ t.2 → y ∉ t.2 → z ∉ t.2 → addWord z (addWord x y) ∉ t.2

theorem complement_available (source : Table) (affine : AffineOutside (PeriodQuotient.compress source)) :
    ∃ rows, complement (PeriodQuotient.compress source) = some rows := by
  classical
  let t := PeriodQuotient.compress source
  change ∃ rows, complement t = some rows
  let U := (enumList t.1.length).toFinset
  let filled := t.2.toFinset
  have good := PeriodQuotient.compress_good source
  cases empty : t.2.isEmpty with
  | true => exact ⟨[],by simp [complement,empty]⟩
  | false =>
    have nonempty : t.2 ≠ [] := by intro eq; simp [eq] at empty
    have unique : (U \ filled).card ≤ 1 := by
      apply Finset.card_le_one_iff.mpr
      intro x y hx hy
      obtain ⟨inX,outX⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨inY,outY⟩ := Finset.mem_sdiff.mp hy
      have xl := mem_enumList.mp (List.mem_toFinset.mp inX)
      have yl := mem_enumList.mp (List.mem_toFinset.mp inY)
      let v := addWord x y
      have vlen : v.length = t.1.length := (PeriodQuotient.add_len (xl.trans yl.symm)).trans xl
      by_contra different
      have nonzero : ∃ i < t.1.length, bit v i = true := by
        by_contra none
        apply different
        apply PeriodQuotient.word_ext (xl.trans yl.symm)
        intro i hi
        have off : bit v i = false := Bool.eq_false_iff.mpr (fun on => none ⟨i,xl ▸ hi,on⟩)
        have add : bit x i + bit y i = false :=
          (PeriodQuotient.bit_add (xl.trans yl.symm) hi).symm.trans off
        have eq (a b : Bool) : a + b = false → a = b := by cases a <;> cases b <;> decide
        exact eq _ _ add
      apply PeriodQuotient.compress_period_free source nonempty
      refine ⟨vlen,nonzero,fun w hw => ?_⟩
      have wl := good.2 w hw
      have zw : (addWord w v).length = t.1.length :=
        (PeriodQuotient.add_len (wl.trans vlen.symm)).trans wl
      by_contra missing
      apply affine x y (addWord w v) xl yl zw
        (fun h => outX (List.mem_toFinset.mpr h)) (fun h => outY (List.mem_toFinset.mpr h)) missing
      change addWord (addWord w v) v ∈ t.2
      simpa only [PeriodQuotient.add_twice (wl.trans vlen.symm)] using hw
    have count := Finset.card_sdiff_add_card_eq_card (words_in_cube good)
    change (U \ filled).card + t.2.toFinset.card = (enumList t.1.length).toFinset.card at count
    rw [List.toFinset_card_of_nodup good.1,List.toFinset_card_of_nodup (enum_nodup _),length_enumList] at count
    change (U \ filled).card + t.2.length = 2^t.1.length at count
    by_cases full : t.2.length = 2^t.1.length
    · exact ⟨[⟨[],true⟩],by simp [complement,empty,full]⟩
    · have one : t.2.length + 1 = 2^t.1.length := by omega
      exact ⟨TwoKernels.pinned t.1 (recover t),by simp [complement,empty,full,one]⟩

#print axioms complement_available
#print axioms recover_unique
#print axioms complement_exact
end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement
