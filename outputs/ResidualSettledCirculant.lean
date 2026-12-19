import ResidualOrdinarySettledBackdoorNative
import ResidualOrdinaryBalancedBackdoorCapacity
import Mathlib.Data.Nat.ModEq

namespace CanonicalResidual.SettledCutBarriers

open Cslib.Logic.PL
open CanonicalResidual.NAE.LowOccurrence (Formula)

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

def offsets : List Nat := [0,1,3]

theorem cyclic_incidence_linear {n i j p q r s : Nat}
    (width : 6 < n) (hi : i < n) (hj : j < n)
    (hp : p ∈ offsets) (hq : q ∈ offsets) (hr : r ∈ offsets) (hs : s ∈ offsets)
    (distinct : p ≠ q) (left : (i+p)%n = (j+r)%n) (right : (i+q)%n = (j+s)%n) :
    i = j := by
  have first : i+p ≡ j+r [MOD n] := left
  have second : j+s ≡ i+q [MOD n] := right.symm
  have joined := first.add second
  have rel : p+s ≡ r+q [MOD n] := Nat.ModEq.add_left_cancel' (i+j)
    (by simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using joined)
  have limit (a : Nat) (used : a ∈ offsets) : a ≤ 3 := by
    simp only [offsets,List.mem_cons,List.not_mem_nil,or_false] at used
    omega
  have a : p+s < n := by have _ := limit p hp; have _ := limit s hs; omega
  have b : r+q < n := by have _ := limit r hr; have _ := limit q hq; omega
  have numeral : p+s = r+q := by
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b] using rel
  have same : p = r := by
    simp only [offsets,List.mem_cons,List.not_mem_nil,or_false] at hp hq hr hs
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
      rcases hr with rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl <;> omega
  subst r
  have index := Nat.ModEq.add_right_cancel' p first
  simpa only [Nat.ModEq,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using index


def span (n i : Nat) : List Nat := offsets.map (fun d => (i+d)%n)

def trim (n : Nat) (pins : List Nat) (i : Nat) : List Nat :=
  (span n i).filter (fun v => !pins.contains v)

def keeps (n : Nat) (pins : List Nat) (i : Nat) : Bool :=
  (span n i).all (fun v => !pins.contains v)

def signed (b : Bool) (xs : List Nat) : Clause Nat := xs.map (·,b)

def cofactor (n : Nat) (pins : List Nat) : Formula :=
  ((List.range n).map (fun i => signed true (trim n pins i))) ++
  (((List.range n).filter (keeps n pins)).map (fun i => signed false (span n i)))

def circulant (n : Nat) : Formula := cofactor n []

theorem offset_cases {d : Nat} (used : d ∈ offsets) : d = 0 ∨ d = 1 ∨ d = 3 := by
  simpa [offsets] using used

theorem offset_le {d : Nat} (used : d ∈ offsets) : d ≤ 3 := by
  rcases offset_cases used with rfl | rfl | rfl <;> decide

theorem offsets_length : offsets.length = 3 := rfl

theorem offsets_nodup : offsets.Nodup := by decide

theorem mem_span {n i v : Nat} : v ∈ span n i ↔ ∃ d ∈ offsets,(i+d)%n = v := List.mem_map

theorem span_bound {n i v : Nat} (pos : 0 < n) (used : v ∈ span n i) : v < n := by
  obtain ⟨d,_,rfl⟩ := mem_span.mp used
  exact Nat.mod_lt _ pos

theorem span_seed {n i : Nat} (live : i < n) : i ∈ span n i := by
  exact mem_span.mpr ⟨0,by decide,by simp [Nat.mod_eq_of_lt live]⟩

theorem span_nodup {n i : Nat} (wide : 3 < n) : (span n i).Nodup := by
  apply offsets_nodup.map_on
  intro a ha b hb same
  have cancel : a ≡ b [MOD n] := Nat.ModEq.add_left_cancel' i same
  simpa only [Nat.ModEq,Nat.mod_eq_of_lt ((offset_le ha).trans_lt wide),
    Nat.mod_eq_of_lt ((offset_le hb).trans_lt wide)] using cancel

theorem spans_linear {n i j u v : Nat} (wide : 6 < n) (hi : i < n) (hj : j < n)
    (apart : u ≠ v) (ui : u ∈ span n i) (uj : u ∈ span n j)
    (vi : v ∈ span n i) (vj : v ∈ span n j) : i = j := by
  obtain ⟨p,hp,pe⟩ := mem_span.mp ui
  obtain ⟨q,hq,qe⟩ := mem_span.mp vi
  obtain ⟨r,hr,re⟩ := mem_span.mp uj
  obtain ⟨s,hs,se⟩ := mem_span.mp vj
  exact cyclic_incidence_linear wide hi hj hp hq hr hs
    (fun eq => apart (pe.symm.trans (eq ▸ qe))) (pe.trans re.symm) (qe.trans se.symm)

theorem mem_trim {n i v : Nat} {pins : List Nat} :
    v ∈ trim n pins i ↔ v ∈ span n i ∧ v ∉ pins := by simp [trim]

theorem keeps_iff {n i : Nat} {pins : List Nat} :
    keeps n pins i = true ↔ ∀ v ∈ span n i,v ∉ pins := by simp [keeps]

theorem mem_signed {xs : List Nat} {b s : Bool} {v : Nat} :
    (v,s) ∈ signed b xs ↔ v ∈ xs ∧ s = b := by
  simp [signed,Prod.mk.injEq,eq_comm]

theorem positive_row {n i : Nat} {pins : List Nat} (live : i < n) :
    signed true (trim n pins i) ∈ cofactor n pins :=
  List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.mpr live))

theorem negative_row {n i : Nat} {pins : List Nat} (live : i < n) (survives : keeps n pins i = true) :
    signed false (span n i) ∈ cofactor n pins :=
  List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_range.mpr live,survives⟩))

theorem cofactor_rows {n : Nat} {pins : List Nat} {r : Clause Nat} (used : r ∈ cofactor n pins) :
    (∃ i < n, r = signed true (trim n pins i)) ∨
      ∃ i < n, keeps n pins i = true ∧ r = signed false (span n i) := by
  rcases List.mem_append.mp used with pos | neg
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp pos
    exact .inl ⟨i,List.mem_range.mp hi,rfl⟩
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp neg
    exact .inr ⟨i,List.mem_range.mp (List.mem_filter.mp hi).1,(List.mem_filter.mp hi).2,rfl⟩

theorem cofactor_vars {n v : Nat} {pins : List Nat} :
    v ∈ (cofactor n pins).distinctVars ↔ v < n ∧ v ∉ pins := by
  rw [CNF.mem_distinctVars,CNF.mem_vars]
  constructor
  · rintro ⟨r,hr,b,hl⟩
    rcases cofactor_rows hr with ⟨i,hi,rfl⟩ | ⟨i,hi,keep,rfl⟩
    · have seen := mem_trim.mp ((mem_signed.mp hl).1)
      exact ⟨span_bound (by omega) seen.1,seen.2⟩
    · have seen := (mem_signed.mp hl).1
      exact ⟨span_bound (by omega) seen,keeps_iff.mp keep _ seen⟩
  · rintro ⟨live,free⟩
    exact ⟨_,positive_row live,true,mem_signed.mpr ⟨mem_trim.mpr ⟨span_seed live,free⟩,rfl⟩⟩

theorem cofactor_natural_count (n : Nat) (pins : List Nat) :
    ((cofactor n pins).distinctVars.toFinset).card =
      ((Finset.range n).filter (fun v => v ∉ pins)).card := by
  congr 1
  ext v
  simp [cofactor_vars]

theorem cofactor_count (n : Nat) (pins : List Nat) :
    (cofactor n pins).distinctVars.length ≥ n-pins.length := by
  rw [← List.toFinset_card_of_nodup (CNF.nodup_distinctVars _),cofactor_natural_count]
  have eq : ((Finset.range n).filter (fun v => v ∉ pins)) = Finset.range n \ pins.toFinset := by
    ext v; simp
  rw [eq]
  have cap := Finset.card_sdiff_add_card_inter (Finset.range n) pins.toFinset
  have small := Finset.card_le_card (Finset.inter_subset_right (s₁ := Finset.range n) (s₂ := pins.toFinset))
  rw [Finset.card_range] at cap
  have bound := List.toFinset_card_le pins
  omega

theorem root_count (n : Nat) : (circulant n).distinctVars.length = n := by
  rw [circulant,← List.toFinset_card_of_nodup (CNF.nodup_distinctVars _),cofactor_natural_count]
  simp

theorem root_sat {n : Nat} (parity : n % 2 = 0) : (circulant n).Satisfiable := by
  let a (v : Nat) := (v % 2 == 0)
  refine ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  have next (i : Nat) (hi : i < n) : i % 2 ≠ ((i+1)%n) % 2 := by
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero parity)]
    omega
  intro r used
  rcases cofactor_rows used with ⟨i,hi,rfl⟩ | ⟨i,hi,_,rfl⟩
  · have occurs (v : Nat) (seen : v ∈ span n i) : (v,true) ∈ signed true (trim n [] i) :=
      mem_signed.mpr ⟨mem_trim.mpr ⟨seen,by simp⟩,rfl⟩
    apply (Clause.eval_eq_true_iff ..).mpr
    by_cases h : i%2 = 0
    · exact ⟨_,occurs i (span_seed hi),by simp [a,h]⟩
    · have bit : ((i+1)%n)%2 = 0 := by have ne := next i hi; omega
      exact ⟨_,occurs _ (mem_span.mpr ⟨1,by decide,rfl⟩),by simp [a,bit]⟩
  · apply (Clause.eval_eq_true_iff ..).mpr
    by_cases h : i%2 = 0
    · have bit : ((i+1)%n)%2 ≠ 0 := fun z => next i hi (h.trans z.symm)
      exact ⟨_,mem_signed.mpr ⟨mem_span.mpr ⟨1,by decide,rfl⟩,rfl⟩,by simp [a,bit]⟩
    · exact ⟨_,mem_signed.mpr ⟨span_seed hi,rfl⟩,by simp [a,h]⟩

#print axioms spans_linear
#print axioms cofactor_vars
#print axioms cofactor_count
#print axioms root_count
#print axioms root_sat

end CanonicalResidual.SettledCutBarriers
