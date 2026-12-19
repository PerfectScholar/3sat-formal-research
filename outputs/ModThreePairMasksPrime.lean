import ModThreePairMasksRelativeSweepSolve
import Mathlib.Data.List.Sigma

/-! Compile an affine mask by listing its forbidden Boolean words. Every
active coefficient is nonzero, so deleting any one literal from a resulting
clause loses information. Enumeration is fuelled by the fixed cap four. -/
namespace CanonicalResidual.ModThreeDense.PairMasks.Prime

open Cslib.Logic.PL
open CoordinateMasks (active)
open Bucket (reading score deny found_reading)

set_option maxHeartbeats 2100000
set_option maxRecDepth 17400

def fullWords : Nat → List Nat → CNF Nat
  | 0,_ => [[]]
  | _+1,[] => [[]]
  | k+1,i::is =>
    let rest := fullWords k is
    (rest.map (fun w => (i,false)::w)) ++ rest.map (fun w => (i,true)::w)

def support (r : Row) : List Nat := (active r.coeffs 0).map Prod.snd

def localCNF (r : Row) : CNF Nat :=
  ((fullWords 4 (support r)).filter (fun w => score r w == 2)).map deny

def bounded (r : Row) : Bool := Decidable.decide ((support r).length ≤ 4)

def compile (rows : System) : Option (CNF Nat) :=
  if rows.all bounded then some (rows.flatMap localCNF) else none

theorem full_count (fuel : Nat) (ns : List Nat) : (fullWords fuel ns).length ≤ 2^fuel := by
  induction fuel generalizing ns with
  | zero => simp [fullWords]
  | succ k ih =>
    cases ns with
    | nil =>
      change 0 < (2 : Nat)^(k+1)
      exact Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))
    | cons i is =>
      have count := ih is
      simp only [fullWords,List.length_append,List.length_map,pow_succ]
      omega

private theorem full_keys {fuel : Nat} {ns : List Nat} {w : Clause Nat}
    (cap : ns.length ≤ fuel) (h : w ∈ fullWords fuel ns) : w.map Prod.fst = ns := by
  induction fuel generalizing ns w with
  | zero =>
    have e := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero cap)
    simp [fullWords] at h
    simp [h,e]
  | succ k ih =>
    cases ns with
    | nil => simp [fullWords] at h; simp [h]
    | cons i is =>
      have tail : is.length ≤ k := by simpa using cap
      change w ∈ (fullWords k is).map _ ++ (fullWords k is).map _ at h
      rcases List.mem_append.mp h with left | right
      · obtain ⟨ws,hw,rfl⟩ := List.mem_map.mp left
        simp [ih tail hw]
      · obtain ⟨ws,hw,rfl⟩ := List.mem_map.mp right
        simp [ih tail hw]

private theorem full_entry {fuel : Nat} {ns : List Nat} (cap : ns.length ≤ fuel)
    (a : Nat → Bool) : ns.map (fun i => (i,a i)) ∈ fullWords fuel ns := by
  induction fuel generalizing ns with
  | zero =>
    have e := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero cap)
    simp [fullWords,e]
  | succ k ih =>
    cases ns with
    | nil => simp [fullWords]
    | cons i is =>
      have tail : is.length ≤ k := by simpa using cap
      cases h : a i
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨_,ih tail,by simp [h]⟩)
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih tail,by simp [h]⟩)

theorem support_nodup (r : Row) : (support r).Nodup :=
  ((List.filter_sublist : (active r.coeffs 0).Sublist r.coeffs.zipIdx).map Prod.snd).nodup
    (List.nodup_zipIdx_map_snd r.coeffs)

private theorem reading_matches {w : Clause Nat} (distinct : (w.map Prod.fst).Nodup) :
    Bucket.Matches w (reading w) := by
  induction w with
  | nil => simp [Bucket.Matches]
  | cons p ps ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp distinct
    intro l hl
    rcases List.mem_cons.mp hl with rfl | used
    · simp [reading]
    · have different : p.1 ≠ l.1 := fun eq => fresh (eq.symm ▸ List.mem_map_of_mem used)
      simpa [reading,List.find?_cons,different] using ih tail l used

private theorem score_equiv {r : Row} {n : Nat} (width : r.coeffs.length = n)
    {w : Clause Nat} (keys : w.map Prod.fst = support r) {a : Nat → Bool} (ha : Bucket.Matches w a) :
    score r w = value r (seed n a) := by
  rw [CoordinateMasks.value_active]
  unfold score
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  rw [bit_at _ (active_lt width hp),found_reading ha (by rw [keys]; exact List.mem_map_of_mem hp)]

private theorem local_origin {r : Row} {c : Clause Nat} (hc : c ∈ localCNF r) :
    ∃ w ∈ fullWords 4 (support r),score r w = 2 ∧ c = deny w := by
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hc
  exact ⟨w,(List.mem_filter.mp hw).1,beq_iff_eq.mp (List.mem_filter.mp hw).2,rfl⟩

theorem local_exact {r : Row} {n : Nat} (size : r.coeffs.length = n) (cap : (support r).length ≤ 4)
    (a : Nat → Bool) : (localCNF r).eval a = true ↔ value r (seed n a) ≠ 2 := by
  let w := (support r).map (fun i => (i,a i))
  have origin : w ∈ fullWords 4 (support r) := full_entry cap a
  have keys := full_keys cap origin
  have agrees : Bucket.Matches w a := by
    intro l hl
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hl
    rfl
  have equiv := score_equiv size keys agrees
  constructor
  · intro model denied
    have blocked : w ∈ (fullWords 4 (support r)).filter (fun w => score r w == 2) :=
      List.mem_filter.mpr ⟨origin,beq_iff_eq.mpr (equiv.trans denied)⟩
    have hc : deny w ∈ localCNF r := List.mem_map_of_mem blocked
    exact (Bucket.deny_exact w a).mp ((CNF.eval_eq_true_iff ..).mp model _ hc) agrees
  · intro model
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c hc
    obtain ⟨other,used,denied,rfl⟩ := local_origin hc
    apply (Bucket.deny_exact other a).mpr
    intro yes
    exact model ((score_equiv size (full_keys cap used) yes).symm.trans denied)

theorem reads_support (r : Row) {i : Nat} (seen : i ∈ support r) : Peel.reads r i = true := by
  obtain ⟨p,used,rfl⟩ := List.mem_map.mp seen
  obtain ⟨parsed,nonzero⟩ := List.mem_filter.mp used
  have slot := List.mem_zipIdx_iff_getElem?.mp parsed
  have got : r.coeffs.getD p.2 0 = p.1 := by simp [List.getD_eq_getElem?_getD,slot]
  unfold Peel.reads
  rw [got]
  exact nonzero

private theorem same_literal {w : Clause Nat} (nd : (w.map Prod.fst).Nodup)
    {l p : Literal Nat} (hl : l ∈ w) (hp : p ∈ w) (index : l.1 = p.1) : l = p := by
  induction w with
  | nil => contradiction
  | cons h ws ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp hl with rfl | foundL <;> rcases List.mem_cons.mp hp with rfl | foundP
    · rfl
    · exact (fresh (index.symm ▸ List.mem_map_of_mem foundP)).elim
    · exact (fresh (index ▸ List.mem_map_of_mem foundL)).elim
    · exact ih tail foundL foundP

private theorem deny_injective : Function.Injective (fun p : Literal Nat => (p.1,!p.2)) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  obtain ⟨first,last⟩ := Prod.mk.inj h
  have same : a = b := by cases a <;> cases b <;> simp_all
  exact Prod.ext first same

theorem local_erasure {r : Row} {n : Nat} (size : r.coeffs.length = n) (cap : (support r).length ≤ 4)
    {c : Clause Nat} (hc : c ∈ localCNF r) :
    c.Nodup ∧ ∀ l ∈ c,∃ a,(localCNF r).eval a = true ∧ Clause.eval a (c.erase l) = false := by
  obtain ⟨w,used,_,rfl⟩ := local_origin hc
  have keys := full_keys cap used
  have distinct : (w.map Prod.fst).Nodup := keys.symm ▸ support_nodup r
  have nodup : w.Nodup := List.Nodup.of_map Prod.fst distinct
  refine ⟨nodup.map deny_injective,?_⟩
  intro l hl
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hl
  have inSupport : p.1 ∈ support r := by rw [← keys]; exact List.mem_map_of_mem hp
  obtain ⟨b,good⟩ := Peel.private_value size (reading w) p.1 (reads_support r inSupport)
  let new := Peel.patch (reading w) p.1 b
  refine ⟨new,(local_exact size cap new).mpr good,Bool.eq_false_iff.mpr ?_⟩
  intro yes
  have equal : deny (w.erase p) = (deny w).erase (p.1,!p.2) := List.map_erase deny_injective w
  rw [← equal] at yes
  apply (Bucket.deny_exact _ _).mp yes
  intro q hq
  obtain ⟨different,here⟩ := nodup.mem_erase_iff.mp hq
  have apart : q.1 ≠ p.1 := fun eq => different (same_literal distinct here hp eq)
  simpa [new,Peel.patch,apart] using reading_matches distinct q here

theorem local_count (r : Row) : (localCNF r).length ≤ 16 := by
  simp only [localCNF,List.length_map]
  exact (List.length_filter_le ..).trans (full_count 4 _)

theorem compile_exact {n : Nat} {rows : System} (size : Width n rows) {f : CNF Nat}
    (hit : compile rows = some f) (a : Nat → Bool) :
    f.eval a = true ↔ ∀ r ∈ rows,value r (seed n a) ≠ 2 := by
  unfold compile at hit
  split at hit
  · rename_i limit
    obtain rfl := (Option.some.inj hit).symm
    rw [CNF.eval_flatMap_eq_true_iff]
    exact forall₂_congr fun r hr => local_exact (size r hr) (of_decide_eq_true (List.all_eq_true.mp limit r hr)) a
  · simp at hit

end CanonicalResidual.ModThreeDense.PairMasks.Prime
