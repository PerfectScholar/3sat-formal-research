import ResidualFourLiteralCollapse

/-! Reuse signed erasure marks to shorten clauses in place before testing pivots. -/
namespace CanonicalResidual.CompanionCollapse

open Cslib.Logic.PL
open FourLiteralReturn (Mark rowMarks flipMark)
open BoundedInputResolution (without opposite)

set_option maxHeartbeats 740000
set_option maxRecDepth 20000

def marks (f : CNF Nat) : List Mark := f.flatMap rowMarks

def partner (ms : List Mark) (r : Clause Nat) (l : Literal Nat) : Bool :=
  ms.contains (flipMark (without l r,l))

def shorten (ms : List Mark) (r : Clause Nat) : Clause Nat :=
  (r.find? (partner ms r)).elim r (fun l => without l r)

def collapse (f : CNF Nat) : CNF Nat :=
  let g := FourLiteralCollapse.normal f
  (g.map (shorten (marks g))).dedup

private theorem source_of_mark {f : CNF Nat} {l : Literal Nat} {d : Clause Nat} (known : (d,l) ∈ marks f) :
    ∃ r ∈ f, l ∈ r ∧ without l r = d := by
  obtain ⟨r,hr,receipt⟩ := List.mem_flatMap.mp known
  obtain ⟨k,used,equal⟩ := List.mem_map.mp receipt
  obtain ⟨same,rfl⟩ := Prod.mk.injEq .. |>.mp equal
  exact ⟨r,hr,used,same⟩

private theorem erase_false {r : Clause Nat} {l : Literal Nat} {a : Nat → Bool}
    (off : a l.1 ≠ l.2) (on : r.eval a = true) : (without l r).eval a = true := by
  obtain ⟨k,used,yes⟩ := (Clause.eval_eq_true_iff ..).mp on
  have other : k ≠ l := by rintro rfl; exact off yes
  exact (Clause.eval_eq_true_iff ..).mpr ⟨k,List.mem_filter.mpr ⟨used,bne_iff_ne.mpr other⟩,yes⟩

theorem partner_sound {f : CNF Nat} {r : Clause Nat} {l : Literal Nat} {a : Nat → Bool}
    (used : r ∈ f) (hit : partner (marks f) r l = true) (model : f.eval a = true) :
    (without l r).eval a = true := by
  obtain ⟨s,hs,_,same⟩ := source_of_mark (List.contains_iff_mem.mp hit)
  by_cases off : a l.1 = l.2
  · change without (opposite l) s = without l r at same
    rw [← same]
    apply erase_false _ ((CNF.eval_eq_true_iff ..).mp model s hs)
    rcases l with ⟨v,b⟩
    cases b <;> simp [opposite,off]
  · exact erase_false off ((CNF.eval_eq_true_iff ..).mp model r used)

theorem shorten_subset (ms : List Mark) (r : Clause Nat) : shorten ms r ⊆ r := by
  intro l used
  cases result : r.find? (partner ms r) with
  | none => simpa [shorten,result] using used
  | some pivot => exact (List.mem_filter.mp (by simpa [shorten,result] using used : l ∈ without pivot r)).1

theorem shorten_sound {f : CNF Nat} {r : Clause Nat} {a : Nat → Bool}
    (used : r ∈ f) (model : f.eval a = true) : (shorten (marks f) r).eval a = true := by
  cases selection : r.find? (partner (marks f) r) with
  | none => simpa [shorten,selection] using (CNF.eval_eq_true_iff ..).mp model r used
  | some l => simpa [shorten,selection] using partner_sound used (List.find?_some selection) model

theorem collapse_exact (f : CNF Nat) (a : Nat → Bool) : (collapse f).eval a = true ↔ f.eval a = true := by
  rw [← FourLiteralCollapse.normal_exact f a]
  let g := FourLiteralCollapse.normal f
  change CNF.eval a (g.map (shorten (marks g))).dedup = true ↔ g.eval a = true
  simp only [CNF.eval_eq_true_iff,List.mem_dedup,List.forall_mem_map]
  constructor
  · intro all r used
    obtain ⟨l,seen,yes⟩ := (Clause.eval_eq_true_iff ..).mp (all r used)
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,shorten_subset _ _ seen,yes⟩
  · intro all r used
    exact shorten_sound used ((CNF.eval_eq_true_iff ..).mpr all)

theorem collapse_sat (f : CNF Nat) : (collapse f).Satisfiable ↔ f.Satisfiable :=
  ⟨fun ⟨a,h⟩ => ⟨a,(collapse_exact f a).mp h⟩,fun ⟨a,h⟩ => ⟨a,(collapse_exact f a).mpr h⟩⟩

theorem collapse_length (f : CNF Nat) : (collapse f).length ≤ f.length := by
  unfold collapse
  exact ((List.dedup_sublist _).length_le).trans (by simp [FourLiteralCollapse.normal])

end CanonicalResidual.CompanionCollapse
