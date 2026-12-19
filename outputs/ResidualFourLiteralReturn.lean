import ResidualThreeLiteralClosure

/-! Share the surviving signed literals before resolving two first-round quartic clauses. -/
namespace CanonicalResidual.FourLiteralReturn

open Cslib.Logic.PL Cslib.Complexity
open ThreeLiteralClosure (Lit Clause alphabet ordered)
open BoundedInputResolution (learn opposite without)

abbrev Mark := Clause × Lit

def quartic (f : CNF Nat) : CNF Nat :=
  let letters := alphabet f
  ((learn f 1).map (ordered letters)).filter (fun r => r.length == 4)

def rowMarks (r : Clause) : List Mark := r.map fun p => (without p r,p)

def marks (f : CNF Nat) : List Mark := ((quartic f).flatMap rowMarks).dedup

def flipMark (p : Mark) : Mark := (p.1,opposite p.2)

def read (pool : List Mark) : CNF Nat :=
  ((pool.filter fun p => !p.2.2 && pool.contains (flipMark p)).map Prod.fst).dedup

def recover (f : CNF Nat) : CNF Nat := read (marks f)

def enrich (f : CNF Nat) : CNF Nat := f ++ recover f

theorem mem_quartic {f : CNF Nat} {r : Clause} :
    r ∈ quartic f ↔ r.length = 4 ∧ ∃ c ∈ learn f 1, ordered (alphabet f) c = r := by
  simp [quartic,and_comm]

private theorem first_scope {f : CNF Nat} {r : Clause} (used : r ∈ learn f 1) :
    r ⊆ alphabet f := by
  rcases List.mem_append.mp used with old | derived
  · exact ThreeLiteralClosure.alphabet_contains old
  obtain ⟨s,hs,rows⟩ := List.mem_flatMap.mp derived
  obtain ⟨t,ht,other⟩ := List.mem_flatMap.mp rows
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp other
  intro lit listed
  rcases List.mem_append.mp listed with left | right
  · exact ThreeLiteralClosure.alphabet_contains hs (List.mem_filter.mp left).1
  · exact ThreeLiteralClosure.alphabet_contains ht (List.mem_filter.mp right).1

theorem quartic_sound {f : CNF Nat} {r : Clause} (used : r ∈ quartic f) {a : Nat → Bool}
    (model : f.eval a = true) : r.eval a = true := by
  obtain ⟨_,c,hc,rfl⟩ := mem_quartic.mp used
  exact (ThreeLiteralClosure.ordered_eval (first_scope hc) a).mpr
    ((CNF.eval_eq_true_iff ..).mp ((BoundedInputResolution.learn_eval f 1 a).mpr model) c hc)

theorem mem_marks {f : CNF Nat} {d : Clause} {p : Lit} :
    (d,p) ∈ marks f ↔ ∃ r ∈ quartic f, p ∈ r ∧ without p r = d := by
  simp only [marks,List.mem_dedup,List.mem_flatMap,rowMarks,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨r,used,q,hq,same,rfl⟩
    exact ⟨r,used,hq,same⟩
  · rintro ⟨r,used,hp,same⟩
    exact ⟨r,used,p,hp,same,rfl⟩

theorem marks_count (f : CNF Nat) : (marks f).length ≤ 4 * (quartic f).length := by
  have count (cs : CNF Nat) (width : ∀ r ∈ cs,r.length = 4) :
      (cs.flatMap rowMarks).length = 4 * cs.length := by
    induction cs with
    | nil => simp
    | cons r rs ih =>
      have one := width r List.mem_cons_self
      have rest := ih (fun s used => width s (List.mem_cons_of_mem _ used))
      simp only [List.flatMap_cons,List.length_append,rowMarks,List.length_map,List.length_cons] at rest ⊢
      omega
  have kept := (List.dedup_sublist ((quartic f).flatMap rowMarks)).length_le
  rw [count _ (fun _ used => (mem_quartic.mp used).1)] at kept
  exact kept

theorem read_iff {pool : List Mark} {d : Clause} :
    d ∈ read pool ↔ ∃ v, (d,(v,false)) ∈ pool ∧ (d,(v,true)) ∈ pool := by
  simp only [read,List.mem_dedup,List.mem_map,List.mem_filter,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨r,v,s⟩,⟨used,sign,other⟩,rfl⟩
    cases s
    · exact ⟨v,used,List.contains_iff_mem.mp other⟩
    · contradiction
  · rintro ⟨v,negative,positive⟩
    exact ⟨(d,(v,false)),⟨negative,rfl,List.contains_iff_mem.mpr positive⟩,rfl⟩

theorem recover_iff {f : CNF Nat} {d : Clause} : d ∈ recover f ↔
    ∃ (v : Nat) (r s : Clause), r ∈ quartic f ∧ s ∈ quartic f ∧
      (v,false) ∈ r ∧ (v,true) ∈ s ∧ without (v,false) r = d ∧ without (v,true) s = d := by
  constructor
  · intro h
    obtain ⟨v,low,high⟩ := read_iff.mp h
    obtain ⟨r,hr,used,erased⟩ := mem_marks.mp low
    obtain ⟨s,hs,also,other⟩ := mem_marks.mp high
    exact ⟨v,r,s,hr,hs,used,also,erased,other⟩
  · rintro ⟨v,r,s,hr,hs,used,also,erased,other⟩
    exact read_iff.mpr ⟨v,mem_marks.mpr ⟨r,hr,used,erased⟩,mem_marks.mpr ⟨s,hs,also,other⟩⟩

private theorem erase_sound {p : Lit} {r : Clause} {a : Nat → Bool}
    (falsePivot : p.eval a = false) (model : r.eval a = true) : (without p r).eval a = true := by
  obtain ⟨q,used,satisfies⟩ := (Clause.eval_eq_true_iff ..).mp model
  have other : q ≠ p := by
    rintro rfl
    have yes : q.eval a = true := by simp [Literal.eval,satisfies]
    exact Bool.false_ne_true (falsePivot.symm.trans yes)
  exact (Clause.eval_eq_true_iff ..).mpr ⟨q,List.mem_filter.mpr ⟨used,bne_iff_ne.mpr other⟩,satisfies⟩

theorem recover_sound {f : CNF Nat} {d : Clause} (used : d ∈ recover f) {a : Nat → Bool}
    (model : f.eval a = true) : d.eval a = true := by
  obtain ⟨v,r,s,hr,hs,_,_,lr,ls⟩ := recover_iff.mp used
  cases av : a v
  · rw [← ls]
    exact erase_sound (by simp [Literal.eval,av]) (quartic_sound hs model)
  · rw [← lr]
    exact erase_sound (by simp [Literal.eval,av]) (quartic_sound hr model)

theorem recover_width {f : CNF Nat} {d : Clause} (used : d ∈ recover f) : d.length ≤ 3 := by
  obtain ⟨v,r,_,hr,_,hp,_,same,_⟩ := recover_iff.mp used
  rw [← same]
  have small : (without (v,false) r).length < r.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨(v,false),hp,by simp⟩
  rw [(mem_quartic.mp hr).1] at small
  omega

theorem enrich_exact (f : CNF Nat) (a : Nat → Bool) : (enrich f).eval a = true ↔ f.eval a = true := by
  rw [enrich,CNF.eval_append,Bool.and_eq_true]
  exact ⟨And.left,fun yes => ⟨yes,(CNF.eval_eq_true_iff ..).mpr fun _ used => recover_sound used yes⟩⟩

end CanonicalResidual.FourLiteralReturn
