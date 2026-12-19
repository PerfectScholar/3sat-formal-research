import ResidualSilentPivot
import ResidualAffineCertificate

/-! Eliminate a name without adding rows when each surviving resolvent is subsumed. -/
namespace CanonicalResidual.CoveredPivot

open Cslib.Logic.PL Finset
open SignedPropagationSubstitution (tautology)
open SilentPivot (fragments fragments_mem eraseName taut_iff)

set_option maxHeartbeats 690000

def coveredPair (f : CNF Nat) (r : Clause Nat) : Bool := tautology r || AffineCertificate.covers f r

def safe (f : CNF Nat) (v : Nat) : Bool :=
  let pos := fragments f v true
  let neg := fragments f v false
  pos.all fun r => neg.all fun s => coveredPair f (r ++ s)

def Covered (f : Key) (v : Nat) : Prop := ∀ r ∈ resolvents f v, ∃ c ∈ untouched f v,c ⊆ r

private theorem covers_iff {f : CNF Nat} {r : Clause Nat} : AffineCertificate.covers f r = true ↔ ∃ c ∈ f,c ⊆ r := by
  simp [AffineCertificate.covers,List.any_eq_true,List.all_eq_true,List.subset_def]

theorem pair_exact {f : CNF Nat} {r : Clause Nat} : coveredPair f r = true ↔
    Tautological r.toFinset ∨ ∃ c ∈ f,c ⊆ r := by
  rw [coveredPair,Bool.or_eq_true,covers_iff,taut_iff]

theorem fragments_avoid {f : CNF Nat} {v : Nat} {b : Bool} {r : Clause Nat}
    (hr : r ∈ fragments f v b) {l : Literal Nat} (used : l ∈ r) : l.1 ≠ v := by
  obtain ⟨_,_,_,_,rfl⟩ := fragments_mem.mp hr
  simpa using (List.mem_filter.mp used).2

private theorem taut_upward {p q : Row} (sub : p ⊆ q) (taut : Tautological p) : Tautological q := by
  obtain ⟨l,yes,no⟩ := taut
  exact ⟨l,sub yes,sub no⟩

theorem safe_iff (f : CNF Nat) (v : Nat) : safe f v = true ↔ Covered (encode f) v := by
  simp only [safe,List.all_eq_true,pair_exact]
  constructor
  · intro tests r hr
    obtain ⟨⟨p,hp,q,hq,rfl⟩,plain⟩ := mem_resolvents.mp hr
    obtain ⟨l,hl,rfl⟩ := SilentPivot.mem_encoded_side.mp hp
    obtain ⟨r,hRight,rfl⟩ := SilentPivot.mem_encoded_side.mp hq
    have noTaut : ¬ Tautological (l ++ r).toFinset := by simpa only [List.toFinset_append] using plain
    obtain ⟨c,hc,sub⟩ := (tests l hl r hRight).resolve_left noTaut
    have small : c.toFinset ⊆ (l ++ r).toFinset := fun _ hu => List.mem_toFinset.mpr (sub (List.mem_toFinset.mp hu))
    have cPlain : tautology c = false := Bool.eq_false_of_not_eq_true (fun h => noTaut (taut_upward small ((taut_iff c).mp h)))
    have away (s : Bool) : (v,s) ∉ c.toFinset := by
      intro has
      rcases List.mem_append.mp (sub (List.mem_toFinset.mp has)) with first | second
      · exact fragments_avoid hl first rfl
      · exact fragments_avoid hRight second rfl
    refine ⟨c.toFinset,Finset.mem_filter.mpr ⟨SilentPivot.mem_encoded_row.mpr ⟨c,hc,cPlain,rfl⟩,away true,away false⟩,?_⟩
    simpa only [List.toFinset_append] using small
  · intro ready l hl r hr
    by_cases taut : Tautological (l ++ r).toFinset
    · exact .inl taut
    · have plain : ¬ Tautological (l.toFinset ∪ r.toFinset) := by simpa only [← List.toFinset_append] using taut
      have hit : l.toFinset ∪ r.toFinset ∈ resolvents (encode f) v :=
        mem_resolvents.mpr ⟨⟨_,SilentPivot.mem_encoded_side.mpr ⟨l,hl,rfl⟩,
          _,SilentPivot.mem_encoded_side.mpr ⟨r,hr,rfl⟩,rfl⟩,plain⟩
      obtain ⟨c,hc,sub⟩ := ready _ hit
      obtain ⟨old,used,_,rfl⟩ := SilentPivot.mem_encoded_row.mp (Finset.mem_filter.mp hc).1
      exact .inr ⟨old,used,fun x hx => List.mem_toFinset.mp (by rw [List.toFinset_append]; exact sub (List.mem_toFinset.mpr hx))⟩

theorem holds_covered_project {f : Key} {v : Nat} (ready : Covered f v) (a : Nat → Bool) :
    Holds a (untouched f v) ↔ Holds a (project f v) := by
  constructor
  · intro h r hr
    rcases Finset.mem_union.mp hr with retained | new
    · exact h r retained
    · obtain ⟨c,hc,sub⟩ := ready r new
      obtain ⟨l,used,satisfied⟩ := h c hc
      exact ⟨l,sub used,satisfied⟩
  · intro h r hr
    exact h r (Finset.mem_union_left _ hr)

theorem erase_single_exact {f : CNF Nat} {v : Nat} (ready : safe f v = true) (a : Nat → Bool) :
    (UniformAutarky.erase [v] f).eval a = true ↔ ∃ b : Bool,f.eval (LocalWitnessRepair.overwrite a v b) = true := by
  rw [← holds_encode,SilentPivot.erase_single_encode_eq,holds_covered_project ((safe_iff f v).mp ready),holds_project]
  exact exists_congr (fun b => holds_encode f (LocalWitnessRepair.overwrite a v b))

theorem silent_safe {f : CNF Nat} {v : Nat} (h : SilentPivot.safe f v = true) : safe f v = true := by
  have no := (SilentPivot.safe_iff f v).mp h
  apply (safe_iff f v).mpr
  intro r hr
  rw [no] at hr
  exact (Finset.notMem_empty _ hr).elim

private theorem keep_fragment {f : CNF Nat} {ds : List Nat} {v : Nat} {b : Bool} {r : Clause Nat}
    (hr : r ∈ fragments (UniformAutarky.erase ds f) v b) :
    r ∈ fragments f v b ∧ ∀ l ∈ r,l.1 ∉ ds.toFinset := by
  obtain ⟨c,hc,side,plain,rfl⟩ := fragments_mem.mp hr
  obtain ⟨used,clean⟩ := UniformAutarky.mem_erase.mp hc
  exact ⟨fragments_mem.mpr ⟨c,used,side,plain,rfl⟩,fun l hl => clean l (List.mem_filter.mp hl).1⟩

theorem safe_after_erasing (ds : List Nat) {f : CNF Nat} {v : Nat} (h : safe f v = true) :
    safe (UniformAutarky.erase ds f) v = true := by
  simp only [safe,List.all_eq_true,pair_exact] at h ⊢
  intro l hl r hr
  obtain ⟨oldL,cleanL⟩ := keep_fragment hl
  obtain ⟨oldR,cleanR⟩ := keep_fragment hr
  rcases h l oldL r oldR with taut | ⟨c,used,sub⟩
  · exact .inl taut
  · refine .inr ⟨c,UniformAutarky.mem_erase.mpr ⟨used,?_⟩,sub⟩
    intro q hq
    rcases List.mem_append.mp (sub hq) with left | right
    · exact cleanL q left
    · exact cleanR q right

end CanonicalResidual.CoveredPivot
