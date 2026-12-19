import ResidualIncidencePhaseIdentificationDirectedReachabilityNative
import ResidualSharedBinaryProbeClosureNative
import ResidualSplitPathSubsumptionNative

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows

open Cslib.Logic.PL Cslib.Complexity
open SignedPropagationSubstitution (signedValue)
namespace Canonical
export CanonicalResidual.SemanticSupport.SplitPath.Subsumption
  (canonical mem_canonical canonical_perm_dedup canonical_poly)
end Canonical

set_option maxRecDepth 19500
set_option maxHeartbeats 2100000

abbrev Job := Literal Nat × Clause'

def tail (r : Clause') (y : Nat) : Clause' :=
  Canonical.canonical (r.filter fun l => l.1 != y)

def inRow (r : Clause') : List Job :=
  (r.filter fun l => !r.contains l.negate).map fun l => (l,tail r l.1)

def jobs (f : Rows) : List Job := f.flatMap inRow

theorem tail_mem {r : Clause'} {y : Nat} {l : Literal Nat} : l ∈ tail r y ↔ l ∈ r ∧ l.1 ≠ y := by
  simp [tail,Canonical.mem_canonical]

theorem jobs_mem {f : Rows} {j : Job} : j ∈ jobs f ↔
    ∃ r ∈ f,j.1 ∈ r ∧ j.1.negate ∉ r ∧ j.2 = tail r j.1.1 := by
  constructor
  · intro used
    obtain ⟨r,hr,part⟩ := List.mem_flatMap.mp used
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp part
    have both : l ∈ r ∧ l.negate ∉ r := by simpa using List.mem_filter.mp hl
    exact ⟨r,hr,both.1,both.2,rfl⟩
  · rintro ⟨r,hr,present,without,shape⟩
    apply List.mem_flatMap.mpr
    exact ⟨r,hr,List.mem_map.mpr ⟨j.1,List.mem_filter.mpr ⟨present,by simp [without]⟩,
      Prod.ext rfl shape.symm⟩⟩

theorem row_after_update (r : Clause') (a : Nat → Bool) (y : Nat) (b : Bool) :
    r.eval (Function.update a y b) = true ↔ (tail r y).eval a = true ∨ (y,b) ∈ r := by
  constructor
  · intro model
    obtain ⟨⟨v,s⟩,used,bit⟩ := (Clause.eval_eq_true_iff ..).mp model
    by_cases same : v = y
    · subst v
      right
      have : b = s := by simpa using bit
      rwa [this]
    · left
      have : a v = s := by simpa [Function.update_of_ne same] using bit
      exact (Clause.eval_eq_true_iff ..).mpr ⟨(v,s),tail_mem.mpr ⟨used,same⟩,this⟩
  · rintro (kept | here)
    · obtain ⟨l,used,bit⟩ := (Clause.eval_eq_true_iff ..).mp kept
      obtain ⟨hr,away⟩ := tail_mem.mp used
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hr,(Function.update_of_ne away b a).trans bit⟩
    · exact (Clause.eval_eq_true_iff ..).mpr ⟨(y,b),here,by simp⟩

def Required (f : Rows) (e : Rule) (j : Job) : Prop :=
  ∀ a, f.eval a = true → j.2.eval a = false → signedValue (a e.1) e.2.2 = j.1.2

theorem update_exact (f : Rows) (y : Nat) (value : (Nat → Bool) → Bool) :
    (∀ a,f.eval a = true → f.eval (Function.update a y (value a)) = true) ↔
      ∀ j ∈ jobs f,j.1.1 = y →
        ∀ a,f.eval a = true → j.2.eval a = false → value a = j.1.2 := by
  constructor
  · intro safe j inside same a model failed
    obtain ⟨r,hr,used,absent,shape⟩ := jobs_mem.mp inside
    obtain ⟨⟨z,sign⟩,t⟩ := j
    change z = y at same
    subst z
    change t = tail r y at shape
    subst t
    have rYes := (CNF.eval_eq_true_iff ..).mp (safe a model) r hr
    have cases_ := (row_after_update r a y (value a)).mp rYes
    have forced := cases_.resolve_left (by simp [failed])
    change value a = sign
    cases h : value a <;> cases sign <;> simp_all [Std.Sat.Literal.negate]
  · intro every a model
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    apply (row_after_update r a y (value a)).mpr
    by_cases yes : (tail r y).eval a = true
    · exact .inl yes
    · have old : r.eval (Function.update a y (a y)) = true := by
        simpa only [Function.update_eq_self] using (CNF.eval_eq_true_iff ..).mp model r hr
      have target := ((row_after_update r a y (a y)).mp old).resolve_left yes
      apply Or.inr
      by_cases other : (y,!(a y)) ∈ r
      · by_cases write : value a = a y
        · rwa [write]
        · have opposite : value a = !(a y) := by
            cases hy : a y <;> cases hw : value a <;> simp_all
          rwa [opposite]
      · have key : ((y,a y),tail r y) ∈ jobs f := jobs_mem.mpr
          ⟨r,hr,target,by simpa [Std.Sat.Literal.negate] using other,rfl⟩
        have agree := every _ key rfl a model (Bool.eq_false_of_not_eq_true yes)
        simpa only [agree] using target

theorem safe_exact (f : Rows) (e : Rule) :
    Safe f e ↔ ∀ j ∈ jobs f,j.1.1 = e.2.1 → Required f e j :=
  update_exact f e.2.1 (fun a => signedValue (a e.1) e.2.2)

theorem jobs_are_short {f : Rows} (width : ∀ r ∈ f,r.length ≤ 3) :
    ∀ j ∈ jobs f,j.2.length ≤ 2 := by
  intro j used
  obtain ⟨r,hr,lit,_,shape⟩ := jobs_mem.mp used
  have drop : (r.filter fun l => l.1 != j.1.1).length < r.length :=
    (List.length_filter_lt_length_iff_exists).mpr ⟨j.1,lit,by simp⟩
  have ordered := (Canonical.canonical_perm_dedup
      (r.filter fun l => l.1 != j.1.1)).length_eq
  have dedup := (List.dedup_sublist (r.filter fun l => l.1 != j.1.1)).length_le
  have maxWidth := width r hr
  rw [shape,tail,ordered]
  omega

private theorem inRow_count (r : Clause') : (inRow r).length ≤ r.length := by
  rw [inRow,List.length_map]
  exact List.length_filter_le _ _

theorem jobs_count {f : Rows} (width : ∀ r ∈ f,r.length ≤ 3) : (jobs f).length ≤ 3 * f.length := by
  induction f with
  | nil => simp [jobs]
  | cons r f ih =>
    have head := width r (by simp)
    have tailWidth : ∀ s ∈ f,s.length ≤ 3 := fun s hs => width s (List.mem_cons_of_mem _ hs)
    have old := ih tailWidth
    have new := inRow_count r
    change ((inRow r) ++ jobs f).length ≤ 3 * (f.length + 1)
    rw [List.length_append]
    omega

#print axioms jobs_mem
#print axioms row_after_update
#print axioms update_exact
#print axioms safe_exact
#print axioms jobs_are_short
#print axioms jobs_count

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows
