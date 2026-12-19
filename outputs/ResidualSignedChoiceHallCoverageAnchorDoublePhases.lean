import ResidualSignedChoiceHallCoverageAnchorSeedPairs
import ResidualWidthThreeProjection

/-! Reuse one propagation record for each feasible two-pivot seed position. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases

open Cslib.Logic.PL
open PropagationRepair (opposite)

set_option maxHeartbeats 1500000

abbrev Report := SeedPair × Clause Nat × Bool

def cofactor (p : CNF Nat × SeedPair) : CNF Nat :=
  (p.1.restrict p.2.1.1 (!p.2.1.2)).restrict p.2.2.1 (!p.2.2.2)

def falsified (p : Clause Nat × Clause Nat) : Bool :=
  p.2.all (fun l => p.1.contains (opposite l))

def conflict (p : CNF Nat × Clause Nat) : Bool := p.1.any (fun r => falsified (p.2,r))

def summarize (p : SeedPair × Frame) : Report :=
  let known := collect p.2
  (p.1,known,conflict (p.2.1,known))

def inspect (p : Frame × SeedPair) : Report :=
  summarize (p.2,(cofactor (p.1.1,p.2),p.1.2))

def reports (f : CNF Nat) : List Report :=
  let prepared := (f,vocabulary f)
  (seeds f).map (fun s => inspect (prepared,s))

theorem reports_count (f : CNF Nat) : (reports f).length = (seeds f).length := by
  simp [reports]

theorem reports_count_le (f : CNF Nat) : (reports f).length ≤ 3 * f.length :=
  (reports_count f).trans_le (seeds_count_le f)

def pairClause (s : SeedPair) : Clause Nat := [s.1,s.2]

def learned (f : CNF Nat) : CNF Nat :=
  ((reports f).filter (fun entry => entry.2.2)).map (fun entry => pairClause entry.1)

theorem learned_spec {f : CNF Nat} {r : Clause Nat} :
    r ∈ learned f ↔ ∃ s ∈ seeds f, (inspect ((f,vocabulary f),s)).2.2 = true ∧ r = pairClause s := by
  constructor
  · intro included
    obtain ⟨entry,eligible,rfl⟩ := List.mem_map.mp included
    obtain ⟨filed,flag⟩ := List.mem_filter.mp eligible
    obtain ⟨s,seen,rfl⟩ := List.mem_map.mp filed
    exact ⟨s,seen,flag,rfl⟩
  · rintro ⟨s,seen,flag,rfl⟩
    refine List.mem_map.mpr ⟨inspect ((f,vocabulary f),s),?_,rfl⟩
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨s,seen,rfl⟩,flag⟩

theorem learned_binary {f : CNF Nat} {r : Clause Nat} (known : r ∈ learned f) : r.length = 2 := by
  obtain ⟨_,_,_,rfl⟩ := learned_spec.mp known
  rfl

theorem conflict_refutes {p : Frame} (bad : conflict (p.1,collect p) = true) : ¬ p.1.Satisfiable := by
  rintro ⟨a,model⟩
  obtain ⟨r,used,atRow⟩ := List.any_eq_true.mp bad
  obtain ⟨l,atL,yes⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model r used)
  have no : (opposite l) ∈ collect p :=
    List.contains_iff_mem.mp (List.all_eq_true.mp atRow l atL)
  have opposing := collect_sound model _ no
  change a l.1 = !l.2 at opposing
  rw [yes] at opposing
  cases val : l.2 <;> simp [val] at opposing

private theorem opposite_of_missing {x y : Bool} (different : x ≠ y) : x = !y := by
  cases x <;> cases y <;> simp_all

theorem learned_sound {f : CNF Nat} {r : Clause Nat} (known : r ∈ learned f)
    (a : Nat → Bool) (model : f.eval a = true) : r.eval a = true := by
  obtain ⟨s,_,flag,rfl⟩ := learned_spec.mp known
  by_contra missed
  have first : a s.1.1 = !s.1.2 := opposite_of_missing (fun yes =>
    missed ((Clause.eval_eq_true_iff ..).mpr ⟨s.1,List.mem_cons_self,yes⟩))
  have second : a s.2.1 = !s.2.2 := opposite_of_missing (fun yes =>
    missed ((Clause.eval_eq_true_iff ..).mpr ⟨s.2,List.mem_cons_of_mem _ List.mem_cons_self,yes⟩))
  have pinned : (cofactor (f,s)).eval a = true := by
    rw [cofactor,CNF.eval_restrict_of_eq second,CNF.eval_restrict_of_eq first]
    exact model
  exact (conflict_refutes (p := (cofactor (f,s),vocabulary f)) flag) ⟨a,pinned⟩

private theorem canonical_included {s : SeedPair} {r : Clause Nat} (left : s.1 ∈ r) (right : s.2 ∈ r) :
    pairClause (canonicalSeed s) ⊆ r := by
  have carries (p q : Literal Nat) (atP : p ∈ r) (atQ : q ∈ r) : [p,q] ⊆ r := by
    intro l used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl <;> assumption
  by_cases order : s.1.1 < s.2.1
  · simpa [canonicalSeed,order,pairClause] using carries _ _ left right
  · simpa [canonicalSeed,order,pairClause] using carries _ _ right left

theorem seed_origin {f : CNF Nat} {s : SeedPair} (used : s ∈ seeds f) :
    ∃ r ∈ f, r.length = 3 ∧ pairClause s ⊆ r := by
  obtain ⟨r,seen,formed⟩ := List.mem_flatMap.mp (List.mem_dedup.mp used)
  rcases r with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,tail⟩⟩⟩⟩
  · simp [rowSeeds] at formed
  · simp [rowSeeds] at formed
  · simp [rowSeeds] at formed
  · simp only [rowSeeds,List.mem_cons,List.not_mem_nil,or_false] at formed
    rcases formed with rfl | rfl | rfl
    · exact ⟨[a,b,c],seen,rfl,canonical_included (by simp) (by simp)⟩
    · exact ⟨[a,b,c],seen,rfl,canonical_included (by simp) (by simp)⟩
    · exact ⟨[a,b,c],seen,rfl,canonical_included (by simp) (by simp)⟩
  · simp [rowSeeds] at formed

theorem learned_origin {f : CNF Nat} {l : Clause Nat} (used : l ∈ learned f) :
    ∃ r ∈ f, r.length = 3 ∧ l ⊆ r := by
  obtain ⟨s,issued,_,rfl⟩ := learned_spec.mp used
  exact seed_origin issued

def covered (new : CNF Nat) (r : Clause Nat) : Bool :=
  new.any (fun q => WidthThreeProjection.subsumes (q,r))

theorem covered_iff {new : CNF Nat} {r : Clause Nat} :
    covered new r = true ↔ ∃ q ∈ new, q ⊆ r := by
  simp only [covered,List.any_eq_true,WidthThreeProjection.subsumes_exact]

def merge (p : CNF Nat × CNF Nat) : CNF Nat :=
  p.2 ++ p.1.filter (fun r => !covered p.2 r)

def reduce (f : CNF Nat) : CNF Nat := merge (f,learned f)

theorem reduce_of_no_learning {f : CNF Nat} (none : learned f = []) : reduce f = f := by
  rw [reduce,none]
  simp [merge,covered]

theorem reduce_eval (f : CNF Nat) (a : Nat → Bool) : (reduce f).eval a = f.eval a := by
  apply Bool.eq_iff_iff.mpr
  rw [CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  constructor
  · intro after r old
    cases removed : covered (learned f) r with
    | false => exact after r (List.mem_append_right _ (List.mem_filter.mpr ⟨old,by simp [removed]⟩))
    | true =>
      obtain ⟨q,proved,subset⟩ := covered_iff.mp removed
      obtain ⟨l,hasL,yes⟩ := (Clause.eval_eq_true_iff ..).mp (after q (List.mem_append_left _ proved))
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,subset hasL,yes⟩
  · intro before r kept
    rcases List.mem_append.mp kept with proved | earlier
    · exact learned_sound proved a ((CNF.eval_eq_true_iff ..).mpr before)
    · exact before r (List.mem_filter.mp earlier).1

theorem reduce_sat (f : CNF Nat) : (reduce f).Satisfiable ↔ f.Satisfiable :=
  exists_congr (fun a => by rw [reduce_eval])

theorem reduce_width {f : CNF Nat} {k : Nat} (bound : 2 ≤ k)
    (wide : ∀ r ∈ f,r.length ≤ k) : ∀ r ∈ reduce f,r.length ≤ k := by
  intro r used
  rcases List.mem_append.mp used with new | old
  · exact (learned_binary new).trans_le bound
  · exact wide r (List.mem_filter.mp old).1

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases
