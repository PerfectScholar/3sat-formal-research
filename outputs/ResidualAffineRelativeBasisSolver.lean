import ResidualAffineRelativeBasis

/-! Check the row budget after projection and relative compaction, before multiplying factors. -/
namespace CanonicalResidual.AffineRelativeBasis

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open AffineBinaryAbsorption (binary)
open AffineFrameConsequences (hull hull_holds)
open BinaryFrameMonomials (solveCap)

def solveBudget : Nat → State → Option Bool
  | 0, s => solveCap 0 s
  | k+1, s => if s.1.length ≤ k then solveBudget k s else solveCap (k+1) s

theorem solveBudget_domain (k : Nat) (s : State) :
    (solveBudget k s).isSome = true ↔ s.1.length ≤ k ∧ ∀ r ∈ s.2, r.length ≤ 2 := by
  induction k with
  | zero => exact BinaryFrameMonomials.solveCap_domain 0 s
  | succ k ih =>
    by_cases small : s.1.length ≤ k
    · rw [solveBudget,ite_eq_left small,ih,and_iff_right small,and_iff_right (small.trans (Nat.le_succ _))]
    · simp only [solveBudget,ite_eq_right small,BinaryFrameMonomials.solveCap_domain]

theorem solveBudget_exact {k : Nat} {s : State} {b : Bool} (found : solveBudget k s = some b) :
    b = true ↔ Satisfiable s := by
  induction k with
  | zero => exact BinaryFrameMonomials.solveCap_exact found
  | succ k ih =>
    by_cases small : s.1.length ≤ k
    · exact ih (by simpa only [solveBudget,ite_eq_left small] using found)
    · exact BinaryFrameMonomials.solveCap_exact (by simpa only [solveBudget,ite_eq_right small] using found)

theorem solveBudget_uses_count {k : Nat} {s : State} (fit : s.1.length ≤ k) :
    solveBudget k s = solveCap s.1.length s := by
  induction k with
  | zero =>
    have size : s.1.length = 0 := Nat.le_zero.mp fit
    rw [size]
    rfl
  | succ k ih =>
    by_cases small : s.1.length ≤ k
    · simpa only [solveBudget,ite_eq_left small] using ih small
    · have size : s.1.length = k+1 := by omega
      rw [solveBudget,ite_eq_right small,← size]

def project (s : State) : State := AffineAbsorption.project (s,[])

theorem project_sat (s : State) : Satisfiable (project s) ↔ Satisfiable s := by
  constructor
  · rintro ⟨a,affine,sat⟩
    obtain ⟨c,agree,model⟩ := (AffineRows.project_exact _ _ a).mp affine
    have same : s.2.eval c = s.2.eval a := CNF.eval_congr fun v hv =>
      agree v (by simp [AffineAbsorption.hidden,hv])
    exact ⟨c,model,same.trans sat⟩
  · rintro ⟨a,model,sat⟩
    exact ⟨a,(AffineRows.project_exact _ _ a).mpr ⟨a,fun _ _ => rfl,model⟩,sat⟩

def solveGiven (k : Nat) (s : State) (h : XORSAT.System) : Option Bool :=
  if XORSAT.solve (s.1 ++ h) then solveBudget k (select h s.1,s.2) else some false

theorem solveGiven_exact {k : Nat} {s : State} {h : XORSAT.System} {b : Bool}
    (sound : ∀ a, s.2.eval a = true → h.Holds a) (found : solveGiven k s h = some b) :
    b = true ↔ Satisfiable s := by
  by_cases live : XORSAT.solve (s.1 ++ h) = true
  · have answer : solveBudget k (select h s.1,s.2) = some b := by
      simpa only [solveGiven,ite_eq_left live] using found
    rw [solveBudget_exact answer]
    exact exists_congr fun a => by
      change (select h s.1).Holds a ∧ s.2.eval a = true ↔ s.1.Holds a ∧ s.2.eval a = true
      exact ⟨fun ⟨chosen,ordinary⟩ => ⟨(select_exact h s.1 a (sound a ordinary)).mp chosen,ordinary⟩,
        fun ⟨source,ordinary⟩ => ⟨(select_exact h s.1 a (sound a ordinary)).mpr source,ordinary⟩⟩
  · have eq : false = b := by simpa only [solveGiven,ite_eq_right live,Option.some.injEq] using found
    subst b
    refine iff_of_false Bool.false_ne_true ?_
    rintro ⟨a,affine,ordinary⟩
    exact live ((XORSAT.solve_eq_true_iff _).mpr ⟨a,(holds_append _ _ _).mpr ⟨affine,sound a ordinary⟩⟩)

theorem solveGiven_domain {k : Nat} {s : State} {h : XORSAT.System}
    (width : ∀ r ∈ s.2, r.length ≤ 2) :
    (solveGiven k s h).isSome = true ↔ ¬ XORSAT.Satisfiable (s.1 ++ h) ∨
      ∃ chosen, chosen.length ≤ k ∧ Presents h s.1 chosen := by
  by_cases live : XORSAT.solve (s.1 ++ h) = true
  · have consistent := (XORSAT.solve_eq_true_iff _).mp live
    rw [solveGiven,ite_eq_left live,solveBudget_domain,and_iff_left width,
      select_cap_iff h s.1 k consistent]
    simp [consistent]
  · have dead : ¬ XORSAT.Satisfiable (s.1 ++ h) := fun sat => live ((XORSAT.solve_eq_true_iff _).mpr sat)
    simp [solveGiven,live,dead]

def solveRank (k : Nat) (s : State) : Option Bool :=
  if s.2.all binary then solveGiven k (project s) (hull s.2) else none

theorem solveRank_exact {k : Nat} {s : State} {b : Bool} (found : solveRank k s = some b) :
    b = true ↔ Satisfiable s := by
  by_cases enabled : s.2.all binary = true
  · have width : ∀ r ∈ s.2, r.length ≤ 2 := fun r hr =>
      decide_eq_true_eq.mp (List.all_eq_true.mp enabled r hr)
    have answer : solveGiven k (project s) (hull s.2) = some b := by
      simpa only [solveRank,ite_eq_left enabled] using found
    exact (solveGiven_exact (s := project s) (fun _ => hull_holds width) answer).trans (project_sat s)
  · simp [solveRank,enabled] at found

theorem solveRank_domain (k : Nat) (s : State) :
    (solveRank k s).isSome = true ↔ (∀ r ∈ s.2, r.length ≤ 2) ∧
      (¬ XORSAT.Satisfiable ((project s).1 ++ hull s.2) ∨
        ∃ chosen, chosen.length ≤ k ∧ Presents (hull s.2) (project s).1 chosen) := by
  by_cases all : ∀ r ∈ s.2, r.length ≤ 2
  · have enabled : s.2.all binary = true :=
      List.all_eq_true.mpr fun r hr => decide_eq_true (all r hr)
    rw [solveRank,ite_eq_left enabled,and_iff_right all]
    exact solveGiven_domain all
  · have disabled : s.2.all binary ≠ true :=
      fun h => all (fun r hr => decide_eq_true_eq.mp (List.all_eq_true.mp h r hr))
    simp [solveRank,disabled,all]

theorem solveRank_retains {k : Nat} {s : State} {b : Bool} (old : solveCap k s = some b) :
    solveRank k s = some b := by
  obtain ⟨bound,width⟩ := (BinaryFrameMonomials.solveCap_domain k s).mp (by simp [old])
  have projected : (project s).1.length ≤ s.1.length :=
    AffineRows.project_length _ _
  have available := (solveRank_domain k s).mpr
    ⟨width,Or.inr ⟨(project s).1,projected.trans bound,fun _ _ => Iff.rfl⟩⟩
  obtain ⟨answer,got⟩ := Option.isSome_iff_exists.mp available
  have all := (solveRank_exact got).trans (BinaryFrameMonomials.solveCap_exact old).symm
  rw [got,Bool.eq_iff_iff.mpr all]

def decideCNF (k : Nat) (f : CNF Nat) : Option Bool :=
  match solveRank k (AffineAbsorption.reduce (f,[])) with
  | some b => some b
  | none => BinaryFrameMonomials.decideCNF k f

theorem decideCNF_exact {k : Nat} {f : CNF Nat} {b : Bool} (hit : decideCNF k f = some b) :
    b = true ↔ f.Satisfiable := by
  cases next : solveRank k (AffineAbsorption.reduce (f,[])) with
  | none => exact BinaryFrameMonomials.decideCNF_exact (by simpa [decideCNF,next] using hit)
  | some c =>
    have eq : c = b := by simpa [decideCNF,next] using hit
    subst b
    exact (solveRank_exact next).trans (by
      simpa [Satisfiable] using (AffineAbsorption.reduce_context (f,[]) [] (by
        intro v hv
        simp [CNF.mem_vars] at hv)))

theorem decideCNF_retains {k : Nat} {f : CNF Nat} {b : Bool}
    (old : BinaryFrameMonomials.decideCNF k f = some b) : decideCNF k f = some b := by
  cases next : solveRank k (AffineAbsorption.reduce (f,[])) with
  | none => simp [decideCNF,next,old]
  | some c =>
    have found : decideCNF k f = some c := by simp [decideCNF,next]
    have same := (decideCNF_exact found).trans (BinaryFrameMonomials.decideCNF_exact old).symm
    rw [found,Bool.eq_iff_iff.mpr same]

end CanonicalResidual.AffineRelativeBasis
