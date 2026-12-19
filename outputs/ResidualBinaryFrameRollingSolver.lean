import ResidualBinaryFrameRolling

namespace CanonicalResidual.BinaryFrameMonomials.Rolling

open Cslib.Logic.PL Cslib.Complexity
open AffineAbsorption (State)
open PhaseJoin.AffineClauseVolume (Satisfiable)
open AffineBinaryAbsorption (binary)

def names (s : State) : List Nat := s.2.vars ++ XORSAT.labels s.1

theorem frame_covered (s : State) : s.2.vars ⊆ names s := fun _ => List.mem_append_left _

theorem equation_covered (s : State) {e : Eqn} (he : e ∈ s.1) : e.vars ⊆ names s :=
  fun _ hv => List.mem_append_right _ (XORSAT.mem_labels.mpr ⟨e,he,hv⟩)

def solveWith (limit : Nat) (s : State) (base : List Nat) : Option Bool :=
  if s.2.eval base.contains then
    (run (ctx s.2 base (names s),limit) s.1).map fun p => !p.isEmpty
  else some false

def solve (limit : Nat) (s : State) : Option Bool :=
  if s.2.all binary then solveWith limit s (center s.2) else none

private theorem inverse (base : List Nat) (a : Assignment) : flip base (flip base a) = a := by
  funext v
  change base.contains v + (base.contains v + a v) = a v
  cases base.contains v <;> cases a v <;> rfl

theorem run_verdict_exact {s : State} {base : List Nat} {limit : Nat} {p : Polynomial}
    (width : ∀ r ∈ s.2, r.length ≤ 2) (centered : s.2.eval base.contains = true)
    (done : run (ctx s.2 base (names s),limit) s.1 = some p) :
    (!p.isEmpty) = true ↔ Satisfiable s := by
  have nonempty : (!p.isEmpty) = true ↔ p ≠ [] := by cases p <;> simp
  rw [nonempty,← run_traces done]
  constructor
  · intro found
    obtain ⟨a,ordinary,candidate⟩ := ideal_witness centered s.1 found
    exact ⟨flip base a,(ideal_exact width centered (frame_covered s)
      (fun _ he => equation_covered s he) ordinary).mp candidate,ordinary⟩
  · rintro ⟨a,affine,ordinary⟩ empty
    have keep : s.2.eval (flip base (flip base a)) = true := by rwa [inverse]
    have candidate := (ideal_exact width centered (frame_covered s)
      (fun _ he => equation_covered s he) keep).mpr (by rwa [inverse])
    rw [empty] at candidate
    exact Bool.noConfusion candidate

theorem solve_exact {limit : Nat} {s : State} {b : Bool} (found : solve limit s = some b) :
    b = true ↔ Satisfiable s := by
  by_cases narrow : s.2.all binary = true
  · have width : ∀ r ∈ s.2, r.length ≤ 2 := fun r hr =>
      decide_eq_true_eq.mp (List.all_eq_true.mp narrow r hr)
    let base := center s.2
    by_cases centered : s.2.eval base.contains = true
    · have finish : ((run (ctx s.2 base (names s),limit) s.1).map fun p => !p.isEmpty) = some b := by
        change (if s.2.all binary then solveWith limit s base else none) = some b at found
        simpa only [ite_eq_left narrow,solveWith,ite_eq_left centered] using found
      cases done : run (ctx s.2 base (names s),limit) s.1 with
      | none => simp [done] at finish
      | some p =>
        have same : (!p.isEmpty) = b := by simpa only [done,Option.map_some,Option.some.injEq] using finish
        exact ((congrArg (· = true) same).symm.to_iff).trans (run_verdict_exact width centered done)
    · have same : solveWith limit s base = some b := by
        simpa only [solve,ite_eq_left narrow,base] using found
      have bFalse : false = b := by simpa only [solveWith,ite_eq_right centered,Option.some.injEq] using same
      subst b
      refine iff_of_false Bool.false_ne_true ?_
      rintro ⟨a,_,ordinary⟩
      exact centered ((center_reads s.2).symm ▸ TwoSAT.eval_assignment_of_satisfiable width ⟨a,ordinary⟩)
  · simp [solve,narrow] at found

theorem consistent_domain {s : State} {limit : Nat} (width : ∀ r ∈ s.2, r.length ≤ 2)
    (live : s.2.Satisfiable) :
    (solve limit s).isSome = true ↔ ∀ pre : XORSAT.System, pre <+: s.1 →
      (ideal (ctx s.2 (center s.2) (names s)) pre).length ≤ limit+1 := by
  have narrow : s.2.all binary = true :=
    List.all_eq_true.mpr fun r hr => decide_eq_true (width r hr)
  have centerModel : s.2.eval (center s.2).contains = true := by
    rw [center_reads]
    exact TwoSAT.eval_assignment_of_satisfiable width live
  simp only [solve,ite_eq_left narrow,solveWith,ite_eq_left centerModel,Option.isSome_map]
  exact run_domain _ _

def decideCNF (fallbackCap : Nat) (f : CNF Nat) : Option Bool :=
  match solve f.length (AffineAbsorption.reduce (f,[])) with
  | some b => some b
  | none => AffineRelativeBasis.decideCNF fallbackCap f

theorem decideCNF_exact {fallbackCap : Nat} {f : CNF Nat} {b : Bool}
    (found : decideCNF fallbackCap f = some b) : b = true ↔ f.Satisfiable := by
  cases next : solve f.length (AffineAbsorption.reduce (f,[])) with
  | none => exact AffineRelativeBasis.decideCNF_exact (by simpa [decideCNF,next] using found)
  | some c =>
    have eq : c = b := by simpa [decideCNF,next] using found
    subst b
    exact (solve_exact next).trans (by
      simpa [Satisfiable] using (AffineAbsorption.reduce_context (f,[]) [] (by
        intro v hv
        simp [CNF.mem_vars] at hv)))

theorem decideCNF_retains {fallbackCap : Nat} {f : CNF Nat} {b : Bool}
    (old : AffineRelativeBasis.decideCNF fallbackCap f = some b) : decideCNF fallbackCap f = some b := by
  cases next : solve f.length (AffineAbsorption.reduce (f,[])) with
  | none => simp [decideCNF,next,old]
  | some c =>
    have found : decideCNF fallbackCap f = some c := by simp [decideCNF,next]
    have same := (decideCNF_exact found).trans (AffineRelativeBasis.decideCNF_exact old).symm
    rw [found,Bool.eq_iff_iff.mpr same]

end CanonicalResidual.BinaryFrameMonomials.Rolling
