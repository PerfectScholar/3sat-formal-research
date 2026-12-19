import ResidualColourBalancedPortTerminal

namespace CanonicalResidual.ColourApexFold.BalancedPort

open TwoPortProjection (rewrite)

abbrev Verdict := Option Bool
abbrev Oracle := Graph → Verdict

def Sound (base : Oracle) : Prop :=
  ∀ g b,base g = some b → (b = true ↔ Colourable g 3)

/-- The counter charges one graph visit, including a terminal oracle call. -/
def visit (base : Oracle) (g : Graph) : Verdict × Nat :=
  match _cutHit : locate g with
  | none => (base g,1)
  | some cut =>
    let a := visit base (regionGraph g cut true)
    match a.1 with
    | none => (none,1+a.2)
    | some same =>
      let b := visit base (regionGraph g cut false)
      match b.1 with
      | none => (none,1+a.2+b.2)
      | some diff =>
        match nextHit : rewrite g cut.1 cut.2 same diff with
        | none => (some false,1+a.2+b.2)
        | some next =>
          let c := visit base next
          (c.1,1+a.2+b.2+c.2)
termination_by g.1.length
decreasing_by
  · exact phase_smaller (locate_valid _cutHit) true
  · exact phase_smaller (locate_valid _cutHit) false
  · exact remainder_smaller (locate_valid _cutHit) nextHit

theorem visit_exact {base : Oracle} (sound : Sound base) (g : Graph) {value : Bool}
    (out : (visit base g).1 = some value) : value = true ↔ Colourable g 3 := by
  revert value
  induction g using (measure (fun graph : Graph => graph.1.length)).wf.induction with
  | h g ih =>
    intro value out
    cases picked : locate g with
    | none =>
      rw [visit.eq_def,picked] at out
      exact sound g value out
    | some cut =>
      have valid := locate_valid picked
      rw [visit.eq_def,picked] at out
      dsimp only at out
      cases sameHit : (visit base (regionGraph g cut true)).1 with
      | none => simp [sameHit] at out
      | some same =>
        rw [sameHit] at out
        dsimp only at out
        cases diffHit : (visit base (regionGraph g cut false)).1 with
        | none => simp [diffHit] at out
        | some diff =>
          rw [diffHit] at out
          dsimp only at out
          have a := (ih _ (phase_smaller valid true) sameHit).trans (region_graph_exact valid true)
          have b := (ih _ (phase_smaller valid false) diffHit).trans (region_graph_exact valid false)
          have exactRewrite := TwoPortProjection.rewrite_exact valid.1 a b
          cases changed : rewrite g cut.1 cut.2 same diff with
          | none =>
            rw [changed] at out exactRewrite
            change some false = some value at out
            cases out
            simpa [PairQuotient.Feasible] using exactRewrite
          | some next =>
            rw [changed] at out exactRewrite
            exact (ih next (remainder_smaller valid changed) out).trans exactRewrite

theorem visit_budget (base : Oracle) (g : Graph) : (visit base g).2 ≤ budget g.1.length := by
  induction g using (measure (fun graph : Graph => graph.1.length)).wf.induction with
  | h g ih =>
    have unit : 1 ≤ budget g.1.length := by
      change 1*1 ≤ max 1 (g.1.length-2)*max 1 (g.1.length-2)
      exact Nat.mul_le_mul (le_max_left ..) (le_max_left ..)
    cases picked : locate g with
    | none =>
      rw [visit.eq_def,picked]
      exact unit
    | some cut =>
      have valid := locate_valid picked
      have bound := half_square (List.length_pos_iff.mpr valid.2.2.1) valid.2.2.2
      have sameCost := (ih _ (phase_smaller valid true)).trans (phase_budget valid true)
      have diffCost := (ih _ (phase_smaller valid false)).trans (phase_budget valid false)
      rw [visit.eq_def,picked]
      dsimp only
      cases sameHit : (visit base (regionGraph g cut true)).1 with
      | none =>

        dsimp only
        omega
      | some same =>

        dsimp only
        cases diffHit : (visit base (regionGraph g cut false)).1 with
        | none =>

          dsimp only
          omega
        | some diff =>

          dsimp only
          cases changed : rewrite g cut.1 cut.2 same diff with
          | none =>

            dsimp only
            omega
          | some next =>
            have nextCost := (ih next (remainder_smaller valid changed)).trans (remainder_budget valid changed)

            dsimp only
            omega

def TerminalCoverage (base : Oracle) (source : Graph) : Prop :=
  ∀ g : Graph,Admissible source g → NoPairSplit g → (base g).isSome = true

theorem visit_defined_of_terminal_coverage {base : Oracle} {source : Graph}
    (covers : TerminalCoverage base source)
    (g : Graph) (within : Admissible source g) : (visit base g).1.isSome = true := by
  revert within
  induction g using (measure (fun graph : Graph => graph.1.length)).wf.induction with
  | h g ih =>
    intro within
    cases found : locate g with
    | none =>
      rw [visit.eq_def,found]
      exact covers g within (terminal_no_pair_split found)
    | some cut =>
      have valid := locate_valid found
      have shape {same : Bool} : (visit base (regionGraph g cut same)).1.isSome = true := by
        have smaller := phase_smaller valid same
        exact ih _ smaller (region_admissible within valid same)
      rw [visit.eq_def,found]
      dsimp only
      cases sameHit : (visit base (regionGraph g cut true)).1 with
      | none => have contradiction := shape (same := true); simp [sameHit] at contradiction
      | some same =>

        dsimp only
        cases diffHit : (visit base (regionGraph g cut false)).1 with
        | none => have contradiction := shape (same := false); simp [diffHit] at contradiction
        | some diff =>

          dsimp only
          cases changed : rewrite g cut.1 cut.2 same diff with
          | none => rfl
          | some next =>
            have smaller := remainder_smaller valid changed

            exact ih next smaller (remainder_admissible within changed)

def baseline (g : Graph) : Verdict :=
  (PortPhaseJoin.solveGraph g).orElse fun _ => PortPhaseForce.solveGraph g

theorem baseline_exact : Sound baseline := by
  intro g b hit
  cases answer : PortPhaseJoin.solveGraph g with
  | none => exact PortPhaseForce.solve_graph_exact (by simpa [baseline,answer] using hit)
  | some value =>
    have eq : value = b := by simpa [baseline,answer] using hit
    subst b
    exact PortPhaseJoin.solve_graph_exact answer

def evaluate (g : Graph) : Verdict := (visit baseline (root g)).1

theorem evaluate_exact {g : Graph} {b : Bool} (found : evaluate g = some b) :
    b = true ↔ Colourable g 3 :=
  (visit_exact baseline_exact (root g) found).trans (root_exact g)

theorem evaluate_defined_of_terminal_coverage {g : Graph} (covers : TerminalCoverage baseline g) :
    (evaluate g).isSome = true :=
  visit_defined_of_terminal_coverage covers (root g) (root_admissible g)

open Cslib.Logic.PL

def solveCNF (cap : Nat) (f : CNF Nat) : Verdict :=
  (evaluate (OrientationFeedback.compile f)).orElse fun _ => PortPhaseJoin.solveCNF cap f

theorem solve_cnf_exact {cap : Nat} {f : CNF Nat} {b : Bool} (found : solveCNF cap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases verdict : evaluate (OrientationFeedback.compile f) with
  | none => exact PortPhaseJoin.solve_cnf_exact (by simpa [solveCNF,verdict] using found)
  | some v =>
    have equal : v = b := by simpa [solveCNF,verdict] using found
    subst b
    exact (evaluate_exact verdict).trans (OrientationFeedback.compile_exact f)

theorem solve_cnf_preserves {cap : Nat} {f : CNF Nat} {b : Bool}
    (previous : PortPhaseJoin.solveCNF cap f = some b) : solveCNF cap f = some b := by
  cases verdict : evaluate (OrientationFeedback.compile f) with
  | none => simpa [solveCNF,verdict] using previous
  | some v =>
    have exact' := (evaluate_exact verdict).trans (OrientationFeedback.compile_exact f)
    have eq : v = b := Bool.eq_iff_iff.mpr (exact'.trans (PortPhaseJoin.solve_cnf_exact previous).symm)
    simp [solveCNF,verdict,eq]


end CanonicalResidual.ColourApexFold.BalancedPort
