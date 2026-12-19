import ResidualColourPortPhaseJoinNative
import ResidualColourHallBridge

namespace CanonicalResidual.ColourApexFold.PortPhaseJoin

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

def accept (cap : Nat) (f : CNF Nat) : Bool :=
  ColourDomain.ternary f && (solveCNF cap f).getD false

theorem accept_poly (cap : Nat) : ComputableInPolyTime (accept cap) encCNF encBool := by
  let row := BatchBinary.encRow
  let count := length_list_binary' (snd encCNF row)
  let width := allWithInput (test := fun (_ : CNF Nat) c => decide (c.length ≤ 3)) id'
    (binary_le' count (const (encOut := encNat) 3))
  exact bool_and' width (optionGetDWithInput (solve_cnf_poly cap) (const (encOut := encBool) false))

theorem accept_exact {cap : Nat} {f : CNF Nat} :
    accept cap f = true ↔ ColourDomain.ternary f = true ∧ solveCNF cap f = some true := by
  simp only [accept,Bool.and_eq_true_iff]
  cases solveCNF cap f with
  | none => simp
  | some b => cases b <;> simp

theorem accept_sound {cap : Nat} {f : CNF Nat} (hit : accept cap f = true) : f ∈ ThreeSAT := by
  obtain ⟨width,verdict⟩ := accept_exact.mp hit
  exact ⟨fun c used => of_decide_eq_true (List.all_eq_true.mp width c used),
    (solve_cnf_exact verdict).mp rfl⟩

theorem remaining_positive_exact (cap : Nat) :
    (∀ f,accept cap f = true ↔ f ∈ ThreeSAT) ↔
    ∀ f ∈ ThreeSAT,PortPhaseForce.solveCNF cap f = none →
      solveGraph (OrientationFeedback.compile f) = some true := by
  constructor
  · intro correct f positive noOld
    have yes := (accept_exact.mp ((correct f).mpr positive)).2
    cases result : solveGraph (OrientationFeedback.compile f) with
    | none => simp [solve_cnf_shared,result,noOld] at yes
    | some b => simpa [solve_cnf_shared,result] using yes
  · intro covers f
    refine ⟨accept_sound,fun positive => accept_exact.mpr ⟨?_,?_⟩⟩
    · exact List.all_eq_true.mpr (fun c used => decide_eq_true (positive.1 c used))
    · cases old : PortPhaseForce.solveCNF cap f with
      | none => simp [solve_cnf_shared,covers f positive old]
      | some b =>
        have same : b = true := (PortPhaseForce.solve_cnf_exact old).mpr positive.2
        exact solve_cnf_preserves (same ▸ old)

theorem P_eq_NP_of_remaining_positive_coverage (cap : Nat)
    (covers : ∀ f ∈ ThreeSAT,PortPhaseForce.solveCNF cap f = none →
      solveGraph (OrientationFeedback.compile f) = some true)
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc :=
  PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (accept cap) (accept_poly cap)
    ((remaining_positive_exact cap).mpr covers) enc

end CanonicalResidual.ColourApexFold.PortPhaseJoin
