import ResidualColourDomainNative
import PvsNPNativeBridge

namespace CanonicalResidual.ColourApexFold.ColourDomain

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

def ternary (f : CNF Nat) : Bool := f.all fun c => c.length ≤ 3

def accept (cap : Nat) (f : CNF Nat) : Bool :=
  ternary f && (portfolioCNF cap f).getD false

theorem accept_poly (cap : Nat) : ComputableInPolyTime (accept cap) encCNF encBool := by
  let row := BatchBinary.encRow
  let count := length_list_binary' (snd encCNF row)
  let width := allWithInput (test := fun (_ : CNF Nat) c => decide (c.length ≤ 3)) id'
    (binary_le' count (const (encOut := encNat) 3))
  exact bool_and' width (optionGetDWithInput (portfolio_poly cap) (const (encOut := encBool) false))

theorem accept_exact {cap : Nat} {f : CNF Nat} :
    accept cap f = true ↔ ternary f = true ∧ portfolioCNF cap f = some true := by
  simp only [accept,Bool.and_eq_true_iff]
  cases portfolioCNF cap f with
  | none => simp
  | some b => cases b <;> simp

theorem accept_sound {cap : Nat} {f : CNF Nat} (hit : accept cap f = true) : f ∈ ThreeSAT := by
  obtain ⟨width,verdict⟩ := accept_exact.mp hit
  exact ⟨fun c used => of_decide_eq_true (List.all_eq_true.mp width c used),
    (portfolio_exact verdict).mp rfl⟩

theorem accept_correct_iff_positive_coverage (cap : Nat) :
    (∀ f,accept cap f = true ↔ f ∈ ThreeSAT) ↔
      ∀ f ∈ ThreeSAT,portfolioCNF cap f ≠ none := by
  constructor
  · intro correct f positive
    simp [(accept_exact.mp ((correct f).mpr positive)).2]
  · intro coverage f
    refine ⟨accept_sound,fun positive => ?_⟩
    have width : ternary f = true :=
      List.all_eq_true.mpr (fun c used => decide_eq_true (positive.1 c used))
    cases found : portfolioCNF cap f with
    | none => exact (coverage f positive found).elim
    | some b =>
      have same := (portfolio_exact found).mpr positive.2
      exact accept_exact.mpr ⟨width,same ▸ found⟩

theorem P_eq_NP_of_portfolio_positive_coverage (cap : Nat)
    (covers : ∀ f ∈ ThreeSAT,portfolioCNF cap f ≠ none) {Input : Type} (enc : Input ↪ List Bool) :
    P enc = NP enc :=
  PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (accept cap) (accept_poly cap)
    ((accept_correct_iff_positive_coverage cap).mpr covers) enc

end CanonicalResidual.ColourApexFold.ColourDomain
