import ResidualCrossingHardness

/-! Allow arbitrary outputs and caps in the complete phase-selection problem. -/
namespace CanonicalResidual.CrossingCore

open Finset Cslib Cslib.Complexity Cslib.Logic.PL InterfaceSplit InterfaceRepairs GridBarrier

def PhaseSelectionAt (cap : Nat) : Set (CNF Nat) :=
  {f | EasySides f ∧ AdmissiblePhases cap (encode f) (cone (encode f) 0 2 true)}

private theorem checked_nonempty {cap : Nat} {f out : Key} {p : Row}
    (check : Phase.check cap f p = some out) : (vars f).Nonempty :=
  Finset.card_pos.mp (Nat.zero_le _ |>.trans_lt (Phase.check_sound check).2)

theorem phaseSelectionAt_eq (cap : Nat) : PhaseSelectionAt cap = PhaseSelection := by
  ext f
  let k := encode f
  let L := cone k 0 2 true
  change (EasySides f ∧ AdmissiblePhases cap k L) ↔ (EasySides f ∧ CompatiblePhases k L)
  apply and_congr_right
  intro easy
  have lSat : Sat (localKey k L) := ⟨fun _ => true,fun r hr => ⟨(0,true),easy.2.1 r hr,rfl⟩⟩
  have rSat : Sat (localKey k (vars k \ L)) := ⟨fun _ => true,fun r hr => ⟨(1,true),easy.2.2 r hr,rfl⟩⟩
  have bridge (l : (vars (localKey k L)).Nonempty) (r : (vars (localKey k (vars k \ L))).Nonempty) :
      AdmissiblePhases cap k L ↔ CompatiblePhases k L :=
    (admissible_iff_sat cap l r lSat rSat).trans (compatible_iff_sat l r).symm
  let Live := (vars (localKey k L)).Nonempty ∧ (vars (localKey k (vars k \ L))).Nonempty
  constructor
  · intro found
    have live : Live := by
      obtain ⟨_,_,_,_,_,_,_,first,last⟩ := found
      exact ⟨checked_nonempty first,checked_nonempty last⟩
    exact (bridge live.1 live.2).mp found
  · intro found
    have live : Live := by
      obtain ⟨_,_,_,_,_,first,last⟩ := found
      exact ⟨checked_nonempty first,checked_nonempty last⟩
    exact (bridge live.1 live.2).mpr found

theorem phaseSelectionAt_npHard (cap : Nat) : NPHard encCNF (PhaseSelectionAt cap) := by
  rw [phaseSelectionAt_eq]
  exact phaseSelection_npHard

end CanonicalResidual.CrossingCore

#print axioms CanonicalResidual.CrossingCore.phaseSelectionAt_eq
#print axioms CanonicalResidual.CrossingCore.phaseSelectionAt_npHard
