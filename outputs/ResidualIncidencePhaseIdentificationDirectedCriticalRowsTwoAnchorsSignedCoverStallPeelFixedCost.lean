import ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsSignedCoverStallPeelFixedOrder
import ResidualPhaseRelativeBorderObstructionFamily

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.Fixed

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

open CanonicalResidual.ProjectionWidth.RelativeBorder.Obstruction (strip strip_eval strip_poly)
open CanonicalResidual.ProjectionWidth.Unate (consistent_spec flip)

set_option maxRecDepth 19500
set_option maxHeartbeats 1600000
attribute [local irreducible] ComputableInPolyTime

theorem iteration_count_binary_poly :
    ComputableInPolyTime (fun p : Rows × Nat => (prepare^[p.2]) p.1)
      (encPair encCNF encNat) encCNF := by
  let f := fst encCNF encNat
  let n := snd encCNF encNat
  let zero := beq n (const 0)
  let once := prepare_poly.comp f
  exact (zero.ite f once).of_enc_eq (fun ⟨f,n⟩ => by
    cases n with
    | zero => rfl
    | succ n =>
      rw [iterate_prepare]
      rfl)

theorem strip_clean (f : Rows) : Clean (strip f) := by
  intro r hr taut
  obtain ⟨v,_,pos,neg⟩ := taut
  have ok := (consistent_spec r).mp (List.mem_filter.mp hr).2
  exact ok (v,true) pos neg

def normalize (f : Rows) : Rows := prepare (strip f)

theorem normalize_exact (f : Rows) (a : Nat → Bool) :
    (normalize f).eval a = true ↔
      ∃ b : Nat → Bool,(∀ v ∉ (areas (strip f)).flatten,b v = a v) ∧ f.eval b = true := by
  exact (prepare_exact (strip f) a).trans (by simp only [strip_eval])

theorem normalize_poly : ComputableInPolyTime normalize encCNF encCNF :=
  prepare_poly.comp strip_poly

theorem normalized_terminal {f g : Rows} (steps : Relation.ReflTransGen Erases (strip f) g)
    (terminal : areas g = []) : g = normalize f :=
  terminal_unique (strip_clean f) steps terminal

#print axioms iteration_count_binary_poly
#print axioms normalize_exact
#print axioms normalize_poly
#print axioms normalized_terminal

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.Fixed
