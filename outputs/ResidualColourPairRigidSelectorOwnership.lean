import ResidualColourPairRigidRowSelectors
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRank

/-! Put a selector in an affine component only when every query it reads is already there. -/
namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues.Selectors.Ownership

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.AffineRows (Eqn Equations)
open PhaseJoin.AffineClauseVolume (Satisfiable)
abbrev Names := List Nat

namespace Zones
export CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank
  (sites attempt attempt_exact)
end Zones
-- The type of the finite catalog of components and the supports shared by the row-value compiler.
abbrev Header := Supports × List Names
abbrev Indexed := Choices × Nat

def ports (ss : Supports) (q : Choices) : Names :=
  (q.1 ++ q.2).map fun e => query ss e.vars

def owns (zones : List Names) (ps : Names) : Bool :=
  !ps.isEmpty && zones.any (fun b => ps.all b.contains)

def marker (v w : Nat) : Eqn := ⟨[v,v,w,w],false⟩

def attachment (h : Header) (p : Indexed) : Equations :=
  let ps := ports h.1 p.1
  if owns h.2 ps then [marker (selector h.1 p.2) (ps.headD 0)] else []

def attachments (h : Header) (qs : ChoicesList) : Equations :=
  qs.zipIdx.flatMap (attachment h)

def localize (s : State) : AffineAbsorption.State :=
  let built := Selectors.compile s
  let zones := Zones.sites built.1
  (built.1 ++ attachments (supports s.2,zones) s.2,built.2)

theorem owns_exact (zones : List Names) (ps : Names) :
    owns zones ps = true ↔ ps ≠ [] ∧ ∃ b ∈ zones,ps ⊆ b := by
  simp [owns,List.any_eq_true,List.all_eq_true,List.subset_def]

theorem attachment_owner {h : Header} {p : Indexed} {r : Eqn} (added : r ∈ attachment h p) :
    ∃ b ∈ h.2, ports h.1 p.1 ⊆ b ∧
      (ports h.1 p.1).headD 0 ∈ b ∧
      r = marker (selector h.1 p.2) ((ports h.1 p.1).headD 0) := by
  simp only [attachment] at added
  split at added
  · rename_i yes
    obtain ⟨nonempty,b,listed,all⟩ := (owns_exact ..).mp yes
    have headMem : (ports h.1 p.1).headD 0 ∈ ports h.1 p.1 := by
      cases ps : ports h.1 p.1 with
      | nil => exact (nonempty ps).elim
      | cons x xs => simp
    exact ⟨b,listed,all,all headMem,List.mem_singleton.mp added⟩
  · contradiction

theorem marker_tautology (v w : Nat) (a : Nat → Bool) : (marker v w).Holds a := by
  change a v + (a v + (a w + (a w + 0))) = false
  cases a v <;> cases a w <;> decide

theorem attachments_length (h : Header) (qs : ChoicesList) :
    (attachments h qs).length ≤ qs.length := by
  have count (p : Indexed) : (attachment h p).length ≤ 1 := by
    simp only [attachment]
    split <;> simp
  have bound : ∀ (ps : List Indexed), (ps.flatMap (attachment h)).length ≤ ps.length := by
    intro ps
    induction ps with
    | nil => simp
    | cons p ps ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      have := count p
      omega
  simpa [attachments] using bound qs.zipIdx

theorem prepare_exact (s : State) (a : Nat → Bool) :
    ((localize s).1.Holds a ∧ (localize s).2.eval a = true) ↔
      ((Selectors.compile s).1.Holds a ∧ (Selectors.compile s).2.eval a = true) := by
  have added : (attachments (supports s.2,Zones.sites (Selectors.compile s).1) s.2).Holds a := by
    intro e used
    obtain ⟨p,_,local_⟩ := List.mem_flatMap.mp used
    obtain ⟨b,_,_,_,rfl⟩ := attachment_owner local_
    exact marker_tautology _ _ a
  change ((Selectors.compile s).1 ++ _).Holds a ∧ (Selectors.compile s).2.eval a = true ↔ _
  simp only [AffineSystem.Holds,List.forall_mem_append]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,added⟩,h.2⟩⟩

theorem prepare_sat (s : State) : Satisfiable (localize s) ↔ ∃ a,Satisfies s a :=
  (exists_congr (prepare_exact s)).trans (Selectors.compile_sat s)

def primary (s : State) : Option Bool := Zones.attempt 1 4 (localize s)

theorem primary_exact {s : State} {b : Bool} (result : primary s = some b) :
    b = true ↔ ∃ a,Satisfies s a :=
  (Zones.attempt_exact result).trans (prepare_sat s)

def solveState (s : State) : Option Bool :=
  (Selectors.primary s).orElse fun _ => (primary s).orElse fun _ => RowValues.solveState s

theorem solve_state_exact {s : State} {b : Bool} (result : solveState s = some b) :
    b = true ↔ ∃ a,Satisfies s a := by
  cases first : Selectors.primary s with
  | some v => exact Selectors.primary_exact (by simpa [solveState,first] using result)
  | none =>
    cases found : primary s with
    | some v => exact primary_exact (by simpa [solveState,first,found] using result)
    | none => exact RowValues.solve_state_exact (by simpa [solveState,first,found] using result)

theorem solve_state_preserves {s : State} {b : Bool} (before : Selectors.solveState s = some b) :
    solveState s = some b := by
  cases first : Selectors.primary s with
  | some v => simpa [solveState,Selectors.solveState,first] using before
  | none =>
    have old : RowValues.solveState s = some b := by simpa [Selectors.solveState,first] using before
    cases found : primary s with
    | none => simpa [solveState,first,found] using old
    | some v =>
      have same : v = b := Bool.eq_iff_iff.mpr ((primary_exact found).trans (Selectors.solve_state_exact before).symm)
      simp [solveState,first,found,same]

def solveBoard (qs : ChoicesList) : Option Bool := solveState (close qs)

theorem solve_board_exact {qs : ChoicesList} {b : Bool} (got : solveBoard qs = some b) :
    b = true ↔ ∃ a,Models qs a :=
  (solve_state_exact got).trans (exists_congr (close_exact qs))

theorem solve_board_preserves {qs : ChoicesList} {b : Bool} (before : Selectors.solveBoard qs = some b) :
    solveBoard qs = some b := solve_state_preserves before

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues.Selectors.Ownership
