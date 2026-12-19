import ResidualColourPairRigidSelectorOwnership
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationContextGroundFixedFactor

/-! Reuse certified local binary summaries even when other components are unresolved. -/
namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues.Selectors.Ownership.Feedback

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.AffineClauseVolume (Satisfiable)

namespace Reports
export CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso
  (boundary_mem)
export CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context
  (hull_shape summarize_output)
export CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank
  (layout build packet build_mem piece piece_width mem_cross cross_width inspect_exact inspect_width inspect_data)
end Reports

namespace Ground
export CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor
  (ground learned ground_exact)
export CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround
  (rewrite_binary)
end Ground

abbrev Mixed := AffineAbsorption.State
abbrev Binary (f : CNF Nat) := ∀ r ∈ f,r.length ≤ 2

def learnedRows (s : Mixed) : CNF Nat :=
  ((Reports.build 1 4 s (Reports.layout s)).filterMap id).flatten

def addRows (s : Mixed) : Mixed := (s.1,s.2 ++ learnedRows s)

theorem learned_width {s : Mixed} : Binary (learnedRows s) := by
  intro r used
  obtain ⟨g,listed,inside⟩ := List.mem_flatten.mp used
  have known : some g ∈ Reports.build 1 4 s (Reports.layout s) := by
    simpa using List.mem_filterMap.mp listed
  obtain ⟨b,_,selected⟩ := Reports.build_mem.mp known
  exact Reports.inspect_width selected r inside

theorem learned_scope {s : Mixed} {r : Clause Nat} (used : r ∈ learnedRows s)
    {l : Literal Nat} (inRow : l ∈ r) : l.1 ∈ (Reports.layout s).2.vars := by
  obtain ⟨g,listed,inside⟩ := List.mem_flatten.mp used
  have known : some g ∈ Reports.build 1 4 s (Reports.layout s) := by
    simpa using List.mem_filterMap.mp listed
  obtain ⟨b,_,selected⟩ := Reports.build_mem.mp known
  obtain ⟨_,_,_,answer⟩ := Reports.inspect_data selected
  obtain ⟨equal,_⟩ := Reports.summarize_output answer
  have insidePort := (Reports.hull_shape _ _ r (equal ▸ inside)).2 l inRow
  exact CNF.mem_distinctVars.mp (Reports.boundary_mem.mp insidePort).2

theorem learned_original_names {s : Mixed} {r : Clause Nat} (used : r ∈ learnedRows s)
    {l : Literal Nat} (inRow : l ∈ r) : l.1 ∈ s.2.vars := by
  obtain ⟨c,seen,b,hl⟩ := CNF.mem_vars.mp (learned_scope used inRow)
  exact CNF.mem_vars.mpr ⟨c,(Reports.mem_cross.mp seen).1,b,hl⟩

theorem learned_sound {s : Mixed} (thin : Binary s.2) {a : Nat → Bool}
    (affine : s.1.Holds a) (ordinary : s.2.eval a = true) :
    (learnedRows s).eval a = true := by
  let out := Reports.layout s
  have base : out.2.eval a = true := (CNF.eval_eq_true_iff ..).mpr
    (fun r used => (CNF.eval_eq_true_iff ..).mp ordinary r (Reports.mem_cross.mp used).1)
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  obtain ⟨g,listed,inside⟩ := List.mem_flatten.mp used
  have known : some g ∈ Reports.build 1 4 s (Reports.layout s) := by
    simpa using List.mem_filterMap.mp listed
  obtain ⟨b,_,selected⟩ := Reports.build_mem.mp known
  have localModel : (Reports.piece s b).1.Holds a ∧ (Reports.piece s b).2.eval a = true :=
    ⟨fun e seen => affine e (List.mem_filter.mp seen).1,
    (CNF.eval_eq_true_iff ..).mpr
      (fun c seen => (CNF.eval_eq_true_iff ..).mp ordinary c (List.mem_filter.mp seen).1)⟩
  have holds := (Reports.inspect_exact selected (Reports.cross_width thin) (Reports.piece_width thin b) base).mpr
    ⟨a,localModel.1,localModel.2,fun _ _ => rfl⟩
  exact (CNF.eval_eq_true_iff ..).mp holds r inside

theorem add_rows_exact {s : Mixed} (thin : Binary s.2) (a : Nat → Bool) :
    (addRows s).1.Holds a ∧ (addRows s).2.eval a = true ↔ s.1.Holds a ∧ s.2.eval a = true := by
  simp only [addRows,CNF.eval_append,Bool.and_eq_true]
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,learned_sound thin h.1 h.2⟩⟩

theorem add_rows_width {s : Mixed} (thin : Binary s.2) : Binary (addRows s).2 := by
  intro r used
  rcases List.mem_append.mp used with old | new
  · exact thin r old
  · exact learned_width r new

def next (s : Mixed) : Mixed := Ground.ground (addRows s)

theorem next_exact {s : Mixed} (thin : Binary s.2) (a : Nat → Bool) :
    (next s).1.Holds a ∧ (next s).2.eval a = true ↔ s.1.Holds a ∧ s.2.eval a = true :=
  (Ground.ground_exact (addRows s) a).trans (add_rows_exact thin a)

theorem next_width {s : Mixed} (thin : Binary s.2) : Binary (next s).2 :=
  Ground.rewrite_binary (add_rows_width thin) _

def mixed (s : Mixed) : Option Bool :=
  if s.2.all AffineBinaryAbsorption.binary then Zones.attempt 1 4 (next s) else none

theorem mixed_exact {s : Mixed} {b : Bool} (result : mixed s = some b) :
    b = true ↔ Satisfiable s := by
  unfold mixed at result
  split at result
  · rename_i all
    have thin : Binary s.2 := fun r used => decide_eq_true_eq.mp (List.all_eq_true.mp all r used)
    exact (Zones.attempt_exact result).trans (exists_congr (next_exact thin))
  · contradiction

def primary (s : State) : Option Bool := mixed (Ownership.localize s)

theorem primary_exact {s : State} {b : Bool} (result : primary s = some b) :
    b = true ↔ ∃ a,Satisfies s a :=
  (mixed_exact result).trans (Ownership.prepare_sat s)

def solveState (s : State) : Option Bool :=
  (Selectors.primary s).orElse fun _ =>
    (primary s).orElse fun _ => (Ownership.primary s).orElse fun _ => RowValues.solveState s

theorem solve_state_exact {s : State} {b : Bool} (result : solveState s = some b) :
    b = true ↔ ∃ a,Satisfies s a := by
  cases old : Selectors.primary s with
  | some v => exact Selectors.primary_exact (by simpa [solveState,old] using result)
  | none =>
    cases found : primary s with
    | some v => exact primary_exact (by simpa [solveState,old,found] using result)
    | none => exact Ownership.solve_state_exact (by simpa [solveState,Ownership.solveState,old,found] using result)

theorem solve_state_preserves {s : State} {b : Bool} (before : Ownership.solveState s = some b) :
    solveState s = some b := by
  cases old : Selectors.primary s with
  | some v => simpa [solveState,Ownership.solveState,old] using before
  | none =>
    cases found : primary s with
    | none => simpa [solveState,Ownership.solveState,old,found] using before
    | some v =>
      have same : v = b := Bool.eq_iff_iff.mpr ((primary_exact found).trans (Ownership.solve_state_exact before).symm)
      simp [solveState,old,found,same]

def solveBoard (qs : ChoicesList) : Option Bool := solveState (close qs)

theorem solve_board_exact {qs : ChoicesList} {b : Bool} (got : solveBoard qs = some b) :
    b = true ↔ ∃ a,Models qs a :=
  (solve_state_exact got).trans (exists_congr (close_exact qs))

theorem solve_board_preserves {qs : ChoicesList} {b : Bool} (before : Ownership.solveBoard qs = some b) :
    solveBoard qs = some b := solve_state_preserves before

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues.Selectors.Ownership.Feedback
