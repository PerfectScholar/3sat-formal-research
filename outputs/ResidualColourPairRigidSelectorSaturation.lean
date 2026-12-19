import ResidualColourPairRigidSelectorFeedback

/-! Keep the original affine board and saturate a fixed catalogue of possible binary summaries. -/
namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues.Selectors.Ownership.Feedback.Saturation

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.AffineClauseVolume (Satisfiable)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

namespace Ground
export CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround
  (rewrite)
export CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.UnitGround
  (learn_exact)
end Ground

def pool (s : Mixed) : CNF Nat :=
  (BinaryCoreSummary.catalog s.2.distinctVars).filter fun r => !s.2.contains r

abbrev Plan := CNF Nat × Mixed
abbrev Loop := Bool × CNF Nat

def plan (s : Mixed) : Plan := (pool s,s)

def augment (s : Mixed) (known : CNF Nat) : Mixed := (s.1,s.2 ++ known)

def readouts (s : Mixed) (known : CNF Nat) : CNF Nat :=
  Feedback.learnedRows (Ground.ground (augment s known))

def round (p : Plan) (known : CNF Nat) : CNF Nat :=
  let seen := readouts p.2 known
  p.1.filter fun c => known.contains c || seen.contains c

def run (p : Plan) (n : Nat) : CNF Nat := (round p)^[n] []

def tick (p : Plan) (st : Loop) : Loop :=
  if st.1 then
    let next := round p st.2
    (next != st.2,next)
  else st

def close (p : Plan) : CNF Nat := (((tick p)^[p.1.length] (true,[])).2)

theorem pool_iff (s : Mixed) (r : Clause Nat) :
    r ∈ pool s ↔ (r.length ≤ 2 ∧ ∀ l ∈ r,l.1 ∈ s.2.vars) ∧ r ∉ s.2 := by
  simp only [pool,List.mem_filter,BinaryCoreSummary.catalog_spec,CNF.mem_distinctVars]
  exact and_congr_right fun _ => by
    simpa only [Bool.not_eq_true',Bool.eq_false_iff] using
      not_congr (List.contains_iff_mem (as := s.2) (a := r))

theorem pool_size (s : Mixed) :
    let n := s.2.distinctVars.length
    (pool s).length ≤ 1 + 2*n + 4*n^2 := by
  dsimp only
  rw [← BinaryCoreSummary.catalog_length s.2.distinctVars]
  exact List.length_filter_le _ _

theorem round_sublist (p : Plan) (known : CNF Nat) : (round p known).Sublist p.1 :=
  List.filter_sublist

theorem round_carries {p : Plan} {known : CNF Nat} (sub : known.Sublist p.1) :
    known.Sublist (round p known) := by
  apply List.sublist_filter_iff.mpr
  exact ⟨known,sub,(List.filter_eq_self.mpr fun _ used =>
    Bool.or_eq_true_iff.mpr (.inl (List.contains_iff_mem.mpr used))).symm⟩

theorem round_strict {p : Plan} {known : CNF Nat} (sub : known.Sublist p.1)
    (changed : round p known ≠ known) : known.length < (round p known).length :=
  Nat.lt_of_not_ge fun le => changed ((round_carries sub).eq_of_length_le le).symm

theorem run_sublist (p : Plan) (n : Nat) : (run p n).Sublist p.1 := by
  cases n with
  | zero => exact List.nil_sublist _
  | succ n =>
    rw [run,Function.iterate_succ_apply']
    exact round_sublist _ _

theorem run_grows (p : Plan) {n m : Nat} (le : n ≤ m) : (run p n).Sublist (run p m) := by
  induction le with
  | refl => exact List.Sublist.refl _
  | @step j _ prev =>
    apply prev.trans
    change (run p j).Sublist ((round p)^[j+1] [])
    rw [Function.iterate_succ_apply']
    exact round_carries (run_sublist p j)

private theorem fixed_after (p : Plan) (n : Nat) (known : CNF Nat) (sub : known.Sublist p.1)
    (bound : p.1.length ≤ known.length + n) : round p ((round p)^[n] known) = (round p)^[n] known := by
  induction n generalizing known with
  | zero =>
    change round p known = known
    have small := (round_sublist p known).length_le
    exact ((round_carries sub).eq_of_length_le (by omega)).symm
  | succ n ih =>
    by_cases same : round p known = known
    · simpa only [Function.iterate_fixed same] using same
    · have more := round_strict sub same
      rw [Function.iterate_succ_apply]
      exact ih _ (round_sublist _ _) (by omega)

def Stopped (p : Plan) (st : Loop) : Prop :=
  st.1 = false → round p st.2 = st.2

attribute [local irreducible] round in
theorem tick_stopped (p : Plan) (st : Loop) (known : Stopped p st) : Stopped p (tick p st) := by
  cases active : st.1
  · exact (by simpa [tick,active] using known)
  · unfold Stopped
    simp only [tick,active,ite_true]
    intro remains
    have fixed : round p st.2 = st.2 := bne_eq_false_iff_eq.mp remains
    exact congrArg (round p) fixed

theorem tick_projects {p : Plan} {st : Loop} (known : Stopped p st) : (tick p st).2 = round p st.2 := by
  cases active : st.1
  · exact (by simpa [tick,active] using (known active).symm)
  · simp [tick,active]

theorem drive_projects (p : Plan) (n : Nat) (st : Loop) (known : Stopped p st) :
    ((tick p)^[n] st).2 = (round p)^[n] st.2 := by
  induction n generalizing st with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,
      ih _ (tick_stopped p st known),tick_projects known]

theorem close_eq_run (p : Plan) : close p = run p p.1.length :=
  drive_projects p p.1.length (true,[]) (by simp [Stopped])

theorem close_fixed (p : Plan) : round p (close p) = close p := by
  rw [close_eq_run]
  exact fixed_after p p.1.length [] (List.nil_sublist _) (by simp)

theorem augment_width {s : Mixed} (thin : Binary s.2) {known : CNF Nat} (sub : known ⊆ pool s) :
    Binary (augment s known).2 := by
  intro r used
  rcases List.mem_append.mp used with old | new
  · exact thin r old
  · exact ((pool_iff s r).mp (sub new)).1.1

theorem augment_scope {s : Mixed} {known : CNF Nat} (sub : known ⊆ pool s) :
    (augment s known).2.vars ⊆ s.2.vars := by
  intro v hv
  obtain ⟨r,used,b,inRow⟩ := CNF.mem_vars.mp hv
  rcases List.mem_append.mp used with old | new
  · exact CNF.mem_vars.mpr ⟨r,old,b,inRow⟩
  · exact ((pool_iff s r).mp (sub new)).1.2 (v,b) inRow

theorem grounded_scope (s : Mixed) : (Ground.ground s).2.vars ⊆ s.2.vars := by
  have source {l : Literal Nat} (used : l ∈ Ground.learned s) : l.1 ∈ s.2.vars := by
    let binary := s.2.filter AffineBinaryAbsorption.binary
    have thin : Binary binary := fun r hr => decide_eq_true_eq.mp (List.mem_filter.mp hr).2
    have inside := ((Ground.learn_exact thin l).mp used).1
    obtain ⟨r,hr,t,hl⟩ := CNF.mem_vars.mp inside
    exact CNF.mem_vars.mpr ⟨r,(List.mem_filter.mp hr).1,t,hl⟩
  intro v hv
  obtain ⟨r,used,b,lit⟩ := CNF.mem_vars.mp hv
  change r ∈ ProjectedPins.units (Ground.learned s) ++ s.2.restrictList (Ground.learned s) at used
  rcases List.mem_append.mp used with pinned | rest
  · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp pinned
    have same : (v,b) = l := List.mem_singleton.mp lit
    have label : v = l.1 := congrArg Prod.fst same
    exact label.symm ▸ source hl
  · have active : v ∈ (s.2.restrictList (Ground.learned s)).vars :=
      CNF.mem_vars.mpr ⟨r,rest,b,lit⟩
    exact List.mem_toFinset.mp ((Finset.mem_sdiff.mp
      (CNF.vars_restrictList_subset s.2 (Ground.learned s) (List.mem_toFinset.mpr active))).1)

theorem readouts_covered {s : Mixed} {known : CNF Nat} (sub : known ⊆ pool s) :
    readouts s known ⊆ s.2 ++ pool s := by
  intro r used
  by_cases present : r ∈ s.2
  · exact List.mem_append_left _ present
  · apply List.mem_append_right _
    refine (pool_iff s r).mpr ⟨⟨Feedback.learned_width r used,?_⟩,present⟩
    intro l hl
    exact augment_scope sub (grounded_scope _ (Feedback.learned_original_names used hl))

theorem close_exhausts (s : Mixed) :
    readouts s (close (plan s)) ⊆ s.2 ++ close (plan s) := by
  intro r seen
  have sub : (close (plan s)).Sublist (pool s) := close_eq_run (plan s) ▸ run_sublist (plan s) _
  rcases List.mem_append.mp (readouts_covered sub.subset seen) with base | inPool
  · exact List.mem_append_left _ base
  · apply List.mem_append_right _
    rw [← close_fixed (plan s)]
    exact List.mem_filter.mpr ⟨inPool,Bool.or_eq_true_iff.mpr (.inr (List.contains_iff_mem.mpr seen))⟩

theorem round_sound {s : Mixed} (thin : Binary s.2) {known : CNF Nat} (sub : known ⊆ pool s)
    {a : Nat → Bool} (base : s.1.Holds a ∧ s.2.eval a = true) (saved : known.eval a = true) :
    (round (plan s) known).eval a = true := by
  have expanded : (augment s known).1.Holds a ∧ (augment s known).2.eval a = true := by
    simpa [augment,CNF.eval_append,base.2,saved] using base.1
  obtain ⟨affine,body⟩ := (Ground.ground_exact (augment s known) a).mpr expanded
  have add := Feedback.learned_sound (Ground.rewrite_binary (augment_width thin sub) _) affine body
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  rcases Bool.or_eq_true_iff.mp (List.mem_filter.mp hr).2 with old | new
  · exact (CNF.eval_eq_true_iff ..).mp saved r (List.contains_iff_mem.mp old)
  · exact (CNF.eval_eq_true_iff ..).mp add r (List.contains_iff_mem.mp new)

theorem run_sound {s : Mixed} (thin : Binary s.2) {a : Nat → Bool}
    (base : s.1.Holds a ∧ s.2.eval a = true) (n : Nat) : (run (plan s) n).eval a = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run,Function.iterate_succ_apply']
    exact round_sound thin (run_sublist ..).subset base ih

def reduced (s : Mixed) : Mixed := Ground.ground (augment s (close (plan s)))

theorem reduced_exact {s : Mixed} (thin : Binary s.2) (a : Nat → Bool) :
    (reduced s).1.Holds a ∧ (reduced s).2.eval a = true ↔ s.1.Holds a ∧ s.2.eval a = true := by
  rw [reduced,Ground.ground_exact,augment,CNF.eval_append,Bool.and_eq_true,close_eq_run]
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,run_sound thin h _⟩⟩

def mixed (s : Mixed) : Option Bool :=
  if s.2.all AffineBinaryAbsorption.binary then Zones.attempt 1 4 (reduced s) else none

theorem mixed_exact {s : Mixed} {b : Bool} (result : mixed s = some b) :
    b = true ↔ Satisfiable s := by
  unfold mixed at result
  split at result
  · rename_i all
    have thin : Binary s.2 := fun r used => decide_eq_true_eq.mp (List.all_eq_true.mp all r used)
    exact (Zones.attempt_exact result).trans (exists_congr (reduced_exact thin))
  · contradiction

def primary (s : State) : Option Bool := mixed (Ownership.localize s)

theorem primary_exact {s : State} {b : Bool} (result : primary s = some b) :
    b = true ↔ ∃ a,Satisfies s a :=
  (mixed_exact result).trans (Ownership.prepare_sat s)

def solveState (s : State) : Option Bool :=
  (Selectors.primary s).orElse fun _ =>
    (Feedback.primary s).orElse fun _ =>
      (primary s).orElse fun _ => (Ownership.primary s).orElse fun _ => RowValues.solveState s

theorem solve_state_exact {s : State} {b : Bool} (result : solveState s = some b) :
    b = true ↔ ∃ a,Satisfies s a := by
  cases old : Selectors.primary s with
  | some v => exact Selectors.primary_exact (by simpa [solveState,old] using result)
  | none =>
    cases once : Feedback.primary s with
    | some v => exact Feedback.primary_exact (by simpa [solveState,old,once] using result)
    | none =>
      cases found : primary s with
      | some v => exact primary_exact (by simpa [solveState,old,once,found] using result)
      | none =>
        exact Feedback.solve_state_exact (by simpa [solveState,Feedback.solveState,old,once,found] using result)

theorem solve_state_preserves {s : State} {b : Bool} (before : Feedback.solveState s = some b) :
    solveState s = some b := by
  cases old : Selectors.primary s with
  | some v => simpa [solveState,Feedback.solveState,old] using before
  | none =>
    cases once : Feedback.primary s with
    | some v => simpa [solveState,Feedback.solveState,old,once] using before
    | none =>
      cases found : primary s with
      | none => simpa [solveState,Feedback.solveState,old,once,found] using before
      | some v =>
        have same : v = b :=
          Bool.eq_iff_iff.mpr ((primary_exact found).trans (Feedback.solve_state_exact before).symm)
        simp [solveState,old,once,found,same]

def solveBoard (qs : ChoicesList) : Option Bool := solveState (Contextual.close qs)

theorem solve_board_exact {qs : ChoicesList} {b : Bool} (got : solveBoard qs = some b) :
    b = true ↔ ∃ a,Models qs a :=
  (solve_state_exact got).trans (exists_congr (close_exact qs))

theorem solve_board_preserves {qs : ChoicesList} {b : Bool} (before : Feedback.solveBoard qs = some b) :
    solveBoard qs = some b := solve_state_preserves before

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues.Selectors.Ownership.Feedback.Saturation
