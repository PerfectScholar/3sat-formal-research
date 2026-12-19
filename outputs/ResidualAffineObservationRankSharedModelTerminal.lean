import ResidualAffineObservationRankSharedTerminal

/-! Follow the phase of a specific satisfying assignment through a declined search. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared

open Cslib.Logic.PL Cslib.Complexity
open AffineClauseVolume (Query Satisfiable)
open Cofactor (Assignment)
open AffineRelativeBasis (holds_append)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open CanonicalResidual.PinSummary.ExteriorScope
open ClosedComponentSqueeze (assignments assignments_of_fits)
open ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge (mem_bitWords)

set_option maxHeartbeats 2400000
set_option maxRecDepth 15000

def QueryModel (q : Query) (a : Assignment) : Prop := q.1.Holds a ∧ q.2.eval a = true

theorem pieces_keep_board {q p : Query} {a : Assignment}
    (model : q.1.Holds a) (used : p ∈ Components.pieces q) : p.1.Holds a := by
  let trimmed := Components.tidy q
  have projected : (observed trimmed).1.Holds a :=
    (AffineRows.project_exact ..).mpr ⟨a,fun _ _ => rfl,model⟩
  have normalized : (Joint.normalized (observed trimmed)).1.Holds a :=
    (Readout.board_exact _ _).mpr projected
  have h : p ∈ Joint.split (Joint.normalized (observed trimmed)) := used
  intro e he
  rcases List.mem_cons.mp h with rfl | nonempty
  · exact normalized e (List.mem_filter.mp he).1
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp nonempty
    exact normalized e (List.mem_filter.mp he).1

theorem pieces_keep_model {q p : Query} {a : Assignment}
    (model : QueryModel q a) (used : p ∈ Components.pieces q) : QueryModel p a := by
  let trimmed := Components.tidy q
  have body : trimmed.2.eval a = true := (Components.tidy_eval q a model.1).trans model.2
  exact ⟨pieces_keep_board model.1 used,(CNF.eval_eq_true_iff ..).mpr fun r hr =>
    (CNF.eval_eq_true_iff ..).mp body r (Joint.packets_clause (q := trimmed) used hr)⟩

theorem key_model {ps : List Query} {p : Query} {a : Assignment} (used : p ∈ ps) :
    QueryModel (key (pool ps) p) a ↔ QueryModel p a := by
  simp only [QueryModel,AffineSystem.Holds,CNF.eval_eq_true_iff,key_board used,key_clause used]

theorem menus_keep_model {k : Nat} {q : Query} {cut : List Nat} {a : Assignment}
    (fit : rank q.1 cut ≤ k) (model : QueryModel q a) :
    ∃ ps ∈ menus k q cut, ∀ p ∈ ps, QueryModel p a := by
  let coords := cutBasis q.1 cut
  let word := coords.map a
  have length : word.length = coords.length := List.length_map _
  have used : word ∈ assignments k coords := by
    rw [assignments_of_fits fit]
    exact (mem_bitWords _ _).mpr length
  have pinned : (phaseBoard q coords word).Holds a :=
    (holds_append ..).mpr ⟨(phasePins_exact length a).mpr rfl,model.1⟩
  let rs := phasePackets q cut word
  let raw := rawMenus k q cut
  let p := pool raw.flatten
  have active : rs ∈ raw := List.mem_map_of_mem used
  refine ⟨rs.map (key p),List.mem_map_of_mem active,?_⟩
  intro child listed
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp listed
  have trueChild := pieces_keep_model (q := condition q coords word) ⟨pinned,model.2⟩ hr
  exact (key_model (List.mem_flatten.mpr ⟨rs,active,hr⟩)).mpr trueChild

private theorem collect_true_of_all (xs : List (Option Bool)) (yes : ∀ x ∈ xs, x = some true) :
    GuardFactor.collect xs = some true := by
  have all : xs.all (· == some true) = true :=
    List.all_eq_true.mpr (fun x used => beq_iff_eq.mpr (yes x used))
  have none : ¬ xs.any (· == some false) = true := by
    intro bad
    obtain ⟨x,hx,seen⟩ := List.any_eq_true.mp bad
    have equal := beq_iff_eq.mp seen
    rw [yes x hx] at equal
    contradiction
  simp [GuardFactor.collect,none,all]

/-- An undecided evaluator has an unanswered child in the specified satisfying phase. -/
theorem evaluate_none_model_child {answer : Query → Option Bool} {ms : Menus} {ps : List Query}
    {a : Assignment} (localPhase : ps ∈ ms) (model : ∀ p ∈ ps, QueryModel p a)
    (sound : ∀ p b, answer p = some b → (b = true ↔ Satisfiable p))
    (stall : evaluate answer ms = none) :
    ∃ p ∈ ps, answer p = none := by
  by_contra! all
  have answered (x : Option Bool) (used : x ∈ ps.map answer) : x = some true := by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp used
    cases got : answer p with
    | none => exact (all p hp got).elim
    | some v =>
      have eq := (sound p v got).mpr ⟨a,(model p hp).1,(model p hp).2⟩
      rw [eq]
  have phase := collect_true_of_all _ answered
  let replies := ms.map fun rs => GuardFactor.collect (rs.map answer)
  have accepted : replies.any (· == some true) = true :=
    List.any_eq_true.mpr ⟨_,List.mem_map_of_mem localPhase,beq_iff_eq.mpr phase⟩
  rw [evaluate_eq] at stall
  change Separator.somePhase replies = none at stall
  simp [Separator.somePhase,accepted] at stall

inductive ModelReachable (k : Nat) (root : Query) (a : Assignment) : Query → Prop where
  | initial : QueryModel root a → ModelReachable k root a root
  | child {q p : Query} {plan : Plan} {ps : List Query} :
    ModelReachable k root a q → choose k q = some plan → ps ∈ plan.2 →
    (∀ r ∈ ps, QueryModel r a) → p ∈ ps → ModelReachable k root a p

theorem modelReachable_model {k : Nat} {root p : Query} {a : Assignment}
    (path : ModelReachable k root a p) : QueryModel p a := by
  cases path with
  | initial model => exact model
  | child _ _ _ same used => exact same _ used

theorem ModelReachable.reachable {k : Nat} {root p : Query} {a : Assignment}
    (path : ModelReachable k root a p) : Reachable k root p := by
  induction path with
  | initial => exact .initial
  | child _ hit selected _ used ih =>
    exact .child ih hit (List.mem_dedup.mpr (List.mem_flatten.mpr ⟨_,selected,used⟩))

theorem solveFuel_none_model_terminal {k cap fuel : Nat} {root q : Query} {a : Assignment}
    (path : ModelReachable k root a q) (enough : observationRank q ≤ fuel)
    (stall : solveFuel k cap fuel q = none) :
    ∃ p, ModelReachable k root a p ∧ choose k p = none ∧ Conditioned.solve k cap p = none := by
  induction fuel generalizing q with
  | zero =>
    exact ⟨q,path,choose_none_of_rank_zero (Nat.eq_zero_of_le_zero enough),stall⟩
  | succ fuel ih =>
    cases old : Conditioned.solve k cap q with
    | some b => simp [solveFuel,old] at stall
    | none =>
      cases selected : choose k q with
      | none => exact ⟨q,path,selected,old⟩
      | some plan =>
        have cert := choose_sound selected
        obtain ⟨ps,hps,livePhase⟩ := menus_keep_model cert.2.2.2.1 (modelReachable_model path)
        have inPlan : ps ∈ plan.2 := cert.1.symm ▸ hps
        have out := stall
        simp only [solveFuel,old,selected,Option.orElse_none,Option.bind_some] at out
        obtain ⟨p,hp,unknown⟩ := evaluate_none_model_child inPlan livePhase
          (fun _ _ hit => solveFuel_exact hit) out
        have smaller := chosen_child_rank_lt selected (List.mem_dedup.mpr (List.mem_flatten.mpr ⟨ps,inPlan,hp⟩))
        exact ih (.child path selected inPlan livePhase hp) (by omega) unknown

theorem solve_none_model_terminal {k cap : Nat} {q : Query} {a : Assignment}
    (model : QueryModel q a) (stall : solve k cap q = none) :
    ∃ p, ModelReachable k q a p ∧ choose k p = none ∧ Conditioned.solve k cap p = none :=
  solveFuel_none_model_terminal (.initial model) (Nat.le_refl _) stall

end CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared