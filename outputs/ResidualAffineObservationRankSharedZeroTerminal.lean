import ResidualAffineObservationRankSharedModelTerminal

/-! At zero cut width and zero local rank, acceptance forces every affine model
    to satisfy the clauses. Strictly stronger clause semantics yield a terminal. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared

open Cslib.Logic.PL Cslib.Complexity
open AffineClauseVolume (Query Satisfiable)
open Cofactor (Assignment)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open CanonicalResidual.PinSummary.ExteriorScope
open TwoTerminal (mem_local)

set_option maxHeartbeats 2450000
set_option maxRecDepth 15000

def BoardImpliesBody (q : Query) : Prop := ∀ a : Assignment, q.1.Holds a → q.2.eval a = true

private theorem collect_true_replies {rs : List (Option Bool)} (hit : GuardFactor.collect rs = some true) :
    ∀ x ∈ rs, x = some true := by
  by_cases bad : rs.any (· == some false) = true
  · simp [GuardFactor.collect,bad] at hit
  · by_cases good : rs.all (· == some true) = true
    · exact fun x hx => beq_iff_eq.mp (List.all_eq_true.mp good x hx)
    · simp [GuardFactor.collect,bad,good] at hit

theorem board_implies_of_pieces {q : Query} (impl : ∀ p ∈ Components.pieces q,BoardImpliesBody p) :
    BoardImpliesBody q := by
  intro a model
  let trimmed := Components.tidy q
  let normalized := Joint.normalized (observed trimmed)
  have each (p : Query) (used : p ∈ Joint.split normalized) : p.2.eval a = true :=
    impl p used a (pieces_keep_board model used)
  have trimmedModel : trimmed.2.eval a = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    cases r with
    | nil =>
      have here : ([] : Clause Nat) ∈ (Joint.nullary normalized).2 := List.mem_filter.mpr ⟨hr,rfl⟩
      exact (CNF.eval_eq_true_iff ..).mp (each _ List.mem_cons_self) [] here
    | cons l ls =>
      have scaffold : l.1 ∈ (Joint.scaffold normalized).vars := CNF.mem_vars.mpr
        ⟨l::ls,List.mem_append_left _ hr,l.2,List.mem_cons_self⟩
      obtain ⟨g,hg,loc⟩ := Joint.groups_cover normalized scaffold
      have listed : Joint.packet normalized g ∈ Joint.split normalized :=
        List.mem_cons_of_mem _ (List.mem_map_of_mem hg)
      have localRow : l::ls ∈ (Joint.packet normalized g).2 :=
        mem_local.mpr ⟨hr,l,List.mem_cons_self,loc⟩
      exact (CNF.eval_eq_true_iff ..).mp (each _ listed) _ localRow
  exact (Components.tidy_eval q a model).symm.trans trimmedModel

private theorem rank_zero_true {q : Query} (hit : AffineObservationRank.solve 0 q = some true) :
    BoardImpliesBody q := by
  have fit : (coordinates q).length ≤ 0 :=
    AffineObservationRank.solve_available.mp (by rw [hit]; rfl)
  have zero := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero fit)
  obtain ⟨w,hF,hC⟩ := (AffineObservationRank.solve_exact hit).mp rfl
  intro a ha
  have same := coordinates_determine q a w ha hF (by simp [zero])
  exact (CNF.eval_congr (fun v hv => same v (CNF.mem_distinctVars.mpr hv))).trans hC

private theorem pieces_zero_true {q : Query} (hit : Components.solve 0 q = some true) :
    BoardImpliesBody q := by
  apply board_implies_of_pieces
  intro p hp
  have all := collect_true_replies hit
  exact rank_zero_true (all _ (List.mem_map_of_mem hp))

private theorem search_zero_true {q : Query} (hit : search 0 0 q = some true) :
    BoardImpliesBody q := by
  obtain ⟨cut,listed,out⟩ := List.exists_of_findSome?_eq_some hit
  have empty := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (catalogue_exact.mp listed).1)
  subst cut
  have single : inspect 0 0 q [] = Components.solve 0 q := by
    have h : cutBasis q.1 [] = [] := rfl
    rw [inspect,h]
    have word : ClosedComponentSqueeze.assignments 0 [] = [[]] := rfl
    rw [atBasis,ite_eq_left (by decide : ([] : List Nat).length ≤ 0),word]
    change Separator.somePhase [Components.solve 0 q] = _
    cases Components.solve 0 q with
    | none => rfl
    | some bit => cases bit <;> rfl
  exact pieces_zero_true (single ▸ out)

theorem zero_true_implies_body {q : Query} (hit : Conditioned.solve 0 0 q = some true) :
    BoardImpliesBody q := by
  apply board_implies_of_pieces
  intro p hp
  have all := collect_true_replies hit
  have answer : packetSolve 0 0 p = some true := all _ (List.mem_map_of_mem hp)
  cases prior : AffineObservationRank.solve 0 p with
  | none => exact search_zero_true (by simpa [packetSolve,prior] using answer)
  | some b =>
    have yes : b = true := by simpa [packetSolve,prior] using answer
    exact rank_zero_true (yes ▸ prior)

theorem choose_width_zero (q : Query) : choose 0 q = none := by
  cases hit : choose 0 q with
  | none => rfl
  | some plan =>
    have cert := choose_sound hit
    exact (Nat.not_lt_of_ge cert.2.2.2.1 cert.2.2.1).elim

/-- The terminal is genuine even though the query has a satisfying model. -/
theorem zero_caps_terminal {q : Query} (yes : Satisfiable q)
    {a : Assignment} (affine : q.1.Holds a) (failed : q.2.eval a = false) :
    choose 0 q = none ∧ Conditioned.solve 0 0 q = none ∧ solve 0 0 q = none := by
  have old : Conditioned.solve 0 0 q = none := by
    cases out : Conditioned.solve 0 0 q with
    | none => rfl
    | some b =>
      have yesBit := (Conditioned.solve_exact out).mpr yes
      rw [yesBit] at out
      have imply := zero_true_implies_body out a affine
      rw [failed] at imply
      contradiction
  refine ⟨choose_width_zero q,old,?_⟩
  unfold solve
  cases h : observationRank q <;> simp [solveFuel,old,choose_width_zero q]

end CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared