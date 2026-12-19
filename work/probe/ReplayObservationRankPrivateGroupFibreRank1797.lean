import ResidualAffineObservationRankPrivateGroupFibreRank

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.PrivateRank.Replay

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineClauseVolume (Query)
open AffineRelativeBasis (holds_append)
open AffineTriangularPivots (cold_exact)
open PrivateGroupMass (directions)
open Phases (Input)

set_option maxHeartbeats 5600000
set_option maxRecDepth 21500

private def column (i : Nat) : Clause Nat := [(0,true),(1,true),(i+3,true)]

private def group (n : Nat) (safe : Bool) : CNF Nat :=
  (List.range n).map column ++ [[(0,false),(1,!safe),(2,true)]]

private def exterior (g : CNF Nat) : List Nat := g.distinctVars.filter (· != 0)

private def input (n : Nat) (safe : Bool) : Input :=
  (([],exterior (group n safe)),group n safe)

private def query (n : Nat) (safe : Bool) : Query :=
  let g := group n safe
  ([],g ++ (exterior g).map fun v => [(v,true)])

private theorem scope_zero (n : Nat) (safe : Bool) : 0 ∈ (group n safe).distinctVars := by
  apply CNF.mem_distinctVars.mpr
  exact CNF.mem_vars.mpr ⟨_,List.mem_append_right _ (List.mem_singleton_self _),false,List.mem_cons_self⟩

private theorem scope_column (n : Nat) (safe : Bool) {i : Nat} (hi : i < n) :
    i+3 ∈ (group n safe).distinctVars := by
  apply CNF.mem_distinctVars.mpr
  exact CNF.mem_vars.mpr ⟨column i,
    List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.mpr hi)),true,by simp [column]⟩

theorem private_rank_one (n : Nat) (safe : Bool) : (frame (input n safe)).2.length = 1 := by
  let g := group n safe
  let ns := exterior g
  let H := directions [] ns
  have empty (a : Assignment) : AffineSystem.Holds ([] : Equations) a := fun _ h => (List.not_mem_nil h).elim
  have homogeneousEmpty (a : Assignment) : (homogeneous ([] : Equations)).Holds a := empty a
  have live : XORSAT.Satisfiable H :=
    ⟨fun _ => false,(holds_append ..).mpr ⟨(cold_exact ..).mpr (fun _ _ => rfl),homogeneousEmpty _⟩⟩
  have fixed (a : Assignment) (base : H.Holds a) (v : Nat) (seen : v ∈ g.distinctVars) (nz : v ≠ 0) :
      a v = false :=
    (cold_exact ..).mp ((holds_append ..).mp base).1 v
      (List.mem_filter.mpr ⟨seen,by simpa using nz⟩)
  have upper : (cutBasis H g.distinctVars).length ≤ [0].length := by
    apply cutBasis_minimal live
    intro a b ha hb same v seen
    by_cases hz : v = 0
    · subst v
      exact same 0 (List.mem_singleton_self 0)
    · exact (fixed a ha v seen hz).trans (fixed b hb v seen hz).symm
  have inside : [0] ⊆ g.distinctVars := by
    intro v hv
    have eq : v = 0 := List.mem_singleton.mp hv
    subst v
    exact scope_zero n safe
  have realizes (wanted : Assignment) : ∃ d, H.Holds d ∧ ∀ v ∈ ([0] : List Nat), d v = wanted v := by
    let d : Assignment := fun v => if v = 0 then wanted v else false
    refine ⟨d,(holds_append ..).mpr ⟨(cold_exact ..).mpr ?_,homogeneousEmpty d⟩,?_⟩
    · intro v hv
      have no := (List.mem_filter.mp hv).2
      simp [d,show v ≠ 0 from by simpa using no]
    · intro v hv
      simp [d,List.mem_singleton.mp hv]
  have lower := free_length_le_rank (by simp) inside realizes
  exact Nat.le_antisymm upper lower

theorem exterior_rank_grows (n : Nat) (safe : Bool) :
    n ≤ rank [] (exterior (group n safe)) := by
  let readings := (List.range n).map (·+3)
  have length : readings.length = n := by simp [readings]
  have injective : Function.Injective (fun i : Nat => i+3) := fun a b h => Nat.add_right_cancel h
  have nodup : readings.Nodup := List.nodup_range.map injective
  have inside : readings ⊆ exterior (group n safe) := by
    intro v seen
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp seen
    exact List.mem_filter.mpr ⟨scope_column n safe (List.mem_range.mp hi),by simp⟩
  have realizes (wanted : Assignment) : ∃ a, AffineSystem.Holds ([] : Equations) a ∧
      ∀ v ∈ readings, a v = wanted v :=
    ⟨wanted,fun _ h => (List.not_mem_nil h).elim,fun _ _ => rfl⟩
  simpa only [length] using free_length_le_rank nodup inside realizes

theorem old_scope_is_unbounded (cap n : Nat) (safe : Bool) (larger : cap < n) :
    Phases.Quotient.decideBlock cap (input n safe) = none := by
  have rankOut := exterior_rank_grows n safe
  have broad : XORSAT.Satisfiable ([] : Equations) := ⟨fun _ => false,fun _ h => (List.not_mem_nil h).elim⟩
  have sub : exterior (group n safe) ⊆ (group n safe).distinctVars := fun _ h => (List.mem_filter.mp h).1
  have rankTotal := rankOut.trans (rank_mono_scope [] broad sub)
  have tooWide : ¬ (Phases.basis (input n safe)).length ≤ cap := by
    intro fit
    exact (Nat.not_le_of_gt larger) (rankTotal.trans fit)
  simp [Phases.Quotient.decideBlock,tooWide]

theorem thirteen_clauses_two_private_words :
    (group 12 true).length = 13 ∧ rank [] (exterior (group 12 true)) = 14 ∧
    (frame (input 12 true)).2.length = 1 ∧ (tests 1 (frame (input 12 true))).length = 2 := by
  decide +kernel

theorem both_verdicts :
    decideBlock 1 (input 12 true) = some false ∧ decideBlock 1 (input 12 false) = some true ∧
    decideBlock 0 (input 12 true) = none := by
  decide +kernel

theorem actual_offer :
    offer 1 (query 12 true) (group 12 true) =
      some ([],(exterior (group 12 true)).map fun v => [(v,true)]) := by
  have outside : (PrivateGroupMass.remainder (query 12 true).2 (group 12 true)).distinctVars =
      exterior (group 12 true) := by decide +kernel
  have drop : (PrivateGroupMass.dropGroup (query 12 true) (group 12 true) ==
      ([],(exterior (group 12 true)).map fun v => [(v,true)])) = true := by decide +kernel
  have good : eligible 1 (query 12 true) (group 12 true) = true := by
    unfold eligible
    rw [outside]
    exact beq_iff_eq.mpr both_verdicts.1
  simp [offer,good,beq_iff_eq.mp drop]

end CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.PrivateRank.Replay

