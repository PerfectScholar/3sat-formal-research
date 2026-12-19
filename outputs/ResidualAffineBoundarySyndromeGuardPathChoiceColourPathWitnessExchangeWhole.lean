import ResidualAffineBoundarySyndromeGuardPathChoiceColourPathWitnessExchangeSweep
import ResidualAffineBoundarySyndromeGuardPathChoiceColourPathWitnessExchangeDeficitNative

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Witness.Exchange

open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 1400000
set_option maxRecDepth 4900

def unmatched (q : Query) (old : Picks) : List Nat :=
  (List.range q.2.length).filter (fun r => !((old.map Prod.fst).contains r))

theorem mem_unmatched {q : Query} {old : Picks} {r : Nat} :
    r ∈ unmatched q old ↔ r < q.2.length ∧ r ∉ old.map Prod.fst := by
  simp [unmatched]

def fullCut (q : Query) (old : Picks) : List Nat :=
  let missing := unmatched q old
  if missing.isEmpty then [] else missing ++ (sharedBasis q old).map Prod.fst

def reduceAll (q : Query) : Query :=
  restrictRows q (fullCut q (sweep q))

theorem satRows_range (q : Query) : SatRows q (List.range q.2.length) ↔ Satisfiable q := by
  constructor
  · rintro ⟨a,ha,models⟩
    refine ⟨a,ha,fun t ht => ?_⟩
    obtain ⟨i,room,rfl⟩ := List.mem_iff_getElem.mp ht
    simpa only [List.getD_eq_getElem q.2 [] room] using models i (List.mem_range.mpr room)
  · rintro ⟨a,ha,models⟩
    refine ⟨a,ha,fun i hi => ?_⟩
    have room := List.mem_range.mp hi
    rw [List.getD_eq_getElem q.2 [] room]
    exact models _ (List.getElem_mem room)

private theorem shared_cut_controls {q : Query} (ambient : XORSAT.Satisfiable q.1)
    {r : Nat} (missing : r ∈ unmatched q (sweep q)) :
    ∀ i ∈ r :: (sharedBasis q (sweep q)).map Prod.fst,∀ p ∈ choices q i,
      free q.1 (rowsAt q (sharedBasis q (sweep q))) (equationAt q p) = false := by
  obtain ⟨used,fresh⟩ := mem_unmatched.mp missing
  have selected := (sweep_state ambient).selected
  have controls := cut_controls ambient selected.independent (sweep_no_route ambient used fresh)
  simpa only [cutRows,cutBasis_shared fresh] using controls

theorem fullCut_controls {q : Query} (ambient : XORSAT.Satisfiable q.1) :
    ∀ i ∈ fullCut q (sweep q),∀ p ∈ choices q i,
      free q.1 (rowsAt q (sharedBasis q (sweep q))) (equationAt q p) = false := by
  cases missing : unmatched q (sweep q) with
  | nil => simp [fullCut,missing]
  | cons root rest =>
    intro i inside p used
    have joined : i ∈ unmatched q (sweep q) ++ (sharedBasis q (sweep q)).map Prod.fst := by
      simpa [fullCut,missing] using inside
    rcases List.mem_append.mp joined with missed | retained
    · exact shared_cut_controls ambient missed i List.mem_cons_self p used
    · have rootMissed : root ∈ unmatched q (sweep q) := by rw [missing]; exact List.mem_cons_self
      exact shared_cut_controls ambient rootMissed i (List.mem_cons_of_mem _ retained) p used

theorem fullCut_range {q : Query} (ambient : XORSAT.Satisfiable q.1) :
    fullCut q (sweep q) ⊆ List.range q.2.length := by
  have state := sweep_state ambient
  intro i used
  cases missing : unmatched q (sweep q) with
  | nil => simp [fullCut,missing] at used
  | cons root rest =>
    have joined : i ∈ unmatched q (sweep q) ++ (sharedBasis q (sweep q)).map Prod.fst := by
      simpa [fullCut,missing] using used
    rcases List.mem_append.mp joined with omitted | retained
    · exact List.mem_range.mpr (mem_unmatched.mp omitted).1
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp retained
      exact state.seen (List.mem_map_of_mem (List.mem_filter.mp hp).1)

theorem fullCut_distinct {q : Query} (ambient : XORSAT.Satisfiable q.1) :
    (fullCut q (sweep q)).Nodup := by
  cases missing : unmatched q (sweep q) with
  | nil => simp [fullCut,missing]
  | cons root rest =>
    have first : (unmatched q (sweep q)).Nodup := List.nodup_range.filter _
    have old := (sweep_state ambient).selected.distinct
    have second : (((sharedBasis q (sweep q)).map Prod.fst)).Nodup :=
      old.sublist ((List.filter_sublist ..).map _)
    have separate (i : Nat) (hi : i ∈ unmatched q (sweep q))
        (j : Nat) (hj : j ∈ (sharedBasis q (sweep q)).map Prod.fst) : i ≠ j := by
      rintro rfl
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hj
      exact (mem_unmatched.mp hi).2 (List.mem_map_of_mem (List.mem_filter.mp hp).1)
    have unique := List.nodup_append.mpr ⟨first,second,separate⟩
    simpa [fullCut,missing] using unique

theorem fullCut_deficit {q : Query} (ambient : XORSAT.Satisfiable q.1)
    (missing : unmatched q (sweep q) ≠ []) :
    RankDeficit q (fullCut q (sweep q)) (rowsAt q (sharedBasis q (sweep q))) ∧
      (fullCut q (sweep q)).length =
        (unmatched q (sweep q)).length + (rowsAt q (sharedBasis q (sweep q))).length := by
  cases found : unmatched q (sweep q) with
  | nil => exact (missing found).elim
  | cons r rest =>
    have count : (fullCut q (sweep q)).length =
        (r :: rest).length + (rowsAt q (sharedBasis q (sweep q))).length := by
      simp [fullCut,found,rowsAt,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    have pos : 0 < (r :: rest).length := by simp
    exact ⟨⟨fullCut_distinct ambient,by omega,fullCut_controls ambient⟩,count⟩

theorem fullCut_exact {q : Query} (ambient : XORSAT.Satisfiable q.1) :
    SatRows q (fullCut q (sweep q)) ↔ SatRows q (List.range q.2.length) := by
  have state := sweep_state ambient
  cases missing : unmatched q (sweep q) with
  | nil =>
    have no : fullCut q (sweep q) = [] := by simp [fullCut,missing]
    rw [no]
    refine retained_rows_exact (basis := []) state.selected (by simp) (by simp) ?_ (by simp)
    intro i used _
    have covered : i ∈ (sweep q).map Prod.fst := by
      by_contra h
      have hit := (mem_unmatched (q := q)).mpr ⟨List.mem_range.mp used,h⟩
      simp [missing] at hit
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp covered
    exact ⟨p,hp,rfl,by simp⟩
  | cons root rest =>
    refine retained_rows_exact (basis := sharedBasis q (sweep q)) state.selected
      (List.filter_sublist ..).subset (fullCut_range ambient) ?_ (fun _ => fullCut_controls ambient)
    intro i used outside
    have cover : i ∈ (sweep q).map Prod.fst := by
      by_contra h
      have hit := (mem_unmatched (q := q)).mpr ⟨List.mem_range.mp used,h⟩
      apply outside
      simpa [fullCut,missing] using
        List.mem_append_left ((sharedBasis q (sweep q)).map Prod.fst) hit
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp cover
    refine ⟨p,hp,rfl,fun retained => outside ?_⟩
    simpa [fullCut,missing] using
      List.mem_append_right (unmatched q (sweep q)) (List.mem_map_of_mem (f := Prod.fst) retained)

theorem reduceAll_exact (q : Query) : Satisfiable (reduceAll q) ↔ Satisfiable q := by
  rw [reduceAll,restrictRows_exact,← satRows_range]
  by_cases ambient : XORSAT.Satisfiable q.1
  · exact fullCut_exact ambient
  · constructor <;> rintro ⟨a,ha,_⟩ <;> exact (ambient ⟨a,ha⟩).elim

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Witness.Exchange
