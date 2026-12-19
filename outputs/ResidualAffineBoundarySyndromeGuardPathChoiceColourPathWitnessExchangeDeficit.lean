import ResidualAffineBoundarySyndromeGuardPathChoiceColourPathWitnessExchangeDual
import ResidualAffineBoundarySyndromeGuardPathChoiceColourPathWitnessExchangeFold

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Witness.Exchange

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)

set_option maxHeartbeats 1450000
set_option maxRecDepth 4900

def cutBasis (q : Query) (old : Picks) (r : Nat) : Picks :=
  let seen := close (edges q old r)
  old.filter (fun p => !known seen p.1)

def cutRows (q : Query) (old : Picks) (r : Nat) : List Nat :=
  r :: (cutBasis q old r).map Prod.fst

structure RankDeficit (q : Query) (indices : List Nat) (rows : Equations) : Prop where
  distinct : indices.Nodup
  fewer : rows.length < indices.length
  controlled : ∀ i ∈ indices, ∀ p ∈ choices q i,free q.1 rows (equationAt q p) = false

theorem choices_source {q : Query} {r : Nat} {p : Pick} (used : p ∈ choices q r) :
    p.1 = r := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp used
  rfl

theorem catalog_choice {q : Query} {p : Pick} (used : p ∈ catalog q) :
    p ∈ choices q p.1 := by
  obtain ⟨r,_,choice⟩ := List.mem_flatMap.mp used
  simpa only [choices_source choice] using choice

private theorem only_if_terminal {q : Query} {old : Picks} {r : Nat} {p : Pick}
    (offer : Offered q old r p) (unmarked : known (close (edges q old r)) p.1 = false) :
    free q.1 (rowsAt q old) (equationAt q p) = false := by
  apply Bool.eq_false_iff.mpr
  intro would
  have route : CanReach (edges q old r) 1 p.1 :=
    .inr ⟨(p,none),terminal_edge.mpr ⟨offer,would⟩,rfl,True.intro⟩
  have marked := (close_all_routes _ _).mpr ⟨1,route⟩
  rw [unmarked] at marked
  contradiction

private theorem only_if_exchange {q : Query} {old : Picks} {r : Nat} {p s : Pick} {j : Nat}
    (offer : Offered q old r p) (unmarked : known (close (edges q old r)) p.1 = false)
    (slot : old[j]? = some s) (marked : known (close (edges q old r)) s.1 = true) :
    free q.1 (rowsAt q (old.eraseIdx j)) (equationAt q p) = false := by
  apply Bool.eq_false_iff.mpr
  intro would
  obtain ⟨n,rest⟩ := (close_all_routes _ _).mp marked
  have edge := hop_edge.mpr ⟨offer,only_if_terminal offer unmarked,s,j,slot,rfl,would⟩
  have route : CanReach (edges q old r) (n+1) p.1 := .inr ⟨(p,some s.1),edge,rfl,rest⟩
  have yes := (close_all_routes _ _).mpr ⟨n+1,route⟩
  rw [unmarked] at yes
  contradiction

/-- The cut contains the new row and every old row with no route to a terminal.
    On this cut, all offered equations depend only on the selected old cut rows. -/
theorem cut_controls {q : Query} {old : Picks} {r : Nat}
    (ambient : XORSAT.Satisfiable q.1) (indep : independent q.1 (rowsAt q old) = true)
    (noRoute : known (close (edges q old r)) r = false) :
    ∀ i ∈ cutRows q old r, ∀ p ∈ choices q i,free q.1 (rowsAt q (cutBasis q old r)) (equationAt q p) = false := by
  intro i inside p used
  let seen := close (edges q old r)
  have choice := choices_source used
  have offerAndUnmarked : Offered q old r p ∧ known seen p.1 = false := by
    rw [choice]
    rcases List.mem_cons.mp inside with same | older
    · exact ⟨.inl (same ▸ used),same.symm ▸ noRoute⟩
    · obtain ⟨s,chosen,rfl⟩ := List.mem_map.mp older
      have ⟨was,flag⟩ := List.mem_filter.mp chosen
      exact ⟨.inr ⟨s,was,used⟩,by simpa only [Bool.not_eq_true'] using flag⟩
  obtain ⟨offer,unmarked⟩ := offerAndUnmarked
  let es := rowsAt q old
  let slot (j : Fin es.length) : Fin old.length := ⟨j.val,by simpa [es,rowsAt] using j.isLt⟩
  let keep (j : Fin es.length) : Prop := known seen old[(slot j).val].1 = false
  have all : Universal q.1 es := (independence_exact ..).mpr ⟨ambient,indep⟩
  refine blocked_after_omissions all keep (fun j kept => ?_) (only_if_terminal offer unmarked)
    (fun j gone => ?_)
  · have retained : old[(slot j).val] ∈ cutBasis q old r := List.mem_filter.mpr
      ⟨List.getElem_mem (slot j).isLt,by simpa only [Bool.not_eq_true'] using kept⟩
    simpa [es,rowsAt,slot] using List.mem_map_of_mem (f := equationAt q) retained
  · have yes : known seen old[(slot j).val].1 = true := Bool.eq_true_of_not_eq_false gone
    have chosen : old[j.val]? = some old[(slot j).val] :=
      List.getElem?_eq_some_iff.mpr ⟨(slot j).isLt,rfl⟩
    simpa [es,rowsAt,List.eraseIdx_map] using only_if_exchange offer unmarked chosen yes

theorem actual_deficit {q : Query} {old : Picks} {r : Nat}
    (ambient : XORSAT.Satisfiable q.1) (current : Selection q old)
    (fresh : r ∉ old.map Prod.fst) (noRoute : known (close (edges q old r)) r = false) :
    RankDeficit q (cutRows q old r) (rowsAt q (cutBasis q old r)) := by
  have front : ((cutBasis q old r).map Prod.fst).Sublist (old.map Prod.fst) :=
    (List.filter_sublist ..).map _
  refine ⟨List.nodup_cons.mpr ⟨fun used => fresh (front.subset used),current.distinct.sublist front⟩,
    ?_,cut_controls ambient current.independent noRoute⟩
  simp [cutRows,rowsAt]

/-- A rank-deficient collection rejects every independent representative
    selection covering it, even if selections use different occurrences. -/
theorem deficit_excludes {q : Query} {indices : List Nat} {rows : Equations}
    (ambient : XORSAT.Satisfiable q.1) (deficit : RankDeficit q indices rows)
    {other : Picks} (valid : Selection q other) (covers : indices ⊆ other.map Prod.fst) : False := by
  let picked := other.filter (fun p => indices.contains p.1)
  have universal : Universal q.1 (rowsAt q picked) :=
    universal_sublist ((List.filter_sublist ..).map _)
      ((independence_exact ..).mpr ⟨ambient,valid.independent⟩)
  have lo : indices.length ≤ (picked.map Prod.fst).length := by
    refine deficit.distinct.length_le_of_subset ?_
    intro i used
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (covers used)
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hp,List.contains_iff_mem.mpr used⟩)
  have hi : (rowsAt q picked).length ≤ rows.length := by
    apply controlled_length universal
    intro e used
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp used
    obtain ⟨old,inside⟩ := List.mem_filter.mp hp
    exact deficit.controlled p.1 (List.contains_iff_mem.mp inside) p (catalog_choice (valid.inCatalog p old))
  simp only [List.length_map,rowsAt] at lo hi
  have gap := deficit.fewer
  omega

theorem first_failure_deficit {q : Query} (ambient : XORSAT.Satisfiable q.1) (failed : build q = none) :
    ∃ indices rows,RankDeficit q indices rows ∧ indices ⊆ List.range q.2.length := by
  obtain ⟨before,r,after,old,partition,_,selected,prior,blocked⟩ := build_first_failure ambient failed
  have all : (before ++ r :: after).Nodup := by rw [← partition]; exact List.nodup_range
  have fresh : r ∉ old.map Prod.fst := fun used =>
    (List.nodup_append.mp all).2.2 r ((prior r).mp used) r (by simp) rfl
  have noRoute : known (close (edges q old r)) r = false := Bool.eq_false_iff.mpr
    (fun h => blocked ((close_all_routes _ _).mp h))
  refine ⟨cutRows q old r,rowsAt q (cutBasis q old r),actual_deficit ambient selected fresh noRoute,?_⟩
  intro i hi
  rw [partition]
  rcases List.mem_cons.mp hi with same | oldUsed
  · subst i
    exact List.mem_append_right _ (by simp)
  · obtain ⟨p,select,rfl⟩ := List.mem_map.mp oldUsed
    have inOld : p ∈ old := (List.mem_filter.mp select).1
    exact List.mem_append_left _ ((prior p.1).mp (List.mem_map_of_mem inOld))

theorem build_complete_for_selection {q : Query} (ambient : XORSAT.Satisfiable q.1) :
    (∃ out,build q = some out) ↔ ∃ other,Selection q other ∧ ∀ i < q.2.length,i ∈ other.map Prod.fst := by
  constructor
  · rintro ⟨out,hit⟩
    obtain ⟨valid,complete⟩ := build_selection hit
    exact ⟨out,valid,fun i hi => (complete i).mpr hi⟩
  · rintro ⟨other,valid,full⟩
    cases got : build q with
    | some out => exact ⟨out,rfl⟩
    | none =>
      obtain ⟨indices,rows,deficit,subset⟩ := first_failure_deficit ambient got
      exact (deficit_excludes ambient deficit valid (fun _ used =>
        full _ (List.mem_range.mp (subset used)))).elim

theorem certificate_complete_for_selection {q : Query} (ambient : XORSAT.Satisfiable q.1) :
    certificate q = true ↔ ∃ other,Selection q other ∧ ∀ i < q.2.length,i ∈ other.map Prod.fst :=
  (certificate_iff_build ambient).trans (build_complete_for_selection ambient)


def SatRows (q : Query) (indices : List Nat) : Prop :=
  ∃ a : Cofactor.Assignment,q.1.Holds a ∧ ∀ i ∈ indices,keeps a (q.2.getD i []) = true

private theorem choice_offers {q : Query} {i : Nat} {p : Pick} (used : p ∈ choices q i) :
    equationAt q p ∈ offers (q.2.getD i []) := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp used
  have bound : j < (offers (q.2.getD i [])).length := by
    simpa [offers,denial] using List.mem_range.mp hj
  unfold equationAt
  rw [List.getD_eq_getElem (offers (q.2.getD i [])) _ bound]
  exact List.getElem_mem bound

private theorem offers_choice {q : Query} {i : Nat} {e : AffineRows.Eqn}
    (used : e ∈ offers (q.2.getD i [])) :
    ∃ p ∈ choices q i,equationAt q p = e := by
  obtain ⟨j,bound,eq⟩ := List.mem_iff_getElem.mp used
  have hj : j < (q.2.getD i []).length := by simpa [offers,denial] using bound
  refine ⟨(i,j),List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩,?_⟩
  unfold equationAt
  rwa [List.getD_eq_getElem (offers (q.2.getD i [])) _ bound]

/-- Restore one selected witness for each deleted row while preserving the
    readings on all retained rows. -/
theorem retained_rows_exact {q : Query} {old basis : Picks} {kept all : List Nat}
    (selected : Selection q old) (subBasis : basis ⊆ old) (subset : kept ⊆ all)
    (restores : ∀ i ∈ all, i ∉ kept → ∃ p ∈ old,p.1 = i ∧ p ∉ basis)
    (controls : XORSAT.Satisfiable q.1 → ∀ i ∈ kept, ∀ p ∈ choices q i,
      free q.1 (rowsAt q basis) (equationAt q p) = false) : SatRows q kept ↔ SatRows q all := by
  constructor
  · rintro ⟨a,ha,cutModel⟩
    let bit (p : Pick) := if basis.contains p then parity (equationAt q p) a else (equationAt q p).rhs
    have univ := (independence_exact ..).mpr ⟨⟨a,ha⟩,selected.independent⟩
    obtain ⟨b,hb,reads⟩ := univ (old.map bit) (by simp [rowsAt])
    have each : ∀ p ∈ old,parity (equationAt q p) b = bit p :=
      List.map_eq_map_iff.mp (by simpa [values,rowsAt,List.map_map,Function.comp_def] using reads)
    have retainedSame : ∀ e ∈ rowsAt q basis,parity e a = parity e b := by
      intro e he
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
      symm
      exact (each p (subBasis hp)).trans (by simp [bit,hp])
    refine ⟨b,hb,?_⟩
    intro i used
    by_cases inside : i ∈ kept
    · obtain ⟨e,inOffers,holds⟩ := (offers_exact ..).mp (cutModel i inside)
      obtain ⟨p,loc,rfl⟩ := offers_choice inOffers
      have controlled := controls ⟨a,ha⟩ i inside p loc
      have agree := controlled_agreement controlled ha hb retainedSame
      exact (offers_exact ..).mpr ⟨equationAt q p,inOffers,agree.symm.trans holds⟩
    · obtain ⟨p,hp,rfl,outside⟩ := restores i used inside
      have occurs := catalog_choice (selected.inCatalog p hp)
      have holds : (equationAt q p).Holds b := by
        change parity (equationAt q p) b = (equationAt q p).rhs
        exact (each p hp).trans (by simp [bit,outside])
      exact (offers_exact ..).mpr ⟨equationAt q p,choice_offers occurs,holds⟩
  · rintro ⟨a,ha,allModel⟩
    exact ⟨a,ha,fun i hi => allModel i (subset hi)⟩

/-- At a failed insertion, deleting the marked old rows preserves satisfiability
    of the old prefix together with the new row. -/
theorem cut_preserves_prefix {q : Query} {old : Picks} {r : Nat}
    (selected : Selection q old) (noRoute : known (close (edges q old r)) r = false) :
    SatRows q (cutRows q old r) ↔ SatRows q (r :: old.map Prod.fst) := by
  refine retained_rows_exact selected (List.filter_sublist ..).subset ?_ ?_
    (fun ambient => cut_controls ambient selected.independent noRoute)
  · intro i hi
    rcases List.mem_cons.mp hi with same | retained
    · exact List.mem_cons.mpr (.inl same)
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp retained
      have prior : p ∈ old := (List.mem_filter.mp hp).1
      exact List.mem_cons_of_mem _ (List.mem_map_of_mem prior)
  · intro i used inside
    have prior : i ∈ old.map Prod.fst :=
      (List.mem_cons.mp used).resolve_left (fun same => inside (same.symm ▸ List.mem_cons_self))
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp prior
    exact ⟨p,hp,rfl,fun there => inside (List.mem_cons_of_mem _ (List.mem_map_of_mem there))⟩

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Witness.Exchange
