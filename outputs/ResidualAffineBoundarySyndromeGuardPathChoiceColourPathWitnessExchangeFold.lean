import ResidualAffineBoundarySyndromeGuardPathChoiceColourPathWitnessExchangePreserves

/-! Lift the checked augmentation to the executable fold. -/
namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Witness.Exchange

open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 1300000
set_option maxRecDepth 4650

structure Selection (q : Query) (ps : Picks) : Prop where
  inCatalog : ∀ p ∈ ps,p ∈ catalog q
  distinct : (ps.map Prod.fst).Nodup
  independent : Witness.independent q.1 (rowsAt q ps) = true

theorem emptySelection (q : Query) : Selection q [] := by
  exact ⟨by simp,by simp,rfl⟩

theorem step_selection {q : Query} {old out : Picks} {r : Nat}
    (entry : Selection q old) (hit : augment q old r = some out) :
    Selection q out ∧ ∀ t,t ∈ out.map Prod.fst ↔ t = r ∨ t ∈ old.map Prod.fst := by
  have recovered := (Option.filter_eq_some_iff.mp hit).1
  obtain ⟨inCatalog,distinct,shape⟩ := replaceAlong_rows entry.inCatalog entry.distinct recovered
  exact ⟨⟨inCatalog,distinct,(augment_limits hit).2.2⟩,shape⟩

private theorem fold_none (q : Query) (indices : List Nat) : indices.foldl (tick q) none = none := by
  induction indices with
  | nil => rfl
  | cons r rest ih => exact ih

theorem fold_selection {q : Query} {old out : Picks} {indices : List Nat}
    (entry : Selection q old) (hit : indices.foldl (tick q) (some old) = some out) :
    Selection q out ∧ ∀ t,t ∈ out.map Prod.fst ↔ t ∈ indices ∨ t ∈ old.map Prod.fst := by
  induction indices generalizing old with
  | nil =>
    simp only [List.foldl_nil,Option.some.injEq] at hit
    subst out
    exact ⟨entry,by simp⟩
  | cons r rest ih =>
    simp only [List.foldl_cons,tick,Option.bind_some] at hit
    cases augmented : augment q old r with
    | none => simp [augmented,fold_none] at hit
    | some next =>
      rw [augmented] at hit
      obtain ⟨selected,stepRows⟩ := step_selection entry augmented
      obtain ⟨result,restRows⟩ := ih selected hit
      refine ⟨result,fun t => ?_⟩
      rw [restRows,stepRows,List.mem_cons]
      tauto

theorem build_selection {q : Query} {out : Picks} (hit : build q = some out) :
    Selection q out ∧ ∀ r,r ∈ out.map Prod.fst ↔ r < q.2.length := by
  obtain ⟨valid,rows⟩ := fold_selection (emptySelection q) hit
  exact ⟨valid,fun r => by simpa using rows r⟩

private theorem picked_offer {q : Query} {p : Pick} (found : p ∈ catalog q) :
    equationAt q p ∈ offers (q.2.getD p.1 []) := by
  obtain ⟨r,_,occurs⟩ := List.mem_flatMap.mp found
  obtain ⟨i,inside,rfl⟩ := List.mem_map.mp occurs
  have hi : i < (offers (q.2.getD r [])).length := by
    simpa [offers,denial] using List.mem_range.mp inside
  unfold equationAt
  rw [List.getD_eq_getElem (offers (q.2.getD r [])) _ hi]
  exact List.getElem_mem hi

theorem build_verified {q : Query} {out : Picks} (hit : build q = some out) :
    verified q out = true := by
  obtain ⟨valid,rows⟩ := build_selection hit
  apply Bool.and_eq_true_iff.mpr
  refine ⟨valid.independent,(covers_exact ..).mpr ?_⟩
  intro track used
  obtain ⟨r,room,get⟩ := List.mem_iff_getElem.mp used
  obtain ⟨p,hp,id⟩ := List.mem_map.mp ((rows r).mpr room)
  have offered := picked_offer (valid.inCatalog p hp)
  rw [id,List.getD_eq_getElem q.2 [] room,get] at offered
  exact ⟨equationAt q p,offered,List.mem_map_of_mem hp⟩

theorem certificate_iff_build {q : Query} (ambient : XORSAT.Satisfiable q.1) :
    certificate q = true ↔ ∃ out,build q = some out := by
  have positive := (XORSAT.solve_eq_true_iff _).mpr ambient
  cases found : build q with
  | none => simp [certificate,positive,found]
  | some out => simp [certificate,positive,found,build_verified found]

/-- On a consistent background, the first unsuccessful insertion has a valid
    independent prefix and genuinely lacks a route in the constructed graph. -/
theorem fold_first_failure {q : Query} {old : Picks} {indices : List Nat}
    (ambient : XORSAT.Satisfiable q.1) (entry : Selection q old)
    (hit : indices.foldl (tick q) (some old) = none) :
    ∃ before r after selected,
      indices = before ++ r :: after ∧ before.foldl (tick q) (some old) = some selected ∧
      Selection q selected ∧ ¬ ∃ n,CanReach (edges q selected r) n r := by
  induction indices generalizing old with
  | nil => simp at hit
  | cons r rest ih =>
    simp only [List.foldl_cons,tick,Option.bind_some] at hit
    cases aug : augment q old r with
    | none =>
      refine ⟨[],r,rest,old,rfl,rfl,entry,?_⟩
      intro possible
      obtain ⟨p,yes⟩ := (augment_reachable ambient entry.independent entry.inCatalog entry.distinct).mpr possible
      rw [aug] at yes
      contradiction
    | some next =>
      rw [aug] at hit
      obtain ⟨new,_⟩ := step_selection entry aug
      obtain ⟨before,bad,after,selected,shape,state,valid,blocked⟩ := ih new hit
      exact ⟨r::before,bad,after,selected,by simp [shape],
        by simpa [tick,aug] using state,valid,blocked⟩

theorem build_first_failure {q : Query} (ambient : XORSAT.Satisfiable q.1) (hit : build q = none) :
    ∃ before r after selected,
      List.range q.2.length = before ++ r :: after ∧ before.foldl (tick q) (some []) = some selected ∧
      Selection q selected ∧ (∀ t,t ∈ selected.map Prod.fst ↔ t ∈ before) ∧
      ¬ ∃ n,CanReach (edges q selected r) n r := by
  obtain ⟨before,r,after,ps,partition,first,valid,blocked⟩ := fold_first_failure ambient (emptySelection q) hit
  obtain ⟨_,rows⟩ := fold_selection (emptySelection q) first
  exact ⟨before,r,after,ps,partition,first,valid,fun t => by simpa using rows t,blocked⟩

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Witness.Exchange
