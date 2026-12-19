import ResidualSeedAutarkyCompactBoundaryTables

namespace CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables

open Cslib.Logic.PL
open TwoTerminal (Names localRows)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate
open GuardedRegions (collectAll collected)

set_option maxRecDepth 22800
set_option maxHeartbeats 6200000

abbrev Route := List Tile × Names

def scopes (q : Query) (parts : List Names) : Scope.Scopes :=
  (q.2.map (fun v => [v])) ++ (guard q).map clauseNames ++
    parts.map (fun s => Symbolic.scope (localRows q.1 s) q.2)

def order (ss : Scope.Scopes) : Option Names :=
  (Order.schedule 3 ss).orElse fun _ => Order.Held.schedule 3 ss

theorem order_valid {ss : Scope.Scopes} {ps : Names} (h : order ss = some ps) :
    Order.Blocks.Schedules 3 ss ps := by
  cases first : Order.schedule 3 ss with
  | none => exact Order.Held.schedule_valid (by simpa only [order,first,Option.orElse_none] using h)
  | some xs =>
    have eq : xs = ps := Option.some.inj (by simpa only [order,first,Option.orElse_some] using h)
    exact eq ▸ Order.Blocks.schedule_valid first

/-- Check the interaction scopes and fix an elimination order before compiling any local words. -/
def prepare (q : Query) (parts : List Names) : Option Route :=
  let ss := scopes q parts
  if ss.all (fun s => decide (s.length ≤ 3)) then
    (order ss).bind fun ps =>
      (collectAll (parts.map (region q))).map fun rs => (assembled q rs,ps)
  else none

def compile (q : Query) : Option Route := prepare q (regions q)

def reach (r : Route) (v : Nat) : Bool :=
  (Order.answer 0 3 r.2 (network r.1 v)).getD false

def attempt (f : CNF Nat) : Option Route := compile (f,Symbolic.repeated f)

private theorem region_scope {q : Query} {s : Names} {t : Tile} (ready : region q s = some t) :
    t.1 = Symbolic.scope (localRows q.1 s) q.2 := by
  unfold region at ready
  dsimp only at ready
  split at ready
  · obtain ⟨bs,_,rfl⟩ := Option.map_eq_some_iff.mp ready
    rfl
  · contradiction

private theorem packed_scopes (q : Query) (ss : List Names) {rs : List Tile}
    (made : collectAll (ss.map (region q)) = some rs) :
    rs.map Prod.fst = ss.map (fun s => Symbolic.scope (localRows q.1 s) q.2) := by
  have all : ((ss.map (region q)).all Option.isSome) = true := by
    apply List.all_eq_true.mpr
    exact (collected made).1
  have mapped : (ss.map (region q)).filterMap id = rs := by
    simp only [collectAll,all,ite_true,Option.some.injEq] at made
    exact made
  rw [← mapped]
  clear made mapped rs
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    have test : (region q s).isSome = true ∧ ((ss.map (region q)).all Option.isSome) = true :=
      by simpa only [List.map_cons,List.all_cons,Bool.and_eq_true] using all
    obtain ⟨first,chosen⟩ := Option.isSome_iff_exists.mp test.1
    simp only [List.map_cons,List.filterMap_cons,chosen,id_eq,region_scope chosen]
    exact congrArg (fun tail => Symbolic.scope (localRows q.1 s) q.2 :: tail) (ih test.2)

theorem shape_same (q : Query) (ss : List Names) {rs : List Tile}
    (made : collectAll (ss.map (region q)) = some rs) (v : Nat) :
    Scope.erase (network (assembled q rs) v) = scopes q ss := by
  simp only [same_scopes,assembled,scopes,List.map_append,List.map_map,Function.comp_def,
    carrier,clauseTile,packed_scopes q ss made]

theorem compile_exact {q : Query} {r : Route} (found : compile q = some r) (v : Nat) :
    reach r v = true ↔ ∃ a : Nat → Bool,q.1.eval a = true ∧ a v = true := by
  change (if (scopes q (regions q)).all (fun s => decide (s.length ≤ 3)) then
    (order (scopes q (regions q))).bind fun ps =>
      (collectAll ((regions q).map (region q))).map fun rs => (assembled q rs,ps)
    else none) = some r at found
  split at found
  · rename_i fits
    obtain ⟨ps,checked,rest⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨rs,made,rfl⟩ := Option.map_eq_some_iff.mp rest
    have guardWidth (row : Clause Nat) (hr : row ∈ guard q) : (clauseNames row).length ≤ 3 :=
      of_decide_eq_true (List.all_eq_true.mp fits _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_map_of_mem hr))))
    obtain ⟨b,answered⟩ := (order_valid checked).answer (limit := 0) (shape_same q (regions q) made v)
    have exactAnswer := (Order.answer_exact answered).trans (network_exact guardWidth made v)
    simpa only [reach,answered,Option.getD_some] using exactAnswer
  · contradiction

theorem attempt_exact {f : CNF Nat} {r : Route} (found : attempt f = some r) (v : Nat) :
    reach r v = true ↔ ∃ a : Nat → Bool,f.eval a = true ∧ a v = true :=
  compile_exact found v

#print axioms order_valid
#print axioms shape_same
#print axioms compile_exact
#print axioms attempt_exact

end CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables
