import ResidualConditionalHornPortConflict

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 19500
set_option maxHeartbeats 2800000

def choosePin (f : Rows) (pins : List Lit) (v : Nat) : Lit :=
  (v,probe f ((v,false)::pins) == some false)

def pinStep (f : Rows) (pins : List Lit) (v : Nat) : List Lit :=
  choosePin f pins v :: pins

def assignmentTrail (f : Rows) : List Lit :=
  f.distinctVars.foldl (pinStep f) []

def positiveNames (pins : List Lit) : Names := (pins.filter Prod.snd).map Prod.fst

def modelSearch (f : Rows) : Option Names :=
  let selected := positiveNames (assignmentTrail f)
  if f.eval selected.contains then some selected else none

theorem model_search_sound {f : Rows} {chosen : Names} (hit : modelSearch f = some chosen) :
    f.eval chosen.contains = true := by
  simp only [modelSearch] at hit
  split at hit
  next pass =>
    obtain rfl := (Option.some.inj hit).symm
    exact pass
  next => contradiction

theorem trail_names (f : Rows) (scan : Names) (init : List Lit) :
    (scan.foldl (pinStep f) init).map Prod.fst = scan.reverse ++ init.map Prod.fst := by
  induction scan generalizing init with
  | nil => rfl
  | cons v scan ih =>
    rw [List.foldl_cons,ih,List.reverse_cons,List.append_assoc]
    rfl

private theorem pin_step_feasible {f : Rows} (width : WidthThree f) (fit : Fits 2 f)
    {pins : List Lit} {v : Nat} (distinct : (v :: pins.map Prod.fst).Nodup)
    (live : Feasible f pins) : Feasible f (pinStep f pins v) := by
  have ready := all_port_queries_decide width fit ((v,false)::pins)
  change (probe f ((v,false)::pins)).isSome = true at ready
  cases answer : probe f ((v,false)::pins) with
  | none => simp [answer] at ready
  | some b =>
    have law := probe_exact (pins := (v,false)::pins) width distinct answer
    cases b with
    | false =>
      obtain ⟨a,fixes,model⟩ := live
      have on : a v = true := Bool.eq_true_of_not_eq_false (fun off =>
        Bool.noConfusion (law.mpr ⟨a,List.forall_mem_cons.mpr ⟨off,fixes⟩,model⟩))
      simpa [pinStep,choosePin,answer] using
        (show Feasible f ((v,true)::pins) from ⟨a,List.forall_mem_cons.mpr ⟨on,fixes⟩,model⟩)
    | true =>
      have possible : Feasible f ((v,false)::pins) := law.mp rfl
      simpa [pinStep,choosePin,answer] using possible

private theorem scan_feasible {f : Rows} (width : WidthThree f) (fit : Fits 2 f)
    (scan : Names) {pins : List Lit} (distinct : (scan ++ pins.map Prod.fst).Nodup)
    (live : Feasible f pins) : Feasible f (scan.foldl (pinStep f) pins) := by
  induction scan generalizing pins with
  | nil => exact live
  | cons v scan ih =>
    have scope : (v :: pins.map Prod.fst).Nodup := distinct.sublist
      ((List.sublist_append_right (l₁ := scan) (l₂ := pins.map Prod.fst)).cons_cons v)
    have remains : (scan ++ (pinStep f pins v).map Prod.fst).Nodup := by
      change (scan ++ v :: pins.map Prod.fst).Nodup
      exact (List.perm_middle (a := v) (l₁ := scan) (l₂ := pins.map Prod.fst)).nodup_iff.mpr distinct
    exact ih remains (pin_step_feasible width fit scope live)

private theorem read_positive {pins : List Lit} {a : Nat → Bool}
    (keeps : ∀ l ∈ pins,a l.1 = l.2) {v : Nat} (source : v ∈ pins.map Prod.fst) :
    (positiveNames pins).contains v = a v := by
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem]
  constructor
  · intro hit
    obtain ⟨l,yes,rfl⟩ := List.mem_map.mp hit
    exact (keeps l (List.mem_filter.mp yes).1).trans (List.mem_filter.mp yes).2
  · intro on
    obtain ⟨l,seen,rfl⟩ := List.mem_map.mp source
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨seen,(keeps l seen).symm.trans on⟩)

theorem model_search_total {f : Rows} (width : WidthThree f) (fit : Fits 2 f)
    (sat : f.Satisfiable) : ∃ chosen,modelSearch f = some chosen := by
  have start : Feasible f [] := by
    obtain ⟨a,model⟩ := sat
    exact ⟨a,by simp,model⟩
  have unique : (f.distinctVars ++ ([] : List Lit).map Prod.fst).Nodup := by
    simpa using CNF.nodup_distinctVars f
  obtain ⟨a,keeps,model⟩ := scan_feasible width fit f.distinctVars unique start
  let selected := positiveNames (assignmentTrail f)
  have eval : f.eval selected.contains = true := by
    rw [CNF.eval_congr (τ := a) (fun v seen => ?_)]
    · exact model
    · apply read_positive keeps
      change v ∈ (assignmentTrail f).map Prod.fst
      rw [assignmentTrail,trail_names,List.map_nil,List.append_nil,List.mem_reverse]
      exact CNF.mem_distinctVars.mpr seen
  exact ⟨selected,by simp [modelSearch,selected,eval]⟩

/-- Outer absence means no decision, and inner absence means a verified refutation. -/
def candidate (f : Rows) : Option (Option Names) :=
  if decideRegion f == some false then some none else (modelSearch f).map some

theorem candidate_sat {f : Rows} {chosen : Names} (hit : candidate f = some (some chosen)) :
    f.eval chosen.contains = true := by
  simp only [candidate] at hit
  split at hit
  next => cases hit
  next =>
    obtain ⟨v,found,same⟩ := Option.map_eq_some_iff.mp hit
    exact (Option.some.inj same) ▸ model_search_sound found

theorem candidate_unsat {f : Rows} (width : WidthThree f) (hit : candidate f = some none) :
    ¬ f.Satisfiable := by
  simp only [candidate] at hit
  split at hit
  next no =>
    exact fun sat => Bool.noConfusion ((decide_region_exact width (beq_iff_eq.mp no)).mpr sat)
  next =>
    obtain ⟨_,_,bad⟩ := Option.map_eq_some_iff.mp hit
    contradiction

theorem candidate_total {f : Rows} (width : WidthThree f) (fit : Fits 2 f) :
    (candidate f).isSome = true := by
  cases answer : decideRegion f with
  | none =>
    have ready := region_decides_of_fits width fit
    simp [answer] at ready
  | some b =>
    cases b with
    | false => simp [candidate,answer]
    | true =>
      obtain ⟨v,chosen⟩ := model_search_total width fit ((decide_region_exact width answer).mp rfl)
      simp [candidate,answer,chosen]

#print axioms trail_names
#print axioms model_search_sound
#print axioms model_search_total
#print axioms candidate_sat
#print axioms candidate_unsat
#print axioms candidate_total

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback
