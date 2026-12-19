import ResidualCyclicWindowAffineDirectedCapacityBorrowedCachedReachableSynthesisDominance

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins

set_option maxRecDepth 18000
set_option maxHeartbeats 850000

def ready (o : PinOracle) (ps : List Plan) : Bool :=
  ps.all fun q => ps.all (Reachable.together o q)

def conflictWith (o : PinOracle) (ps : List Plan) (q : Plan) : Option (Plan × Plan) :=
  (ps.find? fun r => !Reachable.together o q r).map fun r => (q,r)

def firstConflict (o : PinOracle) (ps : List Plan) : Option (Plan × Plan) :=
  ps.findSome? (conflictWith o ps)

def survivors (ps : List Plan) (t : Clause Nat) : List Plan :=
  ps.filter fun q => target q != t

def attempt (o : PinOracle) (ps : List Plan) (q : Plan) : Option (List Plan) :=
  let kept := survivors ps (target q)
  if ready o kept then some kept else none

/-- A single-target omission must meet the very first failed pair. Only
its endpoints can repair that failure without changing the saved plans. -/
def select (o : PinOracle) (ps : List Plan) : Option (List Plan) :=
  (firstConflict o ps).elim (some ps) fun pair =>
    (attempt o ps pair.1).orElse fun _ => attempt o ps pair.2

theorem ready_exact (o : PinOracle) (ps : List Plan) :
    ready o ps = true ↔ ∀ q ∈ ps, ∀ r ∈ ps, Reachable.together o q r = true := by
  simp only [ready,List.all_eq_true]

theorem first_conflict_none (o : PinOracle) (ps : List Plan) :
    firstConflict o ps = none ↔ ready o ps = true := by
  rw [ready_exact]
  simp only [firstConflict,List.findSome?_eq_none_iff,conflictWith,Option.map_eq_none_iff]
  constructor
  · intro no q hq r hr
    have ok := List.find?_eq_none.mp (no q hq) r hr
    simpa using ok
  · intro checked q hq
    apply List.find?_eq_none.mpr
    intro r hr
    simp [checked q hq r hr]

theorem first_conflict_sound {o : PinOracle} {ps : List Plan} {q r : Plan}
    (found : firstConflict o ps = some (q,r)) :
    q ∈ ps ∧ r ∈ ps ∧ Reachable.together o q r = false := by
  obtain ⟨u,hu,h⟩ := List.exists_of_findSome?_eq_some found
  obtain ⟨v,run,eq⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact ⟨hu,List.mem_of_find?_eq_some run,by simpa using (List.find?_some run)⟩

theorem survivors_subset (ps : List Plan) (t : Clause Nat) : survivors ps t ⊆ ps :=
  fun _ h => (List.mem_filter.mp h).1

private theorem attempt_success {o : PinOracle} {ps qs : List Plan} {q : Plan}
    (found : attempt o ps q = some qs) : qs = survivors ps (target q) ∧ ready o qs = true := by
  unfold attempt at found
  by_cases accepted : ready o (survivors ps (target q)) = true
  · have shape : survivors ps (target q) = qs := Option.some.inj (by simpa only [accepted,ite_true] using found)
    exact ⟨shape.symm,shape ▸ accepted⟩
  · simp [accepted] at found

theorem selected_is_compatible_subset {o : PinOracle} {ps qs : List Plan}
    (found : select o ps = some qs) :
    (qs = ps ∨ ∃ t ∈ ps.map target, qs = survivors ps t) ∧ ready o qs = true := by
  cases scan : firstConflict o ps with
  | none =>
    have shape : ps = qs := Option.some.inj (by simpa only [select,scan,Option.elim_none] using found)
    exact ⟨Or.inl shape.symm,shape ▸ (first_conflict_none o ps).mp scan⟩
  | some hit =>
    obtain ⟨q,r⟩ := hit
    obtain ⟨hq,hr,_⟩ := first_conflict_sound scan
    simp only [select,scan,Option.elim_some] at found
    cases first : attempt o ps q with
    | none =>
      have result : attempt o ps r = some qs := by simpa only [first,Option.orElse_none] using found
      obtain ⟨shape,ok⟩ := attempt_success result
      exact ⟨Or.inr ⟨_,List.mem_map_of_mem hr,shape⟩,ok⟩
    | some out =>
      have result : attempt o ps q = some qs := first.trans (by simpa only [first,Option.orElse_some] using found)
      obtain ⟨shape,ok⟩ := attempt_success result
      exact ⟨Or.inr ⟨_,List.mem_map_of_mem hq,shape⟩,ok⟩

theorem select_exact (o : PinOracle) (ps : List Plan) :
    (∃ qs, select o ps = some qs) ↔
      ready o ps = true ∨ ∃ t ∈ ps.map target, ready o (survivors ps t) = true := by
  constructor
  · rintro ⟨qs,found⟩
    obtain ⟨same | ⟨t,used,same⟩,compatible⟩ := selected_is_compatible_subset found
    · exact Or.inl (same ▸ compatible)
    · exact Or.inr ⟨t,used,same ▸ compatible⟩
  · intro allowed
    cases scan : firstConflict o ps with
    | none => exact ⟨ps,by simp [select,scan]⟩
    | some hit =>
      obtain ⟨q,r⟩ := hit
      obtain ⟨hq,hr,bad⟩ := first_conflict_sound scan
      have failed : ¬ ready o ps = true := fun yes => by
        have chk := (ready_exact o ps).mp yes q hq r hr
        rw [bad] at chk
        contradiction
      obtain ⟨t,_,works⟩ := allowed.resolve_left failed
      have touches : target q = t ∨ target r = t := by
        by_contra important
        have keptQ : q ∈ survivors ps t := List.mem_filter.mpr ⟨hq,bne_iff_ne.mpr (fun eq => important (Or.inl eq))⟩
        have keptR : r ∈ survivors ps t := List.mem_filter.mpr ⟨hr,bne_iff_ne.mpr (fun eq => important (Or.inr eq))⟩
        have ok := (ready_exact o _).mp works q keptQ r keptR
        rw [bad] at ok
        contradiction
      rcases touches with qIs | rIs
      · have hit : attempt o ps q = some (survivors ps t) := by simp [attempt,qIs,works]
        exact ⟨survivors ps t,by simp [select,scan,hit]⟩
      · have hit : attempt o ps r = some (survivors ps t) := by simp [attempt,rIs,works]
        cases before : attempt o ps q with
        | none => exact ⟨survivors ps t,by simp [select,scan,before,hit]⟩
        | some earlier => exact ⟨earlier,by simp [select,scan,before]⟩

def rescue (o : PinOracle) (ms : CNF Nat) : Option (CNF Nat) :=
  (select o (Cached.plans (Cached.prepare o ms))).map clauses

def projectRows (o : PinOracle) (ms : CNF Nat) : Option (CNF Nat) :=
  (Dominance.projectRows o ms).orElse fun _ => rescue o ms

theorem keeps_prior_projection {o : PinOracle} {ms extra : CNF Nat}
    (hit : Dominance.projectRows o ms = some extra) : projectRows o ms = some extra := by
  simp [projectRows,hit]

theorem rescue_sound {f ms extra : CNF Nat} (thin : Binary f) (pin : Lit)
    (made : rescue (GuardImplicationTable.build f,pin) ms = some extra)
    {a : Nat → Bool} (body : f.eval a = true) (onPin : pin.eval a = true) (demands : ms.eval a = true) :
    (f ++ [pin] :: extra).Satisfiable ∧ Binary ([pin] :: extra) := by
  let o := (GuardImplicationTable.build f,pin)
  let ps := Cached.plans (Cached.prepare o ms)
  obtain ⟨qs,selected,rfl⟩ := Option.map_eq_some_iff.mp made
  have selected' : select o ps = some qs := selected
  obtain ⟨shape,ok⟩ := selected_is_compatible_subset selected'
  have subset : qs ⊆ ps := by
    rcases shape with rfl | ⟨t,_,rfl⟩
    · exact List.Subset.refl _
    · exact survivors_subset ps t
  have original {q : Plan} (used : q ∈ qs) : q ∈ Borrowed.plans (Borrowed.prepare (pinned f pin) ms) :=
    (Synthesis.source_preparation thin pin ms).2 ▸ subset used
  exact Synthesis.projection_from_valid thin pin body onPin demands qs
    (fun _ used => Synthesis.source_plan_valid (original used))
    (fun _ _ hq hr => Synthesis.source_plan_same (original hq) (original hr)) ok

theorem projection_sound {f ms extra : CNF Nat} (thin : Binary f) (pin : Lit)
    (made : projectRows (GuardImplicationTable.build f,pin) ms = some extra)
    {a : Nat → Bool} (body : f.eval a = true) (onPin : pin.eval a = true) (demands : ms.eval a = true) :
    (f ++ [pin] :: extra).Satisfiable ∧ Binary ([pin] :: extra) := by
  cases prior : Dominance.projectRows (GuardImplicationTable.build f,pin) ms with
  | none =>
    exact rescue_sound thin pin (by simpa only [projectRows,prior,Option.orElse_none] using made) body onPin demands
  | some b =>
    exact Dominance.projection_sound thin pin (by simpa only [projectRows,prior,Option.orElse_some] using made)
      body onPin demands

#print axioms first_conflict_none
#print axioms first_conflict_sound
#print axioms selected_is_compatible_subset
#print axioms select_exact
#print axioms keeps_prior_projection
#print axioms rescue_sound
#print axioms projection_sound

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission
