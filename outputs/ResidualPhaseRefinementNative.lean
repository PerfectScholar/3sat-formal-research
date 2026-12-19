import ResidualPhaseRefinement

/-! Binary-encoded cost of witness selection and refinement, relative to the local decider. -/
namespace CanonicalResidual.PhaseRefinement

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ParallelProjection (Presentation encPresentation)
open PhaseEnvelopes (Task tasks core block encTask)

abbrev encState := encPair encCNF (encList encTask)
abbrev encChoice := encSum encBool encTask

private abbrev encOld := encPair encCNF encCNF
private abbrev encPhase := encPair encBool encBool
private abbrev encRegion := encPair (encPair encNat encNat) (encList encNat)

theorem prepare_poly : ComputableInPolyTime prepare encPresentation encState := by
  let src := encPair encPresentation encOld
  let data := encPair src encTask
  let state := (fst src encTask).snd'
  let form := (fst src encTask).fst'.fst'
  let task := snd src encTask
  have compatible := PhaseEnvelopes.compatible_poly.comp (state.prod task)
  have verdict := PhaseEnvelopes.localAnswer_poly.comp (form.prod task)
  have unknown := beq verdict (const (none : Option Bool))
  have test : ComputableInPolyTime (fun x : (Presentation × PhaseEnvelopes.State) × Task =>
      pendingTest x.1.1.1 x.1.2 x.2) data encBool := by
    apply (compatible.ite unknown (const false)).of_enc_eq
    rintro ⟨⟨p,s⟩,t⟩
    change encBool (pendingTest p.1 s t) = encBool
      (if PhaseEnvelopes.compatible s t then PhaseEnvelopes.localAnswer p.1 t == none else false)
    cases h : PhaseEnvelopes.compatible s t <;> cases e : PhaseEnvelopes.localAnswer p.1 t <;> simp [pendingTest,h,e]
  have pending := filterWithInput (test := fun (p : Presentation × PhaseEnvelopes.State) t =>
      pendingTest p.1.1 p.2 t)
    (PhaseEnvelopes.tasks_poly.comp (fst encPresentation encOld)) test
  exact ((snd encPresentation encOld).fst'.prod pending).comp (id'.prod PhaseEnvelopes.run_poly)

private theorem selected_poly : ComputableInPolyTime (fun p : State × Task => selected p.1.1 p.2)
    (encPair encState encTask) encBool := by
  let f := (fst encState encTask).fst'
  let task := snd encState encTask
  let ends := task.fst'.fst'
  have x := TwoSAT.computableInPolyTime_assignment.comp (f.prod ends.fst')
  have y := TwoSAT.computableInPolyTime_assignment.comp (f.prod ends.snd')
  exact beq (x.prod y) task.snd'

theorem next_poly : ComputableInPolyTime next encState encChoice := by
  have found := findWithInput (test := fun (s : State) t => selected s.1 t)
    (snd encCNF (encList encTask)) selected_poly
  have sat := TwoSAT.computableInPolyTime_solve.comp (fst encCNF (encList encTask))
  have yes := optionElimWithInput (body := fun (_ : State) (t : Task) => (Sum.inr t : Choice)) found
    (const (encOut := encChoice) (.inl true))
    ((sumInr encBool encTask).comp (snd encState encTask))
  exact sat.ite yes (const (.inl false : Choice))

theorem localQuery_poly : ComputableInPolyTime (fun p : Presentation × Task => localQuery p.1 p.2)
    (encPair encPresentation encTask) encCNF := by
  let formula := (fst encPresentation encTask).fst'
  let task := snd encPresentation encTask
  exact TwoTerminal.specification_poly.comp ((formula.prod task.fst').prod task.snd')

private theorem refine_poly : ComputableInPolyTime (fun p : State × (Task × Bool) => refine p.1 p.2.1 p.2.2)
    (encPair encState (encPair encTask encBool)) encState := by
  let tail := encPair encTask encBool
  let input := encPair encState tail
  let state := fst encState tail
  let task := (snd encState tail).fst'
  let answer := (snd encState tail).snd'
  have row := PhaseEnvelopes.block_poly.comp task
  have upper := answer.ite state.fst' (cons' row state.fst')
  have kept := filterWithInput (test := fun (p : State × (Task × Bool)) q => q != p.2.1) state.snd'
    (bool_not.comp (beq (snd input encTask) (task.comp (fst input encTask))))
  exact upper.prod kept

theorem step_poly {ask : CNF Nat → Bool} (askPoly : ComputableInPolyTime ask encCNF encBool) :
    ComputableInPolyTime (fun p : Presentation × State => step ask p.1 p.2)
      (encPair encPresentation encState) encState := by
  let input := encPair encPresentation encState
  let snap := snd encPresentation encState
  have choice := next_poly.comp snap
  let prev := fst input encTask
  let task := snd input encTask
  have resolve := askPoly.comp (localQuery_poly.comp (prev.fst'.prod task))
  have applyAnswer := refine_poly.comp (prev.snd'.prod (task.prod resolve))
  have machine := sumElimWithInput (left := fun (p : Presentation × State) (_ : Bool) => p.2)
    (right := fun p t => refine p.2 t (ask (localQuery p.1 t))) choice ((fst input encBool).snd') applyAnswer
  apply machine.of_enc_eq
  rintro ⟨p,s⟩
  change encState (step ask p s) = encState
    ((next s).elim (fun _ => s) (fun t => refine s t (ask (localQuery p t))))
  cases h : next s <;> simp [step,h]

private def growth (p : Presentation) : Nat := 40*(encPresentation p).length+50

private theorem step_resource {ask : CNF Nat → Bool} {p : Presentation} {s : State}
    (scope : ∀ t ∈ s.2, t ∈ tasks p) :
    (∀ t ∈ (step ask p s).2, t ∈ tasks p) ∧
      (encState (step ask p s)).length ≤ (encState s).length + growth p := by
  cases h : next s with
  | inl b => simpa only [step,h] using And.intro scope (Nat.le_add_right (encState s).length (growth p))
  | inr t =>
    have listed := scope t (next_queries_pending h)
    simp only [step,h]
    refine ⟨fun q hq => scope q ((refine_pending _).mp hq).1,?_⟩
    let updated := refine s t (ask (localQuery p t))
    have remaining : (encList encTask updated.2).length ≤ (encList encTask s.2).length :=
      length_encList_sublist encTask List.filter_sublist
    have row : (encList (encPair encNat encBool) (block t)).length ≤ 8*(encPresentation p).length+10 :=
      PhaseEnvelopes.block_bits listed
    have upper : (encCNF updated.1).length ≤ (encCNF s.1).length + 16*(encPresentation p).length + 21 := by
      cases answer : ask (localQuery p t) <;>
        simp only [updated,refine,answer,ite_true,ite_false,Bool.false_eq_true,encCNF,
          encList_cons,List.length_append,length_frame] <;> omega
    change (encState updated).length ≤ _
    rw [length_encPair,length_encPair]
    unfold growth
    omega

theorem execute_poly {ask : CNF Nat → Bool} (askPoly : ComputableInPolyTime ask encCNF encBool) :
    ComputableInPolyTime (execute ask) encPresentation encState := by
  have count := (length_list encTask).comp PhaseEnvelopes.tasks_poly
  have growthPoly : PolyBounded (fun p : Presentation => (encPresentation p).length) growth :=
    ((PolyBounded.const 40).mul .self).add (.const 50)
  have machine := (iterateWith_spec id' count prepare_poly (step_poly askPoly)
    (fun p index s => (∀ t ∈ s.2, t ∈ tasks p) ∧
      (encState s).length ≤ (encState (prepare p)).length + index * growth p)
    (fun p => ⟨fun t h => (List.mem_filter.mp h).1,by simp⟩)
    (fun p i s _ hs => by
      obtain ⟨preserved,bound⟩ := step_resource (ask := ask) hs.1
      refine ⟨preserved,?_⟩
      exact bound.trans (by rw [Nat.add_mul,Nat.one_mul,← Nat.add_assoc]; exact Nat.add_le_add_right hs.2 _))
    (prepare_poly.polyBounded_length.add (count.polyBounded.mul growthPoly))
    (fun p i s max_ hs => hs.2.trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right (growth p) max_) _))).1
  exact machine

theorem solveWith_poly {ask : CNF Nat → Bool} (askPoly : ComputableInPolyTime ask encCNF encBool) :
    ComputableInPolyTime (solveWith ask) encPresentation (encOption encBool) := by
  have width := (computableInPolyTime_all_length_le 2).comp PhaseEnvelopes.core_poly
  have query := next_poly.comp (execute_poly askPoly)
  have final : ComputableInPolyTime (fun p : Presentation =>
      (next (execute ask p)).elim some (fun _ => (none : Option Bool))) encPresentation (encOption encBool) :=
    (sumElim (optionSome encBool) (const (encIn := encTask) none)).comp query
  apply ((bool_and' ParallelProjection.openLayout_poly width).ite final (const none)).of_enc_eq
  intro p
  change (encOption encBool) (solveWith ask p) = (encOption encBool)
    (if ParallelProjection.openLayout p && (core p).all (fun r => decide (r.length ≤ 2)) then
      (next (execute ask p)).elim some (fun _ => (none : Option Bool)) else none)
  unfold solveWith
  split
  · cases next (execute ask p) <;> rfl
  · rfl

end CanonicalResidual.PhaseRefinement

#print axioms CanonicalResidual.PhaseRefinement.next_poly
#print axioms CanonicalResidual.PhaseRefinement.execute_poly
#print axioms CanonicalResidual.PhaseRefinement.solveWith_poly
