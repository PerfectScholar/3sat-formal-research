import ResidualPhaseEnvelopes
import ResidualDemandedPhasesNative

/-! The ordered scan stores at most one further binary clause per task. -/
namespace CanonicalResidual.PhaseEnvelopes

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ParallelProjection (Presentation encPresentation)

private abbrev encNames := encList encNat
private abbrev encEnds := encPair encNat encNat
private abbrev encRegion := encPair encEnds encNames
private abbrev encPhase := encPair encBool encBool
abbrev encTask := encPair encRegion encPhase
private abbrev encState := encPair encCNF encCNF
private abbrev encRow := BatchBinary.encRow

theorem core_poly : ComputableInPolyTime core encPresentation encCNF := by
  let source := fst encCNF (encList encRegion)
  let regions := snd encCNF (encList encRegion)
  exact TwoTerminal.outsideRows_poly.comp (source.prod (ParallelProjection.interiors_poly.comp regions))

private theorem regionTasks_poly : ComputableInPolyTime (fun q : TwoTerminal.Region =>
    TwoTerminal.bits.map (q,·)) encRegion (encList encTask) := by
  exact mapWithInput (f := fun q bits => (q,bits)) (const (encOut := encList encPhase) TwoTerminal.bits)
    ((fst encRegion encPhase).prod (snd encRegion encPhase))

theorem tasks_poly : ComputableInPolyTime tasks encPresentation (encList encTask) := by
  have part : ComputableInPolyTime (fun q : Presentation × TwoTerminal.Region =>
      TwoTerminal.bits.map (q.2,·)) (encPair encPresentation encRegion) (encList encTask) :=
    regionTasks_poly.comp (snd encPresentation encRegion)
  exact flatMapWithInput (f := fun (_ : Presentation) q => TwoTerminal.bits.map (q,·))
    (snd encCNF (encList encRegion)) part

theorem block_poly : ComputableInPolyTime block encTask encRow := by
  let ends := (fst encRegion encPhase).fst'
  let bits := snd encRegion encPhase
  exact cons' (ends.fst'.prod (bool_not.comp bits.fst'))
    (cons' (ends.snd'.prod (bool_not.comp bits.snd')) (const []))

theorem compatible_poly : ComputableInPolyTime (fun p : State × Task => compatible p.1 p.2)
    (encPair encState encTask) encBool := by
  let state := fst encState encTask
  let task := snd encState encTask
  exact TwoSAT.computableInPolyTime_solve.comp (DemandedPhases.fix_poly.comp
    (state.fst'.prod (task.fst'.fst'.prod task.snd')))

theorem localAnswer_poly : ComputableInPolyTime (fun p : CNF Nat × Task => localAnswer p.1 p.2)
    (encPair encCNF encTask) (encOption encBool) := by
  let form := fst encCNF encTask
  let task := snd encCNF encTask
  exact DemandedPhases.finishUnits_poly.comp
    (TwoTerminal.specification_poly.comp ((form.prod task.fst').prod task.snd'))

private abbrev StepInput := (Presentation × State) × Task
private abbrev encStep := encPair (encPair encPresentation encState) encTask

theorem advance_poly : ComputableInPolyTime (fun p : StepInput => advance p.1.1.1 p.1.2 p.2)
    encStep encState := by
  let data := fst (encPair encPresentation encState) encTask
  let state := data.snd'
  let task := snd (encPair encPresentation encState) encTask
  have blocked := block_poly.comp task
  have upper := (cons' blocked state.fst').prod state.snd'
  have pending := state.fst'.prod (cons' blocked state.snd')
  have reply := localAnswer_poly.comp (data.fst'.fst'.prod task)
  have yes := compatible_poly.comp (state.prod task)
  let unbox := fst encStep encBool
  have known := (snd encStep encBool).ite (state.comp unbox) (upper.comp unbox)
  have update := optionElimWithInput
    (body := fun (p : StepInput) b => if b then p.1.2 else (block p.2 :: p.1.2.1,p.1.2.2))
    reply pending known
  apply (yes.ite update state).of_enc_eq
  intro p
  change encState (advance p.1.1.1 p.1.2 p.2) = encState (if compatible p.1.2 p.2 then
    (localAnswer p.1.1.1 p.2).elim (p.1.2.1,block p.2 :: p.1.2.2)
      (fun b => if b then p.1.2 else (block p.2 :: p.1.2.1,p.1.2.2)) else p.1.2)
  unfold advance
  split
  · cases localAnswer p.1.1.1 p.2 with
    | none => rfl
    | some b => cases b <;> rfl
  · rfl

private def growth (p : Presentation) : Nat := 40*(encPresentation p).length+50

theorem block_bits {p : Presentation} {t : Task} (present : t ∈ tasks p) :
    (encRow (block t)).length ≤ 8*(encPresentation p).length+10 := by
  let size := (encPresentation p).length
  have edge : (encEnds t.1.1).length ≤ size := calc
    _ ≤ (encRegion t.1).length := length_le_encPair_left _ _ _
    _ ≤ (encList encRegion p.2).length := length_le_encList_of_mem encRegion (task_mem.mp present)
    _ ≤ size := length_le_encPair_right _ _ _
  have left := (length_le_encPair_left encNat encNat t.1.1).trans edge
  have right := (length_le_encPair_right encNat encNat t.1.1).trans edge
  have litBound (l : Literal Nat) (seen : l ∈ block t) : (BatchBinary.encLit l).length ≤ 2*size+2 := by
    simp only [block,TwoTerminal.forbidden,List.mem_cons,List.not_mem_nil,or_false] at seen
    have nameBound : (encNat l.1).length ≤ size := by
      rcases seen with rfl | rfl
      · exact left
      · exact right
    change (encPair encNat encBool l).length ≤ _
    rw [length_encPair]
    simp only [encBool_apply,List.length_singleton]
    omega
  have bound := length_encList_le BatchBinary.encLit (block t) litBound
  rw [show (block t).length = 2 from rfl] at bound
  exact bound.trans (by dsimp [size]; omega)

private theorem advance_growth (p : Presentation) (s : State) (t : Task) (listed : t ∈ tasks p) :
    (encState (advance p.1 s t)).length ≤ (encState s).length + growth p := by
  have row : (encList (encPair encNat encBool) (block t)).length ≤ 8*(encPresentation p).length+10 :=
    block_bits listed
  simp only [length_encPair,encCNF] at row
  by_cases compatiblePhase : compatible s t = true
  · cases verdict : localAnswer p.1 t with
    | none =>
      simp only [advance,compatiblePhase,ite_true,verdict,length_encPair,
        encCNF,encList_cons,List.length_append,length_frame,growth]
      omega
    | some b =>
      cases b
      · simp only [advance,compatiblePhase,ite_true,verdict,length_encPair,
          encCNF,encList_cons,List.length_append,length_frame,growth]
        omega
      · simp only [advance,compatiblePhase,ite_true,verdict]; omega
  · simp [advance,compatiblePhase]

theorem run_poly : ComputableInPolyTime run encPresentation encState := by
  apply foldlWithInput_of_bounded_growth (encA := encTask) (encL := encList encTask) (encB := encState)
    (growth := growth) (core_poly.prod (const []))
  · exact ⟨tasks_poly,advance_poly,inferInstance,inferInstance⟩
  · exact ⟨((PolyBounded.const 40).mul PolyBounded.self).add (.const 50),advance_growth⟩

theorem decideState_poly : ComputableInPolyTime decideState encState (encOption encBool) := by
  have hi := TwoSAT.computableInPolyTime_solve.comp (fst encCNF encCNF)
  have lo := TwoSAT.computableInPolyTime_solve.comp
    (listAppend' (fst encCNF encCNF) (snd encCNF encCNF))
  exact lo.ite (const (some true)) (hi.ite (const none) (const (some false)))

theorem solve_poly : ComputableInPolyTime solve encPresentation (encOption encBool) := by
  have width := (computableInPolyTime_all_length_le 2).comp core_poly
  exact (bool_and' ParallelProjection.openLayout_poly width).ite (decideState_poly.comp run_poly) (const none)

end CanonicalResidual.PhaseEnvelopes

#print axioms CanonicalResidual.PhaseEnvelopes.run_poly
#print axioms CanonicalResidual.PhaseEnvelopes.solve_poly
