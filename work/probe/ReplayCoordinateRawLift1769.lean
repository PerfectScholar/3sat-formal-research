import ModThreeCoordinateRawLiftNative
import ModThreeMixedDemandRelabel
import ReplayDemandFixedImage1768

namespace CanonicalResidual.ModThreeDense.CoordinateMasks.RawLift.Replay

open Cslib.Logic.PL
open MixedMasks (Problem checkSide forms)
open CanonicalResidual.ModThreeDense.MixedMasks.Relative
open PinSummary.ExteriorScope.GuardImplicationTable (build)
open Signatures (trace prepare)

set_option maxHeartbeats 5700000
set_option maxRecDepth 23000
attribute [local irreducible] Signatures.trace CoordinateMasks.coordinates
  PinSummary.ExteriorScope.GuardImplicationTable.build

private def distinctSource : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(0,false),(1,false),(2,false)]]

private def repeatedSource : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(0,false),(0,false),(0,false)]]

private def readings : System :=
  [⟨[1,1,0,0,1,0],1⟩,⟨[0,0,1,1,0,1],1⟩]

private theorem width : Width 6 readings := by
  unfold Width
  decide +kernel

private def side (f : CNF Nat) : CNF Nat := (DemandFixedImage.frame f).relabel (2+·)

def problem (f : CNF Nat) : Problem := (input 6 readings,side f)

private def normalized (f : CNF Nat) : System :=
  let c := prepared 6 readings
  c ++ (side f).map (MixedMasks.clause 8 c)

theorem prepares_fixture (f : CNF Nat) :
    forms (problem f).1.width (trace (problem f).1.width (problem f).1.rows) (problem f).2 = normalized f := by
  have h := prepares width
  change coordinates (input 6 readings).width (trace (input 6 readings).width (input 6 readings).rows) ++
    (side f).map (MixedMasks.clause 8 (coordinates (input 6 readings).width (trace (input 6 readings).width (input 6 readings).rows))) =
      normalized f
  exact congrArg (fun c => c ++ (side f).map (MixedMasks.clause 8 c)) h

private def sortPair : Clause Nat → Clause Nat
  | [l,r] => if l.1 ≤ r.1 then [l,r] else [r,l]
  | d => d

private theorem sort_eval (a : Nat → Bool) (d : Clause Nat) : (sortPair d).eval a = d.eval a := by
  rcases d with _ | ⟨l,_ | ⟨r,_ | ⟨s,ds⟩⟩⟩
  · rfl
  · rfl
  · by_cases h : l.1 ≤ r.1 <;> simp [sortPair,h,Clause.eval_cons,Bool.or_comm]
  · rfl

private def reduced (f : CNF Nat) := ExclusiveRows.residual (normalized f)
private def binaryPart (f : CNF Nat) := PairMasks.Contract.core (normalized f)
private def compiled (f : CNF Nat) := ExclusiveRows.compiled (reduced f)

private def paddedReadings := readings.map (pad 2)

private def guardRow (i j : Fin 6) : Clause Nat := [(2+i.val,false),(2+j.val,false)]

private lemma guard_checks (i j : Fin 6) (ne : i ≠ j) :
    PairMasks.available (MixedMasks.clause 8 (prepared 6 readings) (guardRow i j)) = true ∧
    PairMasks.rowsFor (MixedMasks.clause 8 (prepared 6 readings) (guardRow i j)) = [sortPair (guardRow i j)] := by
  revert ne
  fin_cases i <;> fin_cases j <;> decide

private theorem form_layout {f : CNF Nat}
    (guards : ∀ d ∈ side f,∃ i j : Fin 6,i ≠ j ∧ d = guardRow i j) :
    reduced f = paddedReadings ∧ binaryPart f = (side f).map sortPair := by
  let translate := MixedMasks.clause 8 (prepared 6 readings)
  have head :
      ExclusiveRows.residual (prepared 6 readings) = paddedReadings ∧
        PairMasks.Contract.core (prepared 6 readings) = [] := by decide
  have available (d : Clause Nat) (hd : d ∈ side f) : PairMasks.available (translate d) = true := by
    obtain ⟨i,j,ne,rfl⟩ := guards d hd
    exact (guard_checks i j ne).1
  have tail : ExclusiveRows.residual ((side f).map translate) = [] := by
    unfold ExclusiveRows.residual
    rw [List.filter_map]
    have gone : (side f).filter (fun d => !PairMasks.available (translate d)) = [] :=
      List.filter_eq_nil_iff.mpr (fun d hd => by simp [available d hd])
    change List.map translate ((side f).filter (fun d => !PairMasks.available (translate d))) = []
    rw [gone,List.map_nil]
  have compiledTail : ((side f).map translate).flatMap PairMasks.rowsFor = (side f).map sortPair := by
    rw [List.flatMap_map]
    calc
      _ = (side f).flatMap (fun d => [sortPair d]) := by
        apply List.flatMap_congr
        intro d hd
        obtain ⟨i,j,ne,rfl⟩ := guards d hd
        exact (guard_checks i j ne).2
      _ = _ := by
        have singletons (ds : CNF Nat) : ds.flatMap (fun d => [sortPair d]) = ds.map sortPair := by
          induction ds with
          | nil => rfl
          | cons d ds ih => simp [ih]
        exact singletons _
  constructor
  · change ExclusiveRows.residual (prepared 6 readings ++ (side f).map translate) = _
    unfold ExclusiveRows.residual
    rw [List.filter_append]
    change ExclusiveRows.residual (prepared 6 readings) ++ ExclusiveRows.residual ((side f).map translate) = _
    rw [head.1,tail,List.append_nil]
  · unfold binaryPart PairMasks.Contract.core normalized
    rw [List.flatMap_append]
    change PairMasks.Contract.core (prepared 6 readings) ++ ((side f).map translate).flatMap PairMasks.rowsFor = _
    rw [head.2,compiledTail,List.nil_append]

private theorem distinct_layout :
    reduced distinctSource = paddedReadings ∧
    binaryPart distinctSource = (side distinctSource).map sortPair :=
  form_layout (f := distinctSource) (by decide)

private theorem repeated_layout :
    reduced repeatedSource = paddedReadings ∧
    binaryPart repeatedSource = (side repeatedSource).map sortPair :=
  form_layout (f := repeatedSource) (by decide)

private theorem binary_view {f : CNF Nat} (layout : binaryPart f = (side f).map sortPair) (a : Nat → Bool) :
    (binaryPart f).eval a = (DemandFixedImage.frame f).eval (fun i => a (2+i)) := by
  rw [layout]
  calc
    CNF.eval a ((side f).map sortPair) = (side f).eval a := by
      simp only [CNF.eval,List.all_map,Function.comp_def,sort_eval]
    _ = _ := by simp only [side,CNF.eval_relabel,Function.comp_def]

private theorem binary_width (f : CNF Nat) : ∀ d ∈ binaryPart f,d.length ≤ 2 :=
  PairMasks.Contract.core_width (normalized f)

attribute [local irreducible] binaryPart reduced in
private theorem ready {f : CNF Nat}
    (rows : reduced f = paddedReadings) (layout : binaryPart f = (side f).map sortPair)
    (ports : paddedReadings.map ExclusiveChoice.ports = DemandRelabel.scopes 2 (DemandFixedImage.demands f)) :
    (reduced f).all (fun r => ExclusiveChoice.check (build (binaryPart f)) (ExclusiveChoice.ports r)) = true := by
  apply List.all_eq_true.mpr
  intro r hr
  have used : ExclusiveChoice.ports r ∈ DemandRelabel.scopes 2 (DemandFixedImage.demands f) := by
    rw [← ports,← rows]
    exact List.mem_map_of_mem hr
  obtain ⟨xs,hx,key⟩ := List.mem_map.mp used
  rw [← key,DemandRelabel.check_transport (m := 2) (g := DemandFixedImage.frame f) (h := binaryPart f)
    (DemandFixedImage.frame_width f) (binary_width f) (binary_view layout)]
  exact (ExclusiveChoice.check_exact (DemandFixedImage.frame_width f) xs).mpr
    (DemandFixedImage.exclusive_demands hx)

theorem distinct_compiles :
    (reduced distinctSource).all (fun r => ExclusiveChoice.check (build (binaryPart distinctSource))
      (ExclusiveChoice.ports r)) = true ∧
    binaryPart distinctSource = (side distinctSource).map sortPair ∧
    ExclusiveRows.binary (compiled distinctSource) = [] ∧
    ExclusiveRows.demands (compiled distinctSource) =
      (DemandFixedImage.demands distinctSource).map (fun xs => xs.map (2+·)) := by
  refine ⟨ready (f := distinctSource) distinct_layout.1 distinct_layout.2 (by decide),distinct_layout.2,?_⟩
  rw [compiled,distinct_layout.1]
  decide

theorem repeated_compiles :
    (reduced repeatedSource).all (fun r => ExclusiveChoice.check (build (binaryPart repeatedSource))
      (ExclusiveChoice.ports r)) = true ∧
    binaryPart repeatedSource = (side repeatedSource).map sortPair ∧
    ExclusiveRows.binary (compiled repeatedSource) = [] ∧
    ExclusiveRows.demands (compiled repeatedSource) =
      (DemandFixedImage.demands repeatedSource).map (fun xs => xs.map (2+·)) := by
  refine ⟨ready (f := repeatedSource) repeated_layout.1 repeated_layout.2 (by decide),repeated_layout.2,?_⟩
  rw [compiled,repeated_layout.1]
  decide

private theorem distinct_shape : distinctSource.IsExactThreeDistinct := by decide +kernel

theorem distinct_stays_fixed :
    DemandSupport.step (build (binaryPart distinctSource)) (ExclusiveRows.demands (compiled distinctSource)) =
      ExclusiveRows.demands (compiled distinctSource) ∧
    DemandFunction.select (DemandFunction.setup (binaryPart distinctSource) (ExclusiveRows.demands (compiled distinctSource)))
      ([],ExclusiveRows.demands (compiled distinctSource)) = none := by
  rw [distinct_compiles.2.2.2]
  constructor
  · rw [← show DemandRelabel.scopes 2 (DemandFixedImage.demands distinctSource) =
        (DemandFixedImage.demands distinctSource).map (fun xs => xs.map (2+·)) from rfl,
      DemandRelabel.support_step_transport (DemandFixedImage.frame_width _) (binary_width _) (binary_view distinct_layout.2),
      DemandFixedImage.support_fixed distinct_shape]
  · exact DemandRelabel.select_none_transport (DemandFixedImage.frame_width _) (binary_width _)
      (binary_view distinct_layout.2) (DemandFixedImage.no_selection distinct_shape)

theorem repeated_loses_option :
    DemandSupport.step (build (binaryPart repeatedSource)) (ExclusiveRows.demands (compiled repeatedSource)) =
      [[3,6],[4,5,7]] := by
  have oldStep : DemandSupport.step (build (DemandFixedImage.frame repeatedSource)) (DemandFixedImage.demands repeatedSource) =
      [[DemandFixedImage.label (0,1),DemandFixedImage.label (0,2)],
        [DemandFixedImage.label (1,0),DemandFixedImage.label (1,1),DemandFixedImage.label (1,2)]] :=
    DemandFixedImage.Replay.repeated_loses_option
  rw [repeated_compiles.2.2.2]
  change DemandSupport.step (build (binaryPart repeatedSource)) (DemandRelabel.scopes 2 (DemandFixedImage.demands repeatedSource)) = _
  rw [DemandRelabel.support_step_transport (DemandFixedImage.frame_width _) (binary_width _)
    (binary_view repeated_layout.2),oldStep]
  rfl

theorem distinct_prepass_unresolved :
    DemandFunction.run (forms (problem distinctSource).1.width
      (trace (problem distinctSource).1.width (problem distinctSource).1.rows) (problem distinctSource).2) = none := by
  rw [prepares_fixture]
  let g := binaryPart distinctSource
  let ds := ExclusiveRows.demands (compiled distinctSource)
  have support : DemandSupport.step (build g) ds = ds := distinct_stays_fixed.1
  have stays : DemandFunction.step (DemandFunction.setup g ds) ([],ds) = ([],ds) := by
    simp only [DemandFunction.step,distinct_stays_fixed.2,Option.elim_none,g,ds]
  have last : DemandSupport.terminal g ds = none := by
    change DemandSupport.terminal (binaryPart distinctSource) (ExclusiveRows.demands (compiled distinctSource)) = none
    rw [distinct_compiles.2.2.2]
    apply DemandRelabel.terminal_none_transport (DemandFixedImage.frame_width _) (binary_width _)
      (binary_view distinct_layout.2)
    have old := DemandFixedImage.support_declines distinct_shape (by decide +kernel)
    simpa only [DemandSupport.settle,DemandSupport.close,
      Function.iterate_fixed (DemandFixedImage.support_fixed distinct_shape)] using old
  unfold DemandFunction.run ExclusiveRows.runWith ExclusiveRows.finishWith
  change (if (reduced distinctSource).all (fun r => ExclusiveChoice.check (build g) (ExclusiveChoice.ports r))
    then DemandFunction.settle (g ++ ExclusiveRows.binary (compiled distinctSource)) ds else none) = none
  rw [ite_eq_left distinct_compiles.1,distinct_compiles.2.2.1,List.append_nil,DemandFunction.settle,
    DemandSupport.close,Function.iterate_fixed support,DemandFunction.settleClosed,DemandFunction.close,
    Function.iterate_fixed stays]
  change DemandSupport.settle (g ++ []) ds = none
  rw [List.append_nil,DemandSupport.settle,DemandSupport.close,Function.iterate_fixed support]
  exact last

private def sourceWitness (i : Nat) := i == 2 || i == 5

theorem distinct_source_sat : MixedMasks.Sat (problem distinctSource) := by
  refine ⟨sourceWitness,?_⟩
  change Holds (input 6 readings).rows (PairMasks.seed 8 sourceWitness) ∧ CNF.eval sourceWitness (side distinctSource) = true
  unfold Holds
  decide +kernel

private theorem dispatch (q : Problem) {ps : Signatures.Trace}
    (ok : (ModThreeDense.checks q.1 && checkSide q.1.width q.2) = true)
    (ready : prepare q.1 = some ps)
    (quiet : DemandFunction.run (forms q.1.width ps q.2) = none) :
    DemandFunction.solve q = DemandSupport.verdict q.1.width ps q.2 := by
  simp only [DemandFunction.solve,ExclusiveRows.solveWith,ok,ite_true,ready,Option.elim_some,
    DemandFunction.verdict,quiet,Option.orElse_none]

attribute [local irreducible] DemandFunction.solve DemandSupport.verdict in
theorem actual_dispatch :
    DemandFunction.solve (problem distinctSource) =
      DemandSupport.verdict (problem distinctSource).1.width
        (trace (problem distinctSource).1.width (problem distinctSource).1.rows) (problem distinctSource).2 := by
  have ok : (ModThreeDense.checks (problem distinctSource).1 &&
      checkSide (problem distinctSource).1.width (problem distinctSource).2) = true := by decide +kernel
  have preparedOk : prepare (problem distinctSource).1 =
      some (trace (problem distinctSource).1.width (problem distinctSource).1.rows) := input_prepares width
  exact dispatch (problem distinctSource) ok preparedOk distinct_prepass_unresolved

end CanonicalResidual.ModThreeDense.CoordinateMasks.RawLift.Replay
