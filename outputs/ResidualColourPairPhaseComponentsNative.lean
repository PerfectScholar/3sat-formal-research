import ResidualColourPairPhaseComponentDecision

namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Erase (Pattern inspect)
open TwoPortProjection.Discovery (component_poly)
open CanonicalResidual.PinSummary.ExteriorScope
open GuardImplicationTable (Oracle encOracle)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

private abbrev B := encBool
private abbrev N := encName
private abbrev V := encNames
private abbrev Vs := encList V
private abbrev E := encEdge
private abbrev Es := encEdges
private abbrev H := encNetwork
private abbrev T := encPair H (encPair V V)
private abbrev L := CanonicalResidual.BatchBinary.encLit
private abbrev R := CanonicalResidual.BatchBinary.encRow
private abbrev C := encCNF
private abbrev O := encOracle
private abbrev A := encPair H N
private abbrev Q := encPair T V
private abbrev W := encPair Q O
private abbrev I := encPair W N
private abbrev J := encPair (encPair O N) N
private abbrev D := encOption B

set_option maxHeartbeats 1700000

theorem joint_poly : ComputableInPolyTime joint T H :=
  ((fst V Es).comp Erase.erase_poly).prod (listAppend' ((snd V Es).comp Erase.erase_poly) table_poly)

theorem regions_poly : ComputableInPolyTime regions T Vs := by
  let names := (fst V Es).comp Erase.erase_poly
  let read := component_poly.comp ((joint_poly.comp (fst T N)).prod (snd T N))
  let all := mapWithInput (f := atVertex) names read
  exact (AutarkyProfile.dedup_poly V).comp all

theorem uses_only_poly :
    ComputableInPolyTime (fun q : List Nat × Clause Nat => usesOnly q.1 q.2) (encPair V R) B := by
  let P := encPair V R
  let atom := snd P L
  let ns := (fst P L).fst'
  exact allWithInput (test := fun (q : List Nat × Clause Nat) l => q.1.contains l.1)
    (snd V R) (contains ns atom.fst')

theorem local_frame_poly : ComputableInPolyTime localFrame Q C := by
  let part := (fst Q R).snd'.prod (snd Q R)
  let source := frame_poly.comp (fst T V)
  exact filterWithInput (test := fun (q : Region) r => usesOnly q.2 r)
    source (uses_only_poly.comp part)

theorem determines_poly (bit : Bool) :
    ComputableInPolyTime (fun q : (Oracle × Nat) × Nat => determines q.1.1 q.1.2 bit q.2) J B := by
  let pair := fst (encPair O N) N
  let x := pair.snd'.prod (const (encOut := B) bit)
  let y := snd (encPair O N) N
  let read (b : Bool) := GuardImplicationTable.precedes_poly.comp
    (pair.fst'.prod (x.prod (y.prod (const (encOut := B) b))))
  exact bool_or' (read false) (read true)

theorem splits_poly : ComputableInPolyTime (fun q : (Region × Oracle) × Nat => splits q.1.1 q.1.2 q.2) I B := by
  let q := fst I N
  let names := (fst W N).fst'.snd'
  let args := (q.fst'.snd'.prod q.snd').prod (snd I N)
  let phase (b : Bool) := (determines_poly b).comp args
  exact allWithInput (test := fun (q : (Region × Oracle) × Nat) v =>
    determines q.1.2 q.2 false v && determines q.1.2 q.2 true v) names
    (bool_and' (phase false) (phase true))

theorem pick_poly : ComputableInPolyTime (fun q : Region × Oracle => pick q.1 q.2) W (encOption N) :=
  findWithInput (test := fun (q : Region × Oracle) v => splits q.1 q.2 v)
    (cons' (const (encOut := N) 0) (fst Q O).snd') splits_poly

theorem candidate_poly (bit : Bool) :
    ComputableInPolyTime (fun q : (Oracle × Nat) × Nat => candidate q.1.1 q.1.2 bit q.2) J B := by
  let data := fst (encPair O N) N
  let v := snd (encPair O N) N
  let pick := data.snd'.prod (const (encOut := B) bit)
  let target := v.prod (const (encOut := B) true)
  let implies := GuardImplicationTable.precedes_poly.comp (data.fst'.prod (pick.prod target))
  exact (beq v data.snd').ite (const (encOut := B) bit) implies

private theorem candidate_here_poly (bit : Bool) :
    ComputableInPolyTime (fun s : ((Region × Oracle) × Nat) × Nat => candidate s.1.1.2 s.1.2 bit s.2)
      (encPair I N) B :=
  (candidate_poly bit).comp (((fst I N).fst'.snd'.prod (fst I N).snd').prod (snd I N))

private theorem test_frame_poly (bit : Bool) :
    ComputableInPolyTime (fun s : (Region × Oracle) × Nat =>
      (localFrame s.1.1).eval (candidate s.1.2 s.2 bit)) I B := by
  let P := encPair I R
  let r := snd P L
  let a := (candidate_here_poly bit).comp ((fst P L).fst'.prod r.fst')
  let test := beq a r.snd'
  let c := anyWithInput (test := fun (p : ((Region × Oracle) × Nat) × Clause Nat) l =>
    candidate p.1.1.2 p.1.2 bit l.1 == l.2)
    (snd I R) test
  exact allWithInput (test := fun (s : (Region × Oracle) × Nat) r => r.eval (candidate s.1.2 s.2 bit))
    (local_frame_poly.comp (fst W N).fst') c

theorem phase_test_poly (bit : Bool) :
    ComputableInPolyTime (fun s : (Region × Oracle) × Nat => phaseTest s.1.1 s.1.2 s.2 bit) I B := by
  let left := (fst W N).fst'
  let no := bool_not.comp (candidate_here_poly bit)
  let present := filterWithInput (test := fun (s : (Region × Oracle) × Nat) v => !(candidate s.1.2 s.2 bit v))
    left.snd' no
  let parity := LearnedSign.SharedParity.parity_cnf_poly.comp (left.fst'.prod present)
  let passes := TwoSAT.computableInPolyTime_solve.comp parity
  exact (bool_and' (test_frame_poly bit) passes).of_enc_eq (fun _ => rfl)

theorem decide_with_poly :
    ComputableInPolyTime (fun q : Region × Oracle => decideWith q.1 q.2) W D := by
  let can := bool_or' (phase_test_poly false) (phase_test_poly true)
  let res := optionMapWithInput (f := fun (q : Region × Oracle) v => twoTests q.1 q.2 v) pick_poly can
  exact (snd Q O).fst'.ite (const (encOut := D) (some false)) res

theorem decide_region_poly : ComputableInPolyTime decideRegion Q D :=
  decide_with_poly.comp (id'.prod (GuardImplicationTable.build_poly.comp local_frame_poly))

theorem report_poly : ComputableInPolyTime CutFactor.report (encList D) D := by
  let a := id' (encIn := encList D)
  let bad := const (encIn := encList D) (encOut := D) (some false)
  let yes := const (encIn := encList D) (encOut := D) (some true)
  let every := allWithInput (test := fun (_ : List (Option Bool)) r => r == some true)
    a (beq (snd (encList D) D) (const (encOut := D) (some true)))
  exact (contains a bad).ite bad (every.ite yes (const (encOut := D) none))

theorem decide_parts_poly : ComputableInPolyTime decideParts T D := by
  let decidePiece := mapWithInput (f := fun (p : Pattern) ns => decideRegion (p,ns)) regions_poly decide_region_poly
  exact report_poly.comp decidePiece

theorem attempt_poly : ComputableInPolyTime attempt A D :=
  (shape_poly.ite decide_parts_poly (const (encOut := D) none)).comp Erase.inspect_poly

theorem answer_graph_poly : ComputableInPolyTime answerGraph H D :=
  findSome_poly (offer := fun g v => attempt (g,v)) (fst V Es) attempt_poly

def solveCNF (cap : Nat) (f : CNF Nat) : Option Bool :=
  (answerGraph (OrientationFeedback.compile f)).orElse fun _ => LearnedSign.SharedParity.solveCNF cap f

theorem solve_cnf_exact {cap : Nat} {f : CNF Nat} {b : Bool} (result : solveCNF cap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases found : answerGraph (OrientationFeedback.compile f) with
  | none => exact LearnedSign.SharedParity.solve_cnf_exact (by simpa [solveCNF,found] using result)
  | some r =>
    have eq : r = b := by simpa [solveCNF,found] using result
    subst b
    exact (answer_graph_exact found).trans (OrientationFeedback.compile_exact f)

theorem solve_cnf_preserves {cap : Nat} {f : CNF Nat} {b : Bool}
    (previous : LearnedSign.SharedParity.solveCNF cap f = some b) : solveCNF cap f = some b := by
  cases found : answerGraph (OrientationFeedback.compile f) with
  | none => simpa [solveCNF,found] using previous
  | some r =>
    have picked := (answer_graph_exact found).trans (OrientationFeedback.compile_exact f)
    have same : r = b := Bool.eq_iff_iff.mpr (picked.trans (LearnedSign.SharedParity.solve_cnf_exact previous).symm)
    simp [solveCNF,found,same]

theorem solve_cnf_poly (cap : Nat) : ComputableInPolyTime (solveCNF cap) C D := by
  let primary := answer_graph_poly.comp OrientationFeedback.compile_poly
  exact (optionElimWithInput (body := fun (_ : CNF Nat) b => some b) primary
    (LearnedSign.SharedParity.solve_cnf_poly cap) ((optionSome B).comp (snd C B))).of_enc_eq
    (fun f => by cases found : answerGraph (OrientationFeedback.compile f) <;> simp [solveCNF,found])

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents
