import ResidualCNFParityEliminationIncidentContraction
import ResidualCNFParityEliminationContractionNative

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction.Incident

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 3000000
set_option maxRecDepth 9500
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev C := encCNF
private abbrev S := encParityCNF
private abbrev E := encPair N N
private abbrev A := encPair N E
private abbrev As := encList A
private abbrev P := encPair E B
private abbrev Ps := encList P
private abbrev T := encList (encPair N (encPair N B))
private abbrev O := encOption B
private abbrev PairInput := encPair C (encPair A A)
private abbrev Context := CNF Nat × List Arc
private abbrev Ct := encPair C As

private theorem rows_poly (bit : Bool) :
    ComputableInPolyTime (fun p : Edge => relationRows p.1 p.2 bit) E C := by
  let x := fst N N
  let y := snd N N
  let row (u v : Bool) := cons' (x.prod (const (encOut := B) u))
    (cons' (y.prod (const (encOut := B) v)) (const ([] : Clause Nat)))
  exact cons' (row false (!bit)) (cons' (row true bit) (const ([] : CNF Nat)))

theorem relTrial_poly (bit : Bool) :
    ComputableInPolyTime (fun p : CNF Nat × Edge => relTrial p.1 p.2.1 p.2.2 bit)
      (encPair C E) B := by
  have rows := (rows_poly bit).comp (snd C E)
  have compute := TwoSAT.computableInPolyTime_solve.comp (listAppend' rows (fst C E))
  exact compute.of_enc_eq (fun _ => by unfold relTrial; rfl)

theorem forcedRel_poly :
    ComputableInPolyTime (fun p : CNF Nat × Edge => forcedRel p.1 p.2.1 p.2.2) (encPair C E) O := by
  have compute := (relTrial_poly false).ite
    ((relTrial_poly true).ite (const (encOut := O) none) (const (some false))) (const (some true))
  exact compute.of_enc_eq (fun _ => by unfold forcedRel; rfl)

private theorem orientations_poly : ComputableInPolyTime orientations E As := by
  let x := fst N N
  let y := snd N N
  let first := x.prod (y.prod edgeId_poly)
  let reverse := y.prod (x.prod edgeId_poly)
  exact cons' first (cons' reverse (const []))

theorem arcs_poly : ComputableInPolyTime arcs S As := by
  have compute := (CanonicalResidual.NAE.listFlatMap_poly orientations_poly).comp supportEdges_poly
  exact compute.of_enc_eq (fun _ => by unfold arcs; rfl)

private theorem pinFor_poly :
    ComputableInPolyTime (fun p : CNF Nat × (Arc × Arc) => pinFor p.1 p.2.1 p.2.2)
      PairInput (encOption P) := by
  let base := fst C (encPair A A)
  let args := snd C (encPair A A)
  let left := args.fst'
  let right := args.snd'
  let shared := beq left.snd'.fst' right.snd'.fst'
  let oriented := binary_lt' left.fst' right.fst'
  let guard := bool_and' shared oriented
  let ids := left.snd'.snd'.prod right.snd'.snd'
  let trial := forcedRel_poly.comp (base.prod ids)
  let outer := left.fst'.prod right.fst'
  have content := optionMapWithInput
    (f := fun (p : CNF Nat × (Arc × Arc)) b => ((p.2.1.1,p.2.2.1),b))
    trial ((outer.comp (fst PairInput B)).prod (snd PairInput B))
  have compute := guard.ite content (const none)
  exact compute.of_enc_eq (fun _ => by unfold pinFor meets; rfl)

private theorem pinList_poly :
    ComputableInPolyTime (fun p : CNF Nat × (Arc × Arc) => (pinFor p.1 p.2.1 p.2.2).toList)
      PairInput Ps := by
  let emitted := cons' (snd PairInput P) (const ([] : Pins))
  have compute := optionElimWithInput (body := fun (_ : CNF Nat × (Arc × Arc)) pin => [pin])
    pinFor_poly (const []) emitted
  exact compute.of_enc_eq (fun p => by cases pinFor p.1 p.2.1 p.2.2 <;> rfl)

theorem extraPins_poly : ComputableInPolyTime extraPins S Ps := by
  let oneIn := encPair Ct A
  let start := fst oneIn A
  let pack := start.fst'.fst'.prod (start.snd'.prod (snd oneIn A))
  have one := flatMapWithInput
    (f := fun (p : Context × Arc) q => (pinFor p.1.1 p.2 q).toList)
    (fst Ct A).snd' (pinList_poly.comp pack)
  have full := flatMapWithInput
    (f := fun (p : Context) u => p.2.flatMap (fun v => (pinFor p.1 u v).toList))
    (snd C As) one
  have compute := full.comp (toTwoCNF_poly.prod arcs_poly)
  exact compute.of_enc_eq (fun _ => by unfold extraPins; rfl)

theorem pins_poly : ComputableInPolyTime pins S Ps := by
  have compute := listAppend' Contraction.discover_poly extraPins_poly
  exact compute.of_enc_eq (fun _ => by unfold pins; rfl)

theorem signedTable_poly : ComputableInPolyTime signedTable S T := by
  have compute := table_poly.comp (endpoints_poly.prod pins_poly)
  exact compute.of_enc_eq (fun _ => by unfold signedTable; rfl)

theorem compile_poly : ComputableInPolyTime compile S (encOption S) := by
  let b := TwoSAT.computableInPolyTime_solve.comp toTwoCNF_poly
  let g := XORSAT.computableInPolyTime_solve.comp (equations_poly.comp pins_poly)
  let rewrite := quotient_poly.comp (signedTable_poly.prod id')
  let ready := bool_and' b g
  have compute := shapeCheck_poly.ite
    (ready.ite ((optionSome S).comp rewrite) (const (some [[]]))) (const none)
  exact compute.of_enc_eq (fun _ => by unfold compile; rfl)

def specialize (k : Nat) (f : ParityCNF) : Option Bool :=
  (compile f).bind (Fundamental.run k)

theorem specialize_exact {k : Nat} {f : ParityCNF} {b : Bool} (hit : specialize k f = some b) :
    b = true ↔ ∃ a, parityEval f a = true := by
  obtain ⟨g,found,result⟩ := Option.bind_eq_some_iff.mp hit
  exact (Fundamental.run_exact result).trans (compile_exact found).2

theorem specialize_poly (k : Nat) : ComputableInPolyTime (specialize k) S O := by
  have compute := optionElimWithInput (body := fun (_ : ParityCNF) g => Fundamental.run k g)
    compile_poly (const none) ((Fundamental.run_poly k).comp (snd S S))
  exact compute.of_enc_eq (fun f => by unfold specialize; cases compile f <;> rfl)

def run (k : Nat) (f : ParityCNF) : Option Bool :=
  (specialize k f).orElse (fun _ => Contraction.run k f)

theorem run_exact {k : Nat} {f : ParityCNF} {b : Bool} (hit : run k f = some b) :
    b = true ↔ ∃ a, parityEval f a = true := by
  cases shown : specialize k f with
  | none => exact Contraction.run_exact (by simpa [run,shown] using hit)
  | some a =>
    have same : a = b := by simpa [run,shown] using hit
    subst b
    exact specialize_exact shown

theorem run_poly (k : Nat) : ComputableInPolyTime (run k) S O :=
  CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly (specialize_poly k) (Contraction.run_poly k)

def runRaw (k : Nat) (f : CNF Nat) : Option Bool := (compileVisible f).bind (run k)

theorem runRaw_exact {k : Nat} {f : CNF Nat} {b : Bool} (hit : runRaw k f = some b) :
    b = true ↔ f.Satisfiable := by
  obtain ⟨g,parsed,decided⟩ := Option.bind_eq_some_iff.mp hit
  rw [run_exact decided]
  constructor
  · rintro ⟨a,fit⟩
    obtain ⟨model,sat,_⟩ := (compileVisible_exact f parsed a).mp fit
    exact ⟨model,sat⟩
  · rintro ⟨a,sat⟩
    exact ⟨a,(compileVisible_exact f parsed a).mpr ⟨a,sat,fun _ _ => rfl⟩⟩

theorem runRaw_poly (k : Nat) : ComputableInPolyTime (runRaw k) C O := by
  have compute := optionElimWithInput (body := fun (_ : CNF Nat) g => run k g)
    compileVisible_poly (const none) ((run_poly k).comp (snd C S))
  exact compute.of_enc_eq (fun f => by unfold runRaw; cases compileVisible f <;> rfl)

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction.Incident
