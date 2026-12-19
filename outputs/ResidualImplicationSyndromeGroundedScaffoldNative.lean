import ResidualImplicationSyndromeGroundedScaffold

namespace CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Grounded

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin.AffineClauseVolume (Query)
open CanonicalResidual.PhaseJoin.AffineRows (labels_poly normalize_poly)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.PinSummary.ExteriorScope

set_option maxHeartbeats 1750000
set_option maxRecDepth 15500
attribute [local irreducible] ComputableInPolyTime
attribute [local irreducible] ProjectedPins.Shared.run Local.finishPacket
attribute [local irreducible] inspect packet reports Sites.layout Sites.piece Scaffold.ports

private abbrev N := encNat
private abbrev B := encBool
private abbrev V := encList N
private abbrev W := encList V
private abbrev L := BatchBinary.encLit
private abbrev R := ProjectedPins.encPins
private abbrev A := ProjectedPins.encCandidates
private abbrev C := encCNF
private abbrev X := XORSAT.encoding
private abbrev S := encPair X C
private abbrev O := GuardImplicationTable.encOracle
private abbrev OB := encOption B
private abbrev OC := encOption C
private abbrev M := encPair B R
private abbrev F := encList (encPair R OB)
private abbrev I := encPair O (encPair S V)
private abbrev E := encPair W C

private theorem allowedFalse_poly :
    ComputableInPolyTime (fun m : Message => allowed m false) M B := by
  let yes := allWithInput (test := fun (_ : Message) l => false == l.2)
    (snd B R) (beq (const (encOut := B) false) (snd M L).snd')
  exact bool_and' (fst B R) yes

theorem recover_poly (k : Nat) : ComputableInPolyTime (recover k) S OB := by
  let board := id' (encIn := S)
  let names := labels_poly.comp board.fst'
  let report := (Components.factor_poly k).comp ((board.prod (const (encOut := V) [])).prod names)
  exact optionMapWithInput (f := fun (_ : Query) m => allowed m false) report
    (allowedFalse_poly.comp (snd S M))

theorem phase_poly (k : Nat) :
    ComputableInPolyTime (fun p : Query × Phase => phase k p.1 p.2) (encPair S R) OB := by
  let ready := optionElimWithInput (body := fun (_ : Query) (b : Bool) => some b)
    (Partition.solve_poly k) (recover_poly k) ((optionSome B).comp (snd S B))
  refine (ready.comp Ground.rewrite_poly).of_enc_eq ?_
  intro p
  simp only [Function.comp_apply,phase]
  cases Partition.solve k (Ground.rewrite p.1 p.2) <;> rfl

theorem replies_poly (k : Nat) :
    ComputableInPolyTime (fun p : Query × Phases => replies k p.1 p.2) (encPair S A) F := by
  let outer := fst (encPair S A) R
  let pins := snd (encPair S A) R
  let answer := (phase_poly k).comp (outer.fst'.prod pins)
  exact mapWithInput (f := fun (p : Query × Phases) pins => (pins,phase k p.1 pins))
    (snd S A) (pins.prod answer)

theorem inspect_poly (k cap : Nat) :
    ComputableInPolyTime
      (fun p : GuardImplicationTable.Oracle × Query × Names => inspect k cap p.1 p.2.1 p.2.2)
      I OC := by
  let table := fst O (encPair S V)
  let site := snd O (encPair S V)
  let phases := ProjectedPins.Shared.run_poly.comp ((table.prod (const (encOut := encUnary) cap)).prod site.snd')
  let outer := fst I A
  let rows := snd I A
  let answers := (replies_poly k).comp (outer.snd'.fst'.prod rows)
  let finish := Local.finish_packet_poly.comp (outer.snd'.snd'.prod (rows.prod answers))
  exact (optionElimWithInput (body := fun (p : GuardImplicationTable.Oracle × Query × Names) ps =>
    Local.finishPacket p.2.2 ps (replies k p.2.1 ps))
    phases (const none) finish).of_enc_eq (fun p => by
      unfold inspect
      cases h : ProjectedPins.Shared.run (p.1,cap) p.2.2 <;>
        simp only [Function.comp_apply,h,Option.elim_some,Option.elim_none,Option.bind_some,Option.bind_none])

private theorem packet_poly (k cap : Nat) :
    ComputableInPolyTime
      (fun p : (Query × GuardImplicationTable.Oracle × Names) × Names =>
        packet k cap p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair S (encPair O V)) V) OC := by
  let args := fst (encPair S (encPair O V)) V
  let scope := snd (encPair S (encPair O V)) V
  let component := Sites.piece_poly.comp (args.fst'.prod scope)
  let names := Scaffold.ports_poly.comp (args.snd'.snd'.prod scope)
  unfold packet
  exact (inspect_poly k cap).comp (args.snd'.fst'.prod (component.prod names))

theorem reports_poly (k cap : Nat) :
    ComputableInPolyTime (fun p : Query × Sites.Layout => reports k cap p.1 p.2)
      (encPair S E) (encList OC) := by
  let external := (snd S E).snd'
  let o := GuardImplicationTable.build_poly.comp external
  let names := (CNF.computableInPolyTime_distinctVars N).comp external
  let common := (fst S E).prod (o.prod names)
  let ready := common.prod (snd S E).fst'
  let head := encPair S (encPair O V)
  let input := encPair head W
  have each : ComputableInPolyTime
      (fun p : ((Query × GuardImplicationTable.Oracle × Names) × List Names) × Names =>
        packet k cap p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.2) (encPair input V) OC :=
    (packet_poly k cap).comp ((fst input V).fst'.prod (snd input V))
  have batch : ComputableInPolyTime
      (fun p : (Query × GuardImplicationTable.Oracle × Names) × List Names =>
        p.2.map (packet k cap p.1.1 p.1.2.1 p.1.2.2)) input (encList OC) :=
    mapWithInput (f := fun p b => packet k cap p.1.1 p.1.2.1 p.1.2.2 b) (snd head W) each
  unfold reports
  exact batch.comp ready

private theorem width_poly :
    ComputableInPolyTime (fun q : Query => q.2.all AffineBinaryAbsorption.binary) S B := by
  have each : ComputableInPolyTime
      (fun p : Query × Clause Nat => AffineBinaryAbsorption.binary p.2) (encPair S R) B :=
    unary_le' ((length_list L).comp (snd S R)) (const (encOut := encUnary) 2)
  exact allWithInput (test := fun (_ : Query) r => AffineBinaryAbsorption.binary r) (snd X C) each

theorem compile_poly (k cap : Nat) : ComputableInPolyTime (compile k cap) S OC := by
  let live := XORSAT.computableInPolyTime_solve.comp (fst X C)
  let prepared := (id' (encIn := S)).prod Sites.layout_poly
  let finish := Hull.finish_poly.comp ((snd S E).snd'.prod (reports_poly k cap))
  exact (width_poly.ite' (live.ite' (finish.comp prepared) (const (some ([[]] : CNF Nat))))
    (const none)).of_enc_eq (fun _ => rfl)

theorem attempt_poly (k cap : Nat) : ComputableInPolyTime (attempt k cap) S OB :=
  optionMapWithInput (f := fun (_ : Query) g => !(GuardImplicationTable.build g).1)
    (compile_poly k cap) (bool_not.comp (GuardImplicationTable.build_poly.comp (snd S C)).fst')

theorem prepareCNF_poly : ComputableInPolyTime prepareCNF C S := by
  let board := fst X C
  let normalized := normalize_poly.comp ((labels_poly.comp board).prod board)
  exact (normalized.prod (snd X C)).comp extract_poly

theorem decideCNF_poly (k cap : Nat) : ComputableInPolyTime (decideCNF k cap) C OB := by
  let current := (attempt_poly k cap).comp prepareCNF_poly
  refine (optionElimWithInput (body := fun (_ : CNF Nat) (b : Bool) => some b)
    current (Scaffold.decideCNF_poly k) ((optionSome B).comp (snd C B))).of_enc_eq ?_
  intro f
  unfold decideCNF
  simp only [Function.comp_apply]
  cases attempt k cap (prepareCNF f) <;> rfl

end CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Grounded
