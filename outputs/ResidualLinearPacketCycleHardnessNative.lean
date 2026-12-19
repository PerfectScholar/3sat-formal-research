import ResidualLinearPacketCycleHardness
import ResidualPairedNAEProjectionHardness

namespace CanonicalResidual.NonGrowingPivot.Overlap.PairModes.LinearPacket.Hardness

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ParityElimination.WidthTwo.SupportForest
open PhaseJoin.AffineClauseVolume (Satisfiable)

set_option maxHeartbeats 2600000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev NS := encList N
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev RS := encList NS

private theorem positiveRow_poly : ComputableInPolyTime positiveRow NS R :=
  map (id'.prod (const true))

private theorem orderedNames_poly : ComputableInPolyTime orderedNames NS NS := by
  let t := ordered_poly.comp (anchor_poly.comp positiveRow_poly)
  exact cons' t.fst'.fst' (cons' t.snd'.fst'.fst' (cons' t.snd'.snd'.fst' (const [])))

theorem normalize_poly : ComputableInPolyTime normalize RS C :=
  (AutarkyProfile.dedup_poly R).comp (map (positiveRow_poly.comp orderedNames_poly))

theorem source_poly (g : NAE.EqualityGadget 2) : ComputableInPolyTime (source g) C C :=
  PositiveOneInExactThreeSAT.computableInPolyTime_syntaxCheck.ite
    (normalize_poly.comp ((NAE.wiredRows_poly g).comp (NAE.listFlatMap_poly NAEEUThreeSAT.computableInPolyTime_clause)))
    (const (normalize NAE.fanoTriples))

abbrev CycleState := XORSAT.System × CNF Nat
abbrev encCycleState := encPair XORSAT.encoding encCNF

def cycleImage (f : CNF Nat) : CycleState :=
  let h := source NAE.PairedPivot.fanoWire (toPositiveOneInExactThreeSATThree f)
  Cycles.prepare (Direct.compileRaw (PacketBarrier.raw h))

theorem cycleImage_poly : ComputableInPolyTime cycleImage C encCycleState :=
  (raw_cycles_poly.comp PacketBarrier.raw_poly).comp
    ((source_poly NAE.PairedPivot.fanoWire).comp computableInPolyTime_toPositiveOneInExactThreeSATThree)

attribute [local irreducible] cycleImage source Direct.compileRaw PacketBarrier.raw

def Regular (s : CycleState) : Prop :=
  s.1.Holds (fun _ => false) ∧ (s.2.flatten.map Prod.fst).Nodup ∧ ∀ r ∈ s.2,r.length = 2

private theorem linear_regular {f : CNF Nat} (shape : f.IsExactThreeDistinct) (linear : SourceLinear f) :
    Regular (Cycles.prepare (Direct.compileRaw (PacketBarrier.raw f))) := by
  have labels := labelFrame_regular (f := f) shape linear
  exact ⟨cycle_equations_alone (supportEdges (Direct.compileRaw (PacketBarrier.raw f))),labels⟩

theorem cycleImage_regular (f : CNF Nat) : Regular (cycleImage f) := by
  unfold cycleImage
  exact linear_regular (source_shape _ _) (source_linear _ _)

private theorem linear_label_sat {f : CNF Nat} (shape : f.IsExactThreeDistinct) (linear : SourceLinear f) :
    (Cycles.labelFrame (Direct.compileRaw (PacketBarrier.raw f))).Satisfiable := by
  obtain ⟨a,model⟩ := independent_satisfiable shape linear
  refine ⟨fun v => a (v / 2),?_⟩
  rw [Cycles.labelFrame,CNF.eval_relabel]
  have eq : (fun v => a (v / 2)) ∘ Cycles.port = a := by
    funext v
    have half : Cycles.port v / 2 = v := by unfold Cycles.port; omega
    simp only [Function.comp_apply,half]
  rw [eq]
  exact model

theorem cycleImage_ordinary_sat (f : CNF Nat) : (cycleImage f).2.Satisfiable := by
  unfold cycleImage
  exact linear_label_sat (source_shape _ _) (source_linear _ _)

theorem cycleImage_exact (f : CNF Nat) : Satisfiable (cycleImage f) ↔ f ∈ ThreeSAT := by
  let g := NAE.PairedPivot.fanoWire
  let p := toPositiveOneInExactThreeSATThree f
  let c := Direct.compileRaw (PacketBarrier.raw (source g p))
  unfold cycleImage Cycles.prepare
  change (∃ a, (Cycles.cycleBoard (supportEdges c)).Holds a ∧ (Cycles.labelFrame c).eval a = true) ↔ _
  exact (direct_cycles_exact (source_shape g p)).trans
    ((source_exact g p).trans (mem_PositiveOneInExactThreeSAT_toPositiveOneInExactThreeSATThree_iff f))

def RegularJointSAT : Set CycleState := {s | Regular s ∧ Satisfiable s}

theorem threeSAT_to_regularJoint : PolyTimeReducible encCNF encCycleState ThreeSAT RegularJointSAT :=
  ⟨cycleImage,cycleImage_poly,fun f => by
    change f ∈ ThreeSAT ↔ Regular (cycleImage f) ∧ Satisfiable (cycleImage f)
    exact ⟨fun yes => ⟨cycleImage_regular f,(cycleImage_exact f).mpr yes⟩,fun yes => (cycleImage_exact f).mp yes.2⟩⟩

theorem regularJoint_npHard : NPHard encCycleState RegularJointSAT :=
  ThreeSAT_npHard.trans threeSAT_to_regularJoint

theorem P_eq_NP_of_image_solver (ask : CycleState → Bool)
    (native : ComputableInPolyTime ask encCycleState encBool)
    (correct : ∀ f, ask (cycleImage f) = true ↔ Satisfiable (cycleImage f))
    {A : Type} (enc : A ↪ List Bool) : P enc = NP enc :=
  PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (ask ∘ cycleImage) (native.comp cycleImage_poly)
    (fun f => (correct f).trans (cycleImage_exact f)) enc

theorem P_eq_NP_of_regular_solver (ask : CycleState → Bool)
    (native : ComputableInPolyTime ask encCycleState encBool)
    (correct : ∀ s, Regular s → (ask s = true ↔ Satisfiable s))
    {A : Type} (enc : A ↪ List Bool) : P enc = NP enc :=
  P_eq_NP_of_image_solver ask native (fun f => correct _ (cycleImage_regular f)) enc

end CanonicalResidual.NonGrowingPivot.Overlap.PairModes.LinearPacket.Hardness
