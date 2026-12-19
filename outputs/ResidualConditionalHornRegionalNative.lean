import ResidualConditionalHornRegionalDecision
import ResidualConditionalHornTwoPinsNative
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoNative

namespace CanonicalResidual.ConditionalHornPairs.Regional

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin.Cofactor.HornBlock
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction
open SourceTorso (regions regions_poly boundary boundary_poly binaryRows binary_rows_poly assemble_poly)
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases.PairSearch
  (ternary ternary_poly)
open BinaryTorsoPath.Mixed (orElse_poly)

set_option maxRecDepth 19500
set_option maxHeartbeats 1550000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev Ns := encList N
private abbrev Groups := encList Ns
private abbrev P := encPair C C
private abbrev F := encPair C Ns
private abbrev OC := encOption C
private abbrev O := encOption B
private abbrev Reports := encList OC

private theorem internal_poly :
    ComputableInPolyTime (fun p : List Names × Row => internal p.1 p.2) (encPair Groups R) B := by
  let input := encPair Groups R
  let frame := encPair input Ns
  let live := bool_not.comp ((listIsEmpty (encA := L) (encL := R)).comp (snd Groups R))
  let member := contains (fst frame L).snd' (snd frame L).fst'
  have enclosed : ComputableInPolyTime (fun p : (List Names × Row) × Names =>
      p.1.2.all (fun l => p.2.contains l.1)) frame B :=
    allWithInput (test := fun (p : (List Names × Row) × Names) l => p.2.contains l.1)
      (fst input Ns).snd' member
  let existsGroup := anyWithInput (test := fun (p : List Names × Row) b =>
    p.2.all (fun l => b.contains l.1)) (fst Groups R) enclosed
  exact bool_and' live existsGroup

attribute [local irreducible] internal in
private theorem distribute_poly :
    ComputableInPolyTime (fun p : List Names × Rows => distribute p.1 p.2) (encPair Groups C) P := by
  let input := encPair Groups C
  let candidate := snd input R
  let same := internal_poly.comp ((fst input R).fst'.prod candidate)
  let localRows := filterWithInput (test := fun (p : List Names × Rows) r => internal p.1 r)
    (snd Groups C) same
  let outerRows := filterWithInput (test := fun (p : List Names × Rows) r => !internal p.1 r)
    (snd Groups C) (bool_not.comp same)
  exact outerRows.prod localRows

attribute [local irreducible] distribute regions binaryRows ternary in
theorem partition_poly : ComputableInPolyTime partition C P := by
  let base := fst C C
  let body := snd C C
  let moved := distribute_poly.comp ((regions_poly.comp body).prod base)
  exact (moved.fst'.prod (listAppend' body moved.snd')).comp (binary_rows_poly.prod ternary_poly)

attribute [local irreducible] Orientation.decideHorn TwoPins.search in
theorem decide_region_poly : ComputableInPolyTime decideRegion C O :=
  orElse_poly Orientation.decideHorn_poly TwoPins.search_poly

theorem words_poly : ComputableInPolyTime words Ns (encList R) := by
  have count := unary_min' (length_list N) (const 2)
  have bound : PolyBounded (fun ps : Names => (Ns ps).length) (fun ps => 2 ^ min ps.length 2) :=
    (PolyBounded.const 4).mono fun ps => Nat.pow_le_pow_right (by decide : 0 < 2) (min_le_right _ _)
  have bits := bitsEnumList_of_polyBounded count bound
  let zip := (ComputableInPolyTime.zip N B).comp ((fst Ns encBits).prod (bitsToList.comp (snd Ns encBits)))
  exact mapWithInput (f := fun (p : Names) word => p.zip word) bits zip

private theorem deny_poly : ComputableInPolyTime SourceTorso.deny R R :=
  map ((fst N B).prod (bool_not.comp (snd N B)))

attribute [local irreducible] CNF.restrictList decideRegion SourceTorso.deny in
theorem report_poly :
    ComputableInPolyTime (fun p : Rows × List Lit => report p.1 p.2) (encPair C R) OC := by
  let input := encPair C R
  let flag := snd input B
  let clause := deny_poly.comp (fst input B).snd'
  let output := flag.ite (const (encOut := C) []) (cons' clause (const []))
  let solve := decide_region_poly.comp SemanticSupport.FloodClosure.restrictList_poly
  exact optionMapWithInput (f := fun p bit => if bit then [] else [SourceTorso.deny p.2]) solve output

attribute [local irreducible] SourceTorso.assemble in
theorem finish_reports_poly :
    ComputableInPolyTime (fun p : Rows × List (Option Rows) => finishReports p.1 p.2)
      (encPair C Reports) OC := by
  let cfg := encPair C Reports
  have good := allWithInput (test := fun (_ : Rows × List (Option Rows)) r => r.isSome)
    (snd C Reports) ((snd cfg OC).optionIsSome)
  exact good.ite ((optionSome C).comp assemble_poly) (const none)

attribute [local irreducible] words report finishReports in
theorem local_packet_poly :
    ComputableInPolyTime (fun p : Rows × Names => localPacket p.1 p.2) F OC := by
  let input := fst F R
  let pin := snd F R
  let flags := mapWithInput (f := fun (p : Rows × Names) pins => report p.1 pins)
    (words_poly.comp (snd C Ns)) (report_poly.comp (input.fst'.prod pin))
  let size := (length_list N).comp (snd C Ns)
  let decide := finish_reports_poly.comp ((const (encOut := C) []).prod flags)
  exact ((unary_le' size (const 2)).ite decide (const none)).of_enc_eq
    (fun _ => by simp only [Function.comp_apply,decide_eq_true_eq]; rfl)

attribute [local irreducible] TwoTerminal.localRows boundary CNF.distinctVars localPacket in
private theorem send_poly :
    ComputableInPolyTime (fun q : Parts × Names => send q.1 q.2) (encPair P Ns) OC := by
  let input := fst P Ns
  let block := snd P Ns
  let names := (CNF.computableInPolyTime_distinctVars N).comp input.fst'
  let ports := boundary_poly.comp (names.prod block)
  let slice := TwoTerminal.localRows_poly.comp (input.snd'.prod block)
  exact local_packet_poly.comp (slice.prod ports)

attribute [local irreducible] send regions finishReports in
theorem compile_parts_poly : ComputableInPolyTime compileParts P OC := by
  let outputs := mapWithInput (f := send) (regions_poly.comp (snd C C)) send_poly
  exact finish_reports_poly.comp ((fst C C).prod outputs)

attribute [local irreducible] partition compileParts in
theorem compile_poly : ComputableInPolyTime compile C OC :=
  (computableInPolyTime_all_length_le 3).ite (compile_parts_poly.comp partition_poly) (const none)

attribute [local irreducible] compile TwoSAT.solve in
theorem run_poly : ComputableInPolyTime run C O :=
  optionMapWithInput (f := fun (_ : Rows) g => TwoSAT.solve g) compile_poly
    (TwoSAT.computableInPolyTime_solve.comp (snd C C))

attribute [local irreducible] run TwoPins.solve in
theorem solve_poly : ComputableInPolyTime solve C O := orElse_poly run_poly TwoPins.solve_poly

#print axioms partition_poly
#print axioms local_packet_poly
#print axioms compile_parts_poly
#print axioms compile_poly
#print axioms run_poly
#print axioms solve_poly

end CanonicalResidual.ConditionalHornPairs.Regional
