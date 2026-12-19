import ResidualColourPaletteBoundaryGateSymbolic
import ResidualColourPaletteBoundaryGateInterfaceNative

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.Symbolic

open Cslib.Logic.PL Cslib.Complexity
open Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth
open CanonicalResidual.BinaryFrameMonomials.SharedProjection (clauseCheck clauseCheck_poly)
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.UnitConsequences
  (rejects rejects_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open Interface (Names Region)

set_option maxRecDepth 6500
set_option maxHeartbeats 1550000

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev P := encPair (encPair L L) R
private abbrev Ps := encList P
private abbrev I := encPair Ps C
private abbrev V := encList N
private abbrev Vs := encList V
private abbrev RegionEnc := encPair I V
private abbrev O := GuardImplicationTable.encOracle
private abbrev D := encPair Ps (encPair C O)
private abbrev S := encPair D V
private abbrev M := encPair L B
private abbrev Ms := encList M
private abbrev Data := encPair L Ms
private abbrev F := encPair C C
private abbrev Prep := encPair C F
private abbrev Reply := encOption C
private abbrev Replies := encList Reply
private abbrev Iface := encPair I (encPair C Vs)

private theorem equality_poly : ComputableInPolyTime equality (encPair N L) C := by
  unfold equality flip
  fun_prop

private theorem marks_poly : ComputableInPolyTime marks V C := by
  have row : ComputableInPolyTime (fun x : Nat => [(x,true),(x,false)]) N R := by fun_prop
  exact ComputableInPolyTime.map row

private theorem links_poly :
    ComputableInPolyTime (fun p : (Literal Nat × List ChoiceBits) × Names => links p.1.1 p.1.2 p.2)
      (encPair Data V) C := by
  let J := encPair Data V
  let x := snd J N
  let tag := (fst Data V).comp (fst J N)
  let binding := substitution_time.comp (tag.prod x)
  let target := ((fst N B).comp binding).prod (bool_not.comp ((snd N B).comp binding))
  have row := equality_poly.comp (x.prod target)
  have create : ComputableInPolyTime
      (fun q : ((Literal Nat × List ChoiceBits) × Names) × Nat =>
        equality (q.2,SignedPropagationSubstitution.rename (substitution q.1.1.1 q.1.1.2) (q.2,true)))
      (encPair J N) C := by
    refine row.of_enc_eq ?_
    intro p
    apply congrArg C
    let s := substitution p.1.1.1 p.1.1.2 p.2
    change equality (p.2,(s.1,SignedPropagationSubstitution.signedValue true s.2)) =
      equality (p.2,(s.1,!s.2))
    have same (bit : Bool) : SignedPropagationSubstitution.signedValue true bit = !bit := by
      cases bit <;> rfl
    rw [same]
  exact flatMapWithInput
    (f := fun (q : (Literal Nat × List ChoiceBits) × Names) x =>
      equality (x,SignedPropagationSubstitution.rename (substitution q.1.1 q.1.2) (x,true)))
    (snd Data V) create

private theorem branch_poly :
    ComputableInPolyTime (fun p : Search × Literal Nat => branch p.1 p.2) (encPair S L) Reply := by
  let J := encPair S L
  let request := fst S L
  let d := (fst D V).comp request
  let ns := (snd D V).comp request
  let pin := snd S L
  let formula := (fst C O).comp ((snd Ps (encPair C O)).comp d)
  let oracle := (snd C O).comp ((snd Ps (encPair C O)).comp d)
  let packetList := (fst Ps (encPair C O)).comp d
  let rejectsPin := rejects_poly.comp (oracle.prod (cons' pin (const [])))
  let read := plan_time.comp ((oracle.prod pin).prod packetList)
  let ctx := fst J Ms
  let found := snd J Ms
  let chosen := (pin.comp ctx).prod found
  have reduced := reduced_board_time.comp (chosen.prod (formula.comp ctx))
  have eq := links_poly.comp (chosen.prod (ns.comp ctx))
  have finish := listAppend' reduced eq
  have dead := (optionSome C).comp (cons' (const []) (marks_poly.comp ns))
  exact rejectsPin.ite dead (optionMapWithInput
    (f := fun (p : Search × Literal Nat) bits => body p.1.1.2.1 p.2 bits ++ links p.2 bits p.1.2) read finish)

private theorem pivot_poly :
    ComputableInPolyTime (fun p : Search × Nat => atPivot p.1 p.2) (encPair S N) (encOption F) := by
  let J := encPair S N
  have source : ComputableInPolyTime Native.source N N := by unfold Native.source; fun_prop
  let pin := source.comp (snd S N)
  let input := fst S N
  let ask (b : Bool) := branch_poly.comp (input.prod (pin.prod (const (encOut := B) b)))
  let sub := fst J C
  let left := snd J C
  let right := (ask true).comp sub
  have highest := (left.comp (fst (encPair J C) C)).prod (snd (encPair J C) C)
  have ready := optionMapWithInput (f := fun (p : (Search × Nat) × CNF Nat) hi => (p.2,hi)) right highest
  let keep (p : Search × Nat) (lo : CNF Nat) : Option Phases :=
    (branch p.1 (Native.source p.2,true)).map (lo,·)
  refine (optionElimWithInput (body := keep) (ask false) (const none) ready).of_enc_eq ?_
  intro p
  change (encOption F)
    ((branch p.1 (Native.source p.2,false)).bind (keep p)) =
    (encOption F) ((branch p.1 (Native.source p.2,false)).elim none (keep p))
  cases branch p.1 (Native.source p.2,false) <;> rfl

private theorem narrow_poly : ComputableInPolyTime narrow (encList R) B := by
  unfold narrow
  exact allWithInput (test := fun (_ : CNF Nat) (c : Clause Nat) => decide (c.length ≤ 2)) id'
    (unary_le' ((length_list L).comp (snd (encList R) R)) (const 2))

theorem phases_poly : ComputableInPolyTime phases RegionEnc (encOption F) := by
  let r := fst I V
  let packetList := (fst Ps C).comp r
  let prepared := (prepare_time.comp r).prod (snd I V)
  let K := encPair (encList N) S
  have select := (pivot_time.comp packetList).prod prepared
  have data := (snd (encList N) S).comp (fst K N)
  have feed : ComputableInPolyTime (fun p : (List Nat × Search) × Nat => (p.1.2,p.2))
      (encPair K N) (encPair S N) := data.prod (snd K N)
  have query := pivot_poly.comp feed
  have scan := findSome_poly (encA := N) (encC := K) (encO := F)
    (offer := fun (p : List Nat × Search) v => atPivot p.2 v) (fst (encList N) S) query
  exact (narrow_poly.comp ((snd Ps C).comp r)).ite (scan.comp select) (const none)

theorem project_poly : ComputableInPolyTime project (encPair C V) C := by
  let K := encPair O V
  let stored := (GuardImplicationTable.build_poly.comp (fst C V)).prod (snd C V)
  let catalog := GuardPrivate.catalog_poly.comp (snd O V)
  let item := snd K R
  let ctx := (fst O V).comp (fst K R)
  have screen := filterWithInput (test := fun (p : GuardImplicationTable.Oracle × Names) c => clauseCheck p.1 c)
    catalog (clauseCheck_poly.comp (ctx.prod item))
  exact screen.comp stored

private theorem projected_poly :
    ComputableInPolyTime (fun p : Names × Phases => projected p.1 p.2) (encPair V F) F := by
  let data := snd V F
  let scope := fst V F
  have low := project_poly.comp (((fst C C).comp data).prod scope)
  have high := project_poly.comp (((snd C C).comp data).prod scope)
  exact low.prod high

theorem analyze_poly : ComputableInPolyTime analyze RegionEnc (encOption Prep) := by
  let context := (snd I V).comp (fst RegionEnc F)
  have asked := projected_poly.comp (context.prod (snd RegionEnc F))
  have answer := SharedProduct.prepare_poly.comp asked
  exact optionMapWithInput (f := fun (r : Region) q => SharedProduct.prepare (projected r.2 q)) phases_poly answer

private theorem test_poly : ComputableInPolyTime test Prep B := by
  let rest := snd C F
  let goals := listAppend' ((fst C C).comp rest) ((snd C C).comp rest)
  let input := encPair O C
  let stored := (GuardImplicationTable.build_poly.comp (fst C F)).prod goals
  let oracle := (fst O C).comp (fst input R)
  let row := snd input R
  have opposite : ComputableInPolyTime flip L L := by unfold flip; fun_prop
  let deny := (ComputableInPolyTime.map opposite).comp row
  have check := rejects_poly.comp (oracle.prod deny)
  have all := allWithInput (test := fun (p : GuardImplicationTable.Oracle × CNF Nat) (c : Clause Nat) =>
    rejects (p.1,c.map flip)) (snd O C) check
  exact all.comp stored

private theorem compress_poly : ComputableInPolyTime compress Prep Reply :=
  test_poly.ite ((optionSome C).comp (fst C F)) (const none)

theorem summarize_poly : ComputableInPolyTime summarize RegionEnc Reply := by
  have branch := compress_poly.comp (snd RegionEnc Prep)
  refine (optionElimWithInput (body := fun (_ : Region) p => compress p)
    analyze_poly (const none) branch).of_enc_eq ?_
  intro r
  unfold summarize
  cases analyze r <;> rfl

theorem assemble_poly {emit : Region → Option (CNF Nat)} (time : ComputableInPolyTime emit RegionEnc Reply) :
    ComputableInPolyTime (assemble emit) Iface Reply := by
  let J := encPair C Replies
  let external := (fst C Vs).comp (snd I (encPair C Vs))
  let summaryTime := (ComputableInPolyTime.map time).comp Interface.regions_poly
  let shelf := external.prod summaryTime
  let stored := snd C Replies
  have fields := allWithInput (test := fun (_ : CNF Nat × List (Option (CNF Nat))) p => p.isSome)
    stored (optionIsSome (snd J Reply))
  have read := optionGetDWithInput (id' (encIn := Reply)) (const (encOut := C) [])
  have flattenAnswers := (flatten R).comp ((ComputableInPolyTime.map read).comp stored)
  have inside : ComputableInPolyTime (fun q : CNF Nat × List (Option (CNF Nat)) => q.2.flatMap (·.getD []))
      (encPair C Replies) (encList R) := by
    simpa only [Function.comp_def,List.flatten_eq_flatMap,List.flatMap_map,id_eq] using flattenAnswers
  have output := (optionSome C).comp (listAppend' (fst C Replies) inside)
  exact (fields.ite output (const none)).comp shelf

theorem compile_poly : ComputableInPolyTime compile I Reply :=
  (narrow_poly.comp (snd Ps C)).ite ((assemble_poly summarize_poly).comp Interface.prepare_poly) (const none)

theorem run_poly : ComputableInPolyTime run I (encOption B) :=
  optionMapWithInput (f := fun (_ : Input) f => TwoSAT.solve f) compile_poly
    (TwoSAT.computableInPolyTime_solve.comp (snd I C))

private def sample (port : Nat) : Input :=
  ([(((0,true),(1,true)),[]),(((2,true),(3,true)),[])],
    [[(0,false),(8,false)],[(8,true),(0,true)],[(12,true),(4,true)],[(4,false),(12,false)],
      [(Native.left 0,true),(Native.left 1,true)],[(port,true),(16,true)]])

private def focus (q : Input) : Region :=
  ((Interface.regions (Interface.prepare q)).find? fun r => r.2.length == 3).getD (([],[]),[])

theorem recovered_control :
    Interface.run (sample (Native.right 0)) = none ∧ run (sample (Native.right 0)) = some true := by
  decide +kernel

theorem three_ports_obstruction :
    (focus (sample (Native.source 1))).2.length = 3 ∧
      ¬ ∃ g, ExactBinary (focus (sample (Native.source 1))) g := by
  let pivot := analyze (focus (sample (Native.source 1)))
  have shape : (focus (sample (Native.source 1))).2.length = 3 := by decide +kernel
  have ready : pivot.isSome = true := by revert pivot; decide +kernel
  have obstructed : pivot.any test = false := by revert pivot; decide +kernel
  obtain ⟨d,done⟩ := Option.isSome_iff_exists.mp ready
  refine ⟨shape,fun binary => ?_⟩
  rw [done] at obstructed
  exact Bool.false_ne_true (obstructed.symm.trans ((test_exact done).mpr binary))

theorem three_ports_no_binary_extension {g : CNF Nat} (thin : ∀ c ∈ g,c.length ≤ 2) :
    ¬ (∀ a, GuardedCoreProjection.Projects g (focus (sample (Native.source 1))).2 a ↔
        Projection (focus (sample (Native.source 1))) a) :=
  fun relation => three_ports_obstruction.2 (binary_hidden thin relation)

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.Symbolic
