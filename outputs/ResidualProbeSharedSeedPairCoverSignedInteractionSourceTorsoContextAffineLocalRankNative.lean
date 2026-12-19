import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRank
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SourceBackdoor (Names)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev Ns := encList N
private abbrev Ss := encList Ns
private abbrev P := encList R
private abbrev C := encCNF
private abbrev G := XORSAT.encoding
private abbrev E := PhaseJoin.AffineRows.encEqn
private abbrev S := encPair G C
private abbrev LayoutEnc := encPair Ss C
private abbrev OS := encOption S
private abbrev O := encOption B
private abbrev OC := encOption C
private abbrev H := encPair R O
private abbrev RepliesEnc := encList H
private abbrev Reports := encList OC
private abbrev Q := encPair C (encPair S Ns)

set_option maxHeartbeats 1750000

theorem incidence_poly : ComputableInPolyTime incidence G C :=
  map ((map ((id' (encIn := N)).prod (const (encOut := B) true))).comp
    (encAffineEquation_vars_polyTime encNat id'))

theorem sites_poly : ComputableInPolyTime sites G Ss := regions_poly.comp incidence_poly

theorem touches_poly : ComputableInPolyTime (fun p : Names × AffineEquation Nat => touches p.1 p.2)
    (encPair Ns E) B := by
  let input := fst (encPair Ns E) N
  exact anyWithInput (test := fun (p : Names × AffineEquation Nat) v => p.1.contains v)
    (snd Ns E).fst' (contains input.fst' (snd (encPair Ns E) N))

theorem inside_poly : ComputableInPolyTime (fun p : Names × Clause Nat => inside p.1 p.2) (encPair Ns R) B := by
  let r := snd Ns R
  let input := fst (encPair Ns R) L
  let names := allWithInput (test := fun (p : Names × Clause Nat) l => p.1.contains l.1)
    r (contains input.fst' (snd (encPair Ns R) L).fst')
  exact bool_and' (bool_not.comp ((listIsEmpty' L).comp r)) names

theorem cross_poly : ComputableInPolyTime (fun p : Sites × CNF Nat => cross p.1 p.2) (encPair Ss C) C := by
  let data := encPair (encPair Ss C) R
  let q := fst data Ns
  let b := snd data Ns
  have owned : ComputableInPolyTime
      (fun p : (Sites × CNF Nat) × Clause Nat => p.1.1.any fun b => inside b p.2) data B :=
    anyWithInput (test := fun (p : (Sites × CNF Nat) × Clause Nat) b => inside b p.2)
      (fst (encPair Ss C) R).fst' (inside_poly.comp (b.prod q.snd'))
  exact filterWithInput (test := fun (p : Sites × CNF Nat) r => !(p.1.any fun b => inside b r))
    (snd Ss C) (bool_not.comp owned)

theorem layout_poly : ComputableInPolyTime layout S LayoutEnc := by
  let base := (sites_poly.comp (fst G C)).prod (snd G C)
  exact (((fst Ss C).prod cross_poly).comp base).of_enc_eq (fun _ => rfl)

theorem piece_poly : ComputableInPolyTime (fun p : Mixed × Names => piece p.1 p.2) (encPair S Ns) S := by
  let q := encPair S Ns
  let left := fst q E
  let right := fst q R
  let eqs := filterWithInput (test := fun (p : Mixed × Names) e => touches p.2 e)
    (fst S Ns).fst' (touches_poly.comp (left.snd'.prod (snd q E)))
  let rows := filterWithInput (test := fun (p : Mixed × Names) r => inside p.2 r)
    (fst S Ns).snd' (inside_poly.comp (right.snd'.prod (snd q R)))
  exact eqs.prod rows

theorem project_poly :
    ComputableInPolyTime (fun p : Mixed × Names => project p.1 p.2) (encPair S Ns) S :=
  (PhaseJoin.AffineRows.project_poly.comp ((fst S Ns).fst'.prod AffineAbsorption.hidden_poly)).prod (fst S Ns).snd'

theorem prepare_poly :
    ComputableInPolyTime (fun p : Mixed × Names => prepare p.1 p.2) (encPair S Ns) OS := by
  let core := fst S G
  let known := snd S G
  let world := encList E
  let consistent := XORSAT.computableInPolyTime_solve.comp (listAppend' (fst S world).fst' (snd S world))
  let chosen := AffineRelativeBasis.select_poly.comp (known.prod core.fst')
  let pack := project_poly.prod (AffineFrameConsequences.hull_poly.comp (fst S Ns).snd')
  let output := (optionSome S).comp (chosen.prod core.snd')
  exact ((consistent.ite output (const none)).comp pack).of_enc_eq (fun _ => rfl)

private theorem units_poly : ComputableInPolyTime ProjectedPins.units R C :=
  map (cons' id' (const []))

attribute [local irreducible] AffineRelativeBasis.solveBudget phase prepare

theorem phase_poly (rankCap : Nat) :
    ComputableInPolyTime (fun p : Option Mixed × Pins => phase rankCap p.1 p.2) (encPair OS R) O := by
  let v := snd (encPair OS R) S
  let pins := (fst (encPair OS R) S).snd'
  let attached := listAppend' v.snd' (units_poly.comp pins)
  have run : ComputableInPolyTime (fun p : (Option Mixed × Pins) × Mixed =>
      AffineRelativeBasis.solveBudget rankCap (p.2.1,p.2.2 ++ ProjectedPins.units p.1.2))
      (encPair (encPair OS R) S) O :=
    (AffineRelativeBasis.solveBudget_poly rankCap).comp (v.fst'.prod attached)
  refine (optionElimWithInput (body := fun (p : Option Mixed × Pins) (s : Mixed) =>
    AffineRelativeBasis.solveBudget rankCap (s.1,s.2 ++ ProjectedPins.units p.2))
    (fst OS R) (const (some false)) run).of_enc_eq ?_
  intro p
  unfold phase
  cases p.1 <;> rfl

theorem replies_poly (rankCap : Nat) : ComputableInPolyTime
    (fun p : Option Mixed × Phases => replies rankCap p.1 p.2) (encPair OS P) RepliesEnc := by
  let input := fst (encPair OS P) R
  let pins := snd (encPair OS P) R
  let answer := (phase_poly rankCap).comp (input.fst'.prod pins)
  exact mapWithInput (f := fun (p : Option Mixed × Phases) pins => (pins,phase rankCap p.1 pins))
    (snd OS P) (pins.prod answer)

theorem positives_poly : ComputableInPolyTime positives RepliesEnc P :=
  (map (fst R O)).comp (filter (beq (snd R O) (const (some true))))

theorem finish_packet_poly :
    ComputableInPolyTime (fun p : Names × Phases × Replies => finishPacket p.1 p.2.1 p.2.2)
      (encPair Ns (encPair P RepliesEnc)) OC := by
  let payload := encPair P RepliesEnc
  let data := encPair Ns payload
  let replies := (snd Ns payload).snd'
  let checked := allWithInput (test := fun (_ : Names × Phases × Replies) r => r.2.isSome)
    replies (snd data H).snd'.optionIsSome
  let accepted := positives_poly.comp replies
  let summary := Context.summarize_poly.comp ((fst Ns payload).prod ((snd Ns payload).fst'.prod accepted))
  exact (checked.ite summary (const none)).of_enc_eq (fun _ => by simp only [finishPacket,Function.comp_apply])

attribute [local irreducible] ProjectedPins.run finishPacket packet build layout

theorem inspect_poly (rankCap phaseCap : Nat) :
    ComputableInPolyTime (fun p : CNF Nat × Mixed × Names => inspect rankCap phaseCap p.1 p.2.1 p.2.2)
      Q OC := by
  let base := fst C (encPair S Ns)
  let site := snd C (encPair S Ns)
  let listed := ProjectedPins.run_poly.comp ((base.prod (const (encOut := encUnary) phaseCap)).prod site.snd')
  let data := fst Q P
  let phases := snd Q P
  let prepared := prepare_poly.comp data.snd'
  let answers := (replies_poly rankCap).comp (prepared.prod phases)
  let finish := finish_packet_poly.comp (data.snd'.snd'.prod (phases.prod answers))
  refine (optionElimWithInput (body := fun (p : CNF Nat × Mixed × Names) phases =>
    finishPacket p.2.2 phases (replies rankCap (prepare p.2.1 p.2.2) phases))
    listed (const none) finish).of_enc_eq ?_
  intro p
  unfold inspect
  cases h : ProjectedPins.run (p.1,phaseCap) p.2.2 <;> simp only [Function.comp_apply,h,Option.elim_some,
    Option.elim_none,Option.bind_some,Option.bind_none]

theorem packet_poly (rankCap phaseCap : Nat) : ComputableInPolyTime
    (fun p : (Mixed × CNF Nat × Names) × Names => packet rankCap phaseCap p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair S (encPair C Ns)) Ns) OC := by
  let data := fst (encPair S (encPair C Ns)) Ns
  let block := snd (encPair S (encPair C Ns)) Ns
  let mixed := piece_poly.comp (data.fst'.prod block)
  let ports := boundary_poly.comp (data.snd'.snd'.prod block)
  unfold packet
  exact (inspect_poly rankCap phaseCap).comp (data.snd'.fst'.prod (mixed.prod ports))

theorem build_poly (rankCap phaseCap : Nat) : ComputableInPolyTime
    (fun p : Mixed × Layout => build rankCap phaseCap p.1 p.2) (encPair S LayoutEnc) Reports := by
  let data := fst (encPair S LayoutEnc) Ns
  let block := snd (encPair S LayoutEnc) Ns
  let base := data.snd'.snd'
  let global := (CNF.computableInPolyTime_distinctVars encNat).comp base
  let input := (data.fst'.prod (base.prod global)).prod block
  unfold build
  exact mapWithInput (f := fun (p : Mixed × Layout) b =>
    packet rankCap phaseCap p.1 p.2.2 p.2.2.distinctVars b)
    (snd S LayoutEnc).fst' ((packet_poly rankCap phaseCap).comp input)

theorem compile_poly (rankCap phaseCap : Nat) :
    ComputableInPolyTime (compile rankCap phaseCap) S OC := by
  let thin := (computableInPolyTime_all_length_le 2).comp (snd G C)
  let live := XORSAT.computableInPolyTime_solve.comp (fst G C)
  let prepared := (id' (encIn := S)).prod layout_poly
  let inner := Context.finish_poly.comp ((snd S LayoutEnc).snd'.prod (build_poly rankCap phaseCap))
  let matched := inner.comp prepared
  exact (thin.ite (live.ite matched (const (some ([[]] : CNF Nat)))) (const none)).of_enc_eq (fun _ => rfl)

theorem attempt_poly (rankCap phaseCap : Nat) :
    ComputableInPolyTime (attempt rankCap phaseCap) S O :=
  optionMapWithInput (f := fun (_ : Mixed) g => TwoSAT.solve g) (compile_poly rankCap phaseCap)
    (TwoSAT.computableInPolyTime_solve.comp (snd S C))

theorem solve_mixed_poly (rankCap phaseCap : Nat) : ComputableInPolyTime (solveMixed rankCap phaseCap) S O :=
  (BinaryTorsoPath.Mixed.orElse_poly (AffineRelativeBasis.solveRank_poly rankCap)
    (attempt_poly rankCap phaseCap)).of_enc_eq (fun _ => rfl)

theorem solve_cnf_poly (rankCap phaseCap : Nat) : ComputableInPolyTime (solveCNF rankCap phaseCap) C O := by
  refine (optionElimWithInput (body := fun (_ : CNF Nat) s => solveMixed rankCap phaseCap s)
    Affine.compile_poly (const none) ((solve_mixed_poly rankCap phaseCap).comp (snd C S))).of_enc_eq ?_
  intro f
  unfold solveCNF
  cases Affine.compile f <;> rfl

theorem from_sat_poly (rankCap phaseCap cap oldCap : Nat) :
    ComputableInPolyTime (fromSAT rankCap phaseCap cap oldCap) C O :=
  (BinaryTorsoPath.Mixed.orElse_poly (Horn.from_sat_poly cap oldCap)
    (solve_cnf_poly rankCap phaseCap)).of_enc_eq (fun _ => rfl)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank
