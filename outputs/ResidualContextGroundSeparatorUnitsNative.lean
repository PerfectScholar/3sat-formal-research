import ResidualContextGroundSeparatorUnits

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Feedback.Units

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Function
open PhaseJoin
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

private abbrev M := Closure.encoding
private abbrev N := encNat
private abbrev Ns := encList N
private abbrev B := encBool
private abbrev O := encOption B
private abbrev C := encCNF
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev Q := encPair M N
private abbrev P := encList M
private abbrev V := encPair N P
private abbrev W := encPair O O
private abbrev A := encPair M (encPair Ns R)

set_option maxHeartbeats 1000000
attribute [local irreducible] Separator.side Separator.packets observe emit ContextGround.rewrite scanOffers
  cycle Closure.solveDecoded Closure.solveCNF Raw.decode

private theorem alternatives_poly : ComputableInPolyTime ContextGround.alternatives N R := by
  let sign (bit : Bool) := (id' (encIn := N)).prod (const (encOut := B) bit)
  exact cons' (sign false) (cons' (sign true) (const (encOut := R) []))

private theorem signs_poly : ComputableInPolyTime (fun xs : List Nat => xs.flatMap ContextGround.alternatives) Ns R :=
  flatMapWithInput (f := fun (_ : List Nat) v => ContextGround.alternatives v) id'
    (alternatives_poly.comp (snd Ns N))

theorem plan_poly : ComputableInPolyTime plan M A := by
  let start := (id' (encIn := M)).prod Split.candidates_poly
  let names := snd M Ns
  exact (((fst M Ns).prod (names.prod (signs_poly.comp names))).comp start).of_enc_eq (fun _ => rfl)

theorem emit_poly : ComputableInPolyTime (fun p : Nat × Profile => emit p.1 p.2) (encPair N W) R :=
  ((flatten L).comp forbid_poly).of_enc_eq (fun _ => by rw [emit]; rfl)

theorem observe_poly (rank cap held width : Nat) :
    ComputableInPolyTime (observe rank cap held width) Q R := by
  let v := fst N P
  let packets := snd N P
  let replyAt (b : Bool) : ComputableInPolyTime (fun x : Nat × List Mixed =>
      Separator.side rank cap held width x.1 x.2 b) V O :=
    (Separator.side_poly rank cap held width).comp (v.prod (packets.prod (const (encOut := B) b)))
  have reply := emit_poly.comp (v.prod ((replyAt false).prod (replyAt true)))
  exact (reply.comp ((snd M N).prod Separator.packets_poly)).of_enc_eq (fun _ => by rw [observe]; rfl)

theorem render_poly :
    ComputableInPolyTime (fun p : Mixed × Clause Nat => render p.1 p.2) (encPair M R) M :=
  ContextGround.rewrite_poly

theorem scan_offers_poly (rank cap held width : Nat) :
    ComputableInPolyTime (fun p : Mixed × List Nat × Clause Nat => scanOffers rank cap held width p.1 p.2.1 p.2.2)
      A R := by
  let K := encPair M Ns
  let s := fst M (encPair Ns R)
  let args := snd M (encPair Ns R)
  let current := render_poly.comp (s.prod args.snd')
  let request := (fst K N).fst'.prod (snd K N)
  have scan := flatMapWithInput (f := fun (q : Mixed × List Nat) v => observe rank cap held width (q.1,v))
    (snd M Ns) ((observe_poly rank cap held width).comp request)
  exact (scan.comp (current.prod args.fst')).of_enc_eq (fun _ => by rw [scanOffers]; rfl)

theorem collect_poly :
    ComputableInPolyTime (fun p : Clause Nat × Clause Nat × Clause Nat => collect p.1 p.2.1 p.2.2)
      (encPair R (encPair R R)) R := by
  let I := encPair R (encPair R R)
  let input := fst I L
  let l := snd I L
  exact filterWithInput (test := fun (p : Clause Nat × Clause Nat × Clause Nat) l =>
    p.2.1.contains l || p.2.2.contains l) (fst R (encPair R R))
    (bool_or' (contains input.snd'.fst' l) (contains input.snd'.snd' l))

theorem cycle_poly (rank cap held width : Nat) :
    ComputableInPolyTime (fun p : Plan × Clause Nat => cycle rank cap held width p.1 p.2) (encPair A R) R := by
  let p := fst A R
  let known := snd A R
  let prepared := p.fst'.prod (p.snd'.fst'.prod known)
  let reports := (scan_offers_poly rank cap held width).comp prepared
  exact (collect_poly.comp (p.snd'.snd'.prod (known.prod reports))).of_enc_eq (fun _ => by rw [cycle]; rfl)

theorem run_plan_poly (rank cap held width : Nat) :
    ComputableInPolyTime (runPlan rank cap held width) A R := by
  let tokens := (snd M (encPair Ns R)).snd'
  have code := iterateWith (step := cycle rank cap held width) (id' (encIn := A))
    ((length_list L).comp tokens) (const (encOut := R) []) (cycle_poly rank cap held width)
    tokens.polyBounded_length (fun p i _ => length_encList_sublist L (cycle_round_sublist rank cap held width p i))
  exact code

theorem run_poly (rank cap held width : Nat) : ComputableInPolyTime (run rank cap held width) M R :=
  (run_plan_poly rank cap held width).comp plan_poly

theorem attempt_poly (rank cap held width : Nat) : ComputableInPolyTime (attempt rank cap held width) M O :=
  (Closure.solve_decoded_poly rank cap held width).comp
    (render_poly.comp ((id' (encIn := M)).prod (run_poly rank cap held width)))

theorem solve_cnf_poly (rank cap held width : Nat) :
    ComputableInPolyTime (solveCNF rank cap held width) C O :=
  CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly (Closure.solve_cnf_poly rank cap held width)
    ((attempt_poly rank cap held width).comp Raw.decode_poly)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Feedback.Units
