import ResidualContextGroundSeparatorPair

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin BinaryTorsoPath
open SourceBackdoor (Names)
open TwoTerminal (bits)

private abbrev N := encNat
private abbrev B := encBool
private abbrev D := encPair B B
private abbrev Ns := encList N
private abbrev E := encPair N N
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev G := XORSAT.encoding
private abbrev F := encAffineEquation N
private abbrev M := encPair G C
private abbrev Q := encPair M E
private abbrev P := encList M
private abbrev O := encOption B
private abbrev H := encPair O O
private abbrev Profile := encPair H H
private abbrev V := encPair E (encPair P D)
private abbrev T := encPair E (encPair D M)

set_option maxHeartbeats 1500000
attribute [local irreducible] Factor.ground Factor.collect Factor.pieces packets side condition profile
  learn observe emit Feedback.Units.solveCNF Feedback.Units.attempt Raw.decode

theorem on_port_poly : ComputableInPolyTime (fun p : TwoCut.Pins × Nat => onPort p.1 p.2) (encPair E N) B := by
  let pair := fst E N
  let v := snd E N
  exact bool_or' (beq v pair.fst') (beq v pair.snd')

theorem graph_poly : ComputableInPolyTime graph Q (encPair C E) :=
  (Factor.incidence_graph_poly.comp (fst M E)).prod (snd M E)

theorem scopes_poly : ComputableInPolyTime scopes Q (encList Ns) := TwoCut.regions_poly.comp graph_poly

theorem guard_poly : ComputableInPolyTime guard Q M := by
  let eqn := snd Q F
  let clause := snd Q R
  let affineTest := on_port_poly.comp ((fst (encPair Q F) N).fst'.snd'.prod (snd (encPair Q F) N))
  let rowTest := on_port_poly.comp ((fst (encPair Q R) L).fst'.snd'.prod (snd (encPair Q R) L).fst')
  let testEqn := allWithInput (test := fun (p : Query × AffineEquation Nat) v => onPort p.1.2 v)
    (encAffineEquation_vars_polyTime N eqn) affineTest
  let testRow := allWithInput (test := fun (p : Query × Clause Nat) (l : Literal Nat) => onPort p.1.2 l.1) clause rowTest
  have board := filterWithInput (test := fun (q : Query) e => e.vars.all (onPort q.2)) (fst M E).fst' testEqn
  have frame := filterWithInput (test := fun (q : Query) r => r.all fun l => onPort q.2 l.1) (fst M E).snd' testRow
  exact board.prod frame

theorem packets_poly : ComputableInPolyTime packets Q P := by
  let step := Factor.part_poly.comp ((fst Q Ns).fst'.prod (snd Q Ns))
  exact (cons' guard_poly (mapWithInput (f := fun (q : Query) s => Factor.part q.1 s) scopes_poly step)).of_enc_eq
    (fun _ => by rw [packets])

theorem condition_poly : ComputableInPolyTime (fun p : TwoCut.Pins × Bits × Mixed => condition p.1 p.2.1 p.2.2)
    T M := by
  let p := fst E (encPair D M)
  let b := (snd E (encPair D M)).fst'
  let row := cons' (p.fst'.prod b.fst') (cons' (p.snd'.prod b.snd') (const (encOut := R) []))
  exact (ContextGround.rewrite_poly.comp ((snd E (encPair D M)).snd'.prod row)).of_enc_eq
    (fun _ => by rw [condition]; rfl)

theorem pieces_poly : ComputableInPolyTime (fun p : TwoCut.Pins × List Mixed × Bits => pieces p.1 p.2.1 p.2.2)
    V P := by
  let src := fst V M
  let part := snd V M
  let refinePart := (Factor.pieces_poly.comp Factor.ground_poly).comp condition_poly
  exact flatMapWithInput (f := fun (p : TwoCut.Pins × List Mixed × Bits) s =>
    Factor.pieces (Factor.ground (condition p.1 p.2.2 s))) (snd E (encPair P D)).fst'
    (refinePart.comp (src.fst'.prod (src.snd'.snd'.prod part)))

theorem side_poly (rank cap held width : Nat) :
    ComputableInPolyTime (fun p : TwoCut.Pins × List Mixed × Bits => side rank cap held width p.1 p.2.1 p.2.2)
      V O := (Factor.collect_poly rank cap held width).comp pieces_poly |>.of_enc_eq (fun _ => by rw [side]; rfl)

theorem profile_poly (rank cap held width : Nat) :
    ComputableInPolyTime (profile rank cap held width) Q Profile := by
  let p := fst E P
  let ps := snd E P
  let lookup (b : Bits) := (side_poly rank cap held width).comp (p.prod (ps.prod (const (encOut := D) b)))
  have four := ((lookup (false,false)).prod (lookup (false,true))).prod ((lookup (true,false)).prod (lookup (true,true)))
  exact (four.comp ((snd M E).prod packets_poly)).of_enc_eq (fun _ => by rw [profile]; rfl)

private theorem deny_poly : ComputableInPolyTime (fun p : TwoCut.Pins × Bits => deny p.1 p.2) (encPair E D) R := by
  let p := fst E D
  let b := snd E D
  let l := p.fst'.prod (bool_not.comp b.fst')
  let r := p.snd'.prod (bool_not.comp b.snd')
  exact cons' l (cons' r (const (encOut := R) []))

private theorem value_poly : ComputableInPolyTime (fun p : TwoCut.Profile × Bits => TwoCut.valueAt p.2 p.1)
    (encPair Profile D) O := by
  let r := fst Profile D
  let b := snd Profile D
  let row := b.fst'.ite r.snd' r.fst'
  exact b.snd'.ite row.snd' row.fst'

theorem emit_poly : ComputableInPolyTime (fun p : TwoCut.Pins × TwoCut.Profile => emit p.1 p.2)
    (encPair E Profile) C := by
  let U := encPair E Profile
  let status := value_poly.comp ((fst U D).snd'.prod (snd U D))
  have chosen := filterWithInput (test := fun (p : TwoCut.Pins × TwoCut.Profile) b => TwoCut.valueAt b p.2 == some false)
    (const (encOut := encList D) bits) (beq status (const (encOut := O) (some false)))
  exact (mapWithInput (f := fun (p : TwoCut.Pins × TwoCut.Profile) b => deny p.1 b) chosen
    (deny_poly.comp ((fst U D).fst'.prod (snd U D)))).of_enc_eq (fun _ => by rw [emit]; rfl)

theorem observe_poly (rank cap held width : Nat) : ComputableInPolyTime (observe rank cap held width) Q C :=
  (emit_poly.comp ((snd M E).prod (profile_poly rank cap held width))).of_enc_eq (fun _ => by rw [observe]; rfl)

theorem ordered_pairs_poly : ComputableInPolyTime orderedPairs Ns (encList E) := by
  let K := encPair Ns N
  let s := fst Ns N
  let v := snd Ns N
  let left := (fst K N).snd'
  let right := snd K N
  have tail := filterWithInput (test := fun (p : List Nat × Nat) w => Decidable.decide (p.2 < w)) s
    (binary_lt' left right)
  have pairs := mapWithInput (f := fun (p : List Nat × Nat) w => (p.2,w)) tail (left.prod right)
  exact flatMapWithInput (f := fun (vs : List Nat) v => (vs.filter fun w => Decidable.decide (v < w)).map (v,·)) id' pairs

theorem learn_poly (rank cap held width : Nat) : ComputableInPolyTime (learn rank cap held width) M C :=
  (flatMapWithInput (f := fun (s : Mixed) p => observe rank cap held width (s,p))
    (ordered_pairs_poly.comp Split.candidates_poly) (observe_poly rank cap held width)).of_enc_eq
    (fun _ => by rw [learn]; rfl)

theorem enrich_poly (rank cap held width : Nat) : ComputableInPolyTime (enrich rank cap held width) M M :=
  (fst G C).prod (listAppend' (snd G C) (learn_poly rank cap held width))

theorem attempt_poly (rank cap held width : Nat) : ComputableInPolyTime (attempt rank cap held width) M O :=
  (Feedback.Units.attempt_poly rank cap held width).comp (enrich_poly rank cap held width)

theorem solve_cnf_poly (rank cap held width : Nat) : ComputableInPolyTime (solveCNF rank cap held width) C O :=
  CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly (Feedback.Units.solve_cnf_poly rank cap held width)
    ((attempt_poly rank cap held width).comp Raw.decode_poly)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Pair
