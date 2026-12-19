import ResidualColourSquareParity

namespace CanonicalResidual.ColourApexFold.SquareParity

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime PhaseJoin
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank (Mixed)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation

private abbrev N := encNat
private abbrev Ns := encList N
private abbrev E := encPair N N
private abbrev H := encPair Ns (encList E)
private abbrev Three := encPair N E
private abbrev Four := encPair N Three
private abbrev Squares := encList Four
private abbrev C := encCNF
private abbrev M := encPair XORSAT.encoding C
private abbrev O := encOption encBool

set_option maxHeartbeats 1350000

private theorem ahead_poly : ComputableInPolyTime (fun p : Graph × Nat × Nat => ahead p.1 p.2.1 p.2.2)
    (encPair H E) Ns := by
  let g := fst H E
  let ask := snd H E
  let links := shadows_poly.comp (g.prod ask.fst')
  let p := fst (encPair H E) N
  let v := snd (encPair H E) N
  exact filterWithInput (test := fun (s : Graph × Nat × Nat) v => s.2.2 < v)
    links (binary_lt' p.snd'.snd' v)

private theorem closes_poly : ComputableInPolyTime (fun p : Graph × Square => closes p.1 p.2)
    (encPair H Four) encBool := by
  let g := fst H Four
  let q := snd H Four
  let a := q.fst'
  let b := q.snd'.fst'
  let c := q.snd'.snd'.fst'
  let d := q.snd'.snd'.snd'
  let differentLeft := bool_not.comp (beq b c)
  let differentRight := bool_not.comp (beq c d)
  let linked := adjacent_poly.comp (g.prod (d.prod a))
  exact bool_and' (bool_and' (bool_and' (binary_lt' b d) differentLeft) differentRight) linked

private theorem endings_poly : ComputableInPolyTime (fun p : Graph × Nat × Nat × Nat =>
    ((ahead p.1 p.2.2.2 p.2.1).filter fun d => closes p.1 (p.2.1,p.2.2.1,p.2.2.2,d)).map
      fun d => (p.2.1,p.2.2.1,p.2.2.2,d)) (encPair H Three) Squares := by
  let g := fst H Three
  let q := snd H Three
  let next := ahead_poly.comp (g.prod (q.snd'.snd'.prod q.fst'))
  let p := fst (encPair H Three) N
  let d := snd (encPair H Three) N
  let names := p.snd'.fst'.prod (p.snd'.snd'.fst'.prod (p.snd'.snd'.snd'.prod d))
  let okay := closes_poly.comp (p.fst'.prod names)
  exact mapWithInput (filterWithInput next okay) names

private theorem tails_poly : ComputableInPolyTime (fun p : Graph × Nat × Nat =>
    (ahead p.1 p.2.2 p.2.1).flatMap fun c =>
      ((ahead p.1 c p.2.1).filter fun d => closes p.1 (p.2.1,p.2.2,c,d)).map
        fun d => (p.2.1,p.2.2,c,d)) (encPair H E) Squares := by
  let g := fst H E
  let q := snd H E
  let next := ahead_poly.comp (g.prod (q.snd'.prod q.fst'))
  let p := fst (encPair H E) N
  let c := snd (encPair H E) N
  exact flatMapWithInput next
    (endings_poly.comp (p.fst'.prod (p.snd'.fst'.prod (p.snd'.snd'.prod c))))

private theorem walks_poly : ComputableInPolyTime (fun p : Graph × Nat =>
    (ahead p.1 p.2 p.2).flatMap fun b => (ahead p.1 b p.2).flatMap fun c =>
      ((ahead p.1 c p.2).filter fun d => closes p.1 (p.2,b,c,d)).map
        fun d => (p.2,b,c,d)) (encPair H N) Squares := by
  let g := fst H N
  let a := snd H N
  let next := ahead_poly.comp (g.prod (a.prod a))
  let p := fst (encPair H N) N
  let b := snd (encPair H N) N
  exact flatMapWithInput next (tails_poly.comp (p.fst'.prod (p.snd'.prod b)))

theorem squares_poly : ComputableInPolyTime squares H Squares :=
  flatMapWithInput (fst Ns (encList E)) walks_poly

private theorem label_poly : ComputableInPolyTime (fun p : Nat × Edge => label p.1 p.2.1 p.2.2)
    (encPair N E) N := by
  let n := fst N E
  let u := (snd N E).fst'
  let v := (snd N E).snd'
  exact ApexLift.label_poly.comp (n.prod ((binary_min' u v).prod (binary_max' u v)))

private theorem row_poly : ComputableInPolyTime (fun p : Nat × Square => row p.1 p.2)
    (encPair N Four) (encAffineEquation N) := by
  let n := fst N Four
  let q := snd N Four
  let a := q.fst'
  let b := q.snd'.fst'
  let c := q.snd'.snd'.fst'
  let d := q.snd'.snd'.snd'
  let ab := label_poly.comp (n.prod (a.prod b))
  let bc := label_poly.comp (n.prod (b.prod c))
  let cd := label_poly.comp (n.prod (c.prod d))
  let da := label_poly.comp (n.prod (d.prod a))
  let names := cons' ab (cons' bc (cons' cd (cons' da (const ([] : List Nat)))))
  let last := bool_xor.comp ((binary_lt' d c).prod (binary_lt' a d))
  let middle := bool_xor.comp ((binary_lt' c b).prod last)
  let parity := bool_xor.comp ((binary_lt' b a).prod middle)
  exact (encAffineEquation_mk_polyTime N names parity).of_enc_eq
    (fun p => by rcases p with ⟨n,a,b,c,d⟩; simp [row,List.sum_cons]; rfl)

attribute [local irreducible] row squares ApexLift.bound in
set_option maxHeartbeats 250000 in
theorem system_poly : ComputableInPolyTime system H XORSAT.encoding := by
  change ComputableInPolyTime (fun g : Graph => (squares g).map (row (ApexLift.bound g)))
    H (encList (encAffineEquation N))
  let P := encPair N Squares
  let p := fst P Four
  let q := snd P Four
  have makeRow : ComputableInPolyTime (fun a : (Nat × List Square) × Square => row a.1.1 a.2)
      (encPair P Four) (encAffineEquation N) :=
    row_poly.comp (p.fst'.prod q)
  have makeRows := mapWithInput (f := fun p q => row p.1 q) (snd N Squares) makeRow
  exact makeRows.comp (ApexLift.bound_poly.prod squares_poly)

theorem rejects_poly : ComputableInPolyTime rejects H encBool :=
  bool_not.comp (XORSAT.computableInPolyTime_solve.comp system_poly)

theorem attempt_poly : ComputableInPolyTime attempt M O := by
  have test := rejects_poly.comp (snd M H)
  have result := test.ite (const (encOut := O) (some false)) (const none)
  have res := optionMapWithInput (f := fun (_ : Mixed) g => if rejects g then some false else none) read_graph_poly result
  exact (optionGetDWithInput res (const (encOut := O) none)).of_enc_eq
    (fun s => by cases h : readGraph s <;> simp [attempt,h])

theorem solve_cnf_poly (rank cap held width : Nat) : ComputableInPolyTime (solveCNF rank cap held width) C O :=
  CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly (attempt_poly.comp Raw.decode_poly)
    (LayerWinding.solve_cnf_poly rank cap held width)

end CanonicalResidual.ColourApexFold.SquareParity
