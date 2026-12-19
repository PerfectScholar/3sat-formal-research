import ResidualColourDiamondReduction

namespace CanonicalResidual.ColourApexFold.DiamondReduction

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime PhaseJoin
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank (Mixed)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

private abbrev N := encNat
private abbrev U := encUnary
private abbrev Ns := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev H := encPair Ns Es
private abbrev B := encPair E E
private abbrev G := encPair H B
private abbrev P := encPair H E
private abbrev O := encOption encBool
private abbrev C := encCNF
private abbrev M := encPair XORSAT.encoding C

set_option maxHeartbeats 1200000

private theorem outside_poly : ComputableInPolyTime (fun p : Edge × Nat => outside p.1 p.2)
    (encPair E N) encBool := by
  let e := fst E N
  let x := snd E N
  exact bool_and' (bool_not.comp (beq x e.fst')) (bool_not.comp (beq x e.snd'))

theorem trim_poly : ComputableInPolyTime (fun p : Graph × Edge => trim p.1 p.2) P H := by
  let g := fst H E
  let t := fst P N
  let v := snd P N
  let ke := fst P E
  let e := snd P E
  let left := outside_poly.comp (ke.snd'.prod e.fst')
  let right := outside_poly.comp (ke.snd'.prod e.snd')
  have stays : ComputableInPolyTime (fun p : (Graph × Edge) × Edge =>
      outside p.1.2 p.2.1 && outside p.1.2 p.2.2) (encPair P E) encBool :=
    bool_and' left right
  have names := filterWithInput (test := fun (p : Graph × Edge) v => outside p.2 v)
    g.fst' (outside_poly.comp (t.snd'.prod v))
  have edges := filterWithInput (test := fun (p : Graph × Edge) e => outside p.2 e.1 && outside p.2 e.2)
    g.snd' stays
  exact names.prod edges

theorem reduce_poly : ComputableInPolyTime (fun p : Graph × Block => reduce p.1 p.2) G H := by
  let g := fst H B
  let b := snd H B
  let trimmed := trim_poly.comp (g.prod b.snd')
  exact PairQuotient.normalize_poly.comp (PairQuotient.identify_poly.comp (trimmed.prod b.fst'))

private theorem only_poly : ComputableInPolyTime (fun p : Edge × Nat × Nat => only p.1 p.2.1 p.2.2)
    (encPair E E) encBool := by
  let b := fst E E
  let t := snd E E
  let x := t.snd'
  exact bool_or' (bool_or' (beq x b.fst') (beq x b.snd')) (beq x t.fst')

private theorem private_poly :
    ComputableInPolyTime (fun p : Graph × Edge × Edge => privateTo p.1 p.2.1 p.2.2.1 p.2.2.2) G encBool := by
  let g := fst H B
  let w := (snd H B).snd'.fst'
  let p := fst G N
  let x := snd G N
  have region := shadows_poly.comp (g.prod w)
  exact allWithInput (test := fun (s : Graph × Edge × Edge) v => only s.2.1 s.2.2.2 v)
    region (only_poly.comp (p.snd'.fst'.prod (p.snd'.snd'.snd'.prod x)))

theorem checked_poly : ComputableInPolyTime (fun p : Graph × Block => checked p.1 p.2) G encBool := by
  let g := fst H B
  let block := snd H B
  let e := block.fst'
  let w := block.snd'
  let u := e.fst'
  let v := e.snd'
  let p := w.fst'
  let q := w.snd'
  let names := g.fst'
  let hu := contains names u
  let hv := contains names v
  let hp := contains names p
  let hq := contains names q
  let scope := bool_and' (bool_and' (bool_and' hu hv) hp) hq
  let different := bool_and' (bool_not.comp (beq u v)) (bool_not.comp (beq p q))
  let away := bool_and' (bool_and' different (outside_poly.comp (w.prod u))) (outside_poly.comp (w.prod v))
  let up := adjacent_poly.comp (g.prod (u.prod p))
  let vp := adjacent_poly.comp (g.prod (v.prod p))
  let uq := adjacent_poly.comp (g.prod (u.prod q))
  let vq := adjacent_poly.comp (g.prod (v.prod q))
  let pq := adjacent_poly.comp (g.prod (p.prod q))
  let links := bool_and' (bool_and' (bool_and' (bool_and' up vp) uq) vq) pq
  let first := private_poly
  let second := private_poly.comp (g.prod (e.prod (q.prod p)))
  exact bool_and' (bool_and' (bool_and' scope away) links) (bool_and' first second)

private theorem neighbors_poly : ComputableInPolyTime (fun p : Graph × Edge => neighborsOutside p.1 p.2) P Ns := by
  let q := fst P N
  let x := snd P N
  let g := fst H E
  let w := snd H E
  exact filterWithInput (test := fun (p : Graph × Edge) x => outside p.2 x)
    (shadows_poly.comp (g.prod w.fst')) (outside_poly.comp (q.snd'.prod x))

private theorem endpoints_poly : ComputableInPolyTime endpoints Ns E := by
  let i := id' (encIn := Ns)
  let x := listGetDWithInput i (const (encOut := U) 0) (0 : Nat)
  let y := listGetDWithInput i (const (encOut := U) 1) (0 : Nat)
  exact (binary_min' x y).prod (binary_max' x y)

private theorem inspect_poly : ComputableInPolyTime (fun p : Graph × Edge => inspect p.1 p.2) P (encOption B) := by
  let b := (endpoints_poly.comp neighbors_poly).prod (snd H E)
  let length := (length_list N).comp neighbors_poly
  let rightSize := beq length (const (encOut := U) 2)
  let approved := checked_poly.comp ((fst H E).prod b)
  exact (bool_and' rightSize approved).ite ((optionSome B).comp b) (const (encOut := encOption B) none)

theorem choice_poly : ComputableInPolyTime choice H (encOption B) :=
  findSome_poly (offer := inspect) (snd Ns Es) inspect_poly

theorem step_poly : ComputableInPolyTime step H H := by
  have res := optionMapWithInput (f := reduce) choice_poly reduce_poly
  exact optionGetDWithInput res id'

private theorem within_size {g t : Graph} (current : Within g t) :
    (H t).length ≤ (H (g.1,PairQuotient.pool g.1)).length := by
  have ns := length_encList_sublist N current.1
  have es := length_encList_sublist E current.2
  change (Ns t.1).length ≤ (Ns g.1).length at ns
  change (Es t.2).length ≤ (Es (PairQuotient.pool g.1)).length at es
  simp only [length_encPair]
  omega

theorem run_poly : ComputableInPolyTime run H H := by
  let vertices := fst Ns Es
  let limit := (length_list N).comp vertices
  let maxGraph := vertices.prod (PairQuotient.pool_poly.comp vertices)
  have next : ComputableInPolyTime (fun p : Graph × Graph => step p.2) (encPair H H) H :=
    step_poly.comp (snd H H)
  exact (iterateWith_spec (step := fun _ st => step st) (id' (encIn := H)) limit PairQuotient.normalize_poly next
    (fun g _ st => Within g st) within_initial (fun _ _ _ _ h => step_within h)
    (size := fun g => (H (g.1,PairQuotient.pool g.1)).length) maxGraph.polyBounded_length
    (fun _ _ _ _ h => within_size h)).1

private theorem looped_poly : ComputableInPolyTime looped H encBool := by
  let g := fst H N
  let x := snd H N
  exact anyWithInput (test := fun (g : Graph) x => adjacent g x x) (fst Ns Es)
    (adjacent_poly.comp (g.prod (x.prod x)))

theorem rejects_poly : ComputableInPolyTime rejects H encBool :=
  (bool_or' looped_poly SquareParity.rejects_poly).comp run_poly

theorem attempt_poly : ComputableInPolyTime attempt M O := by
  have test := rejects_poly.comp (snd M H)
  have result := test.ite (const (encOut := O) (some false)) (const none)
  have res := optionMapWithInput (f := fun (_ : Mixed) g => if rejects g then some false else none) read_graph_poly result
  exact (optionGetDWithInput res (const (encOut := O) none)).of_enc_eq
    (fun s => by cases h : readGraph s <;> simp [attempt,h])

theorem solve_cnf_poly (rank cap held width : Nat) : ComputableInPolyTime (solveCNF rank cap held width) C O :=
  CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly (attempt_poly.comp Raw.decode_poly)
    (SquareParity.solve_cnf_poly rank cap held width)

end CanonicalResidual.ColourApexFold.DiamondReduction
