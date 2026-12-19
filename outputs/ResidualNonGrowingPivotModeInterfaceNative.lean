import ResidualNonGrowingPivotModeInterfaceGlue
import ResidualNonGrowingPivotPairModesNative

namespace CanonicalResidual.NonGrowingPivot.Overlap.PairModes.Interfaces

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1900000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev C := encCNF
private abbrev P := encPair L L
private abbrev E := encPair P P
private abbrev G := encList E
private abbrev GS := encList G
private abbrev K := encPair N N
private abbrev NS := encList N
private abbrev J := encPair G NS
private abbrev JS := encList J
private abbrev X := XORSAT.encoding
private abbrev Z := encAffineEquation N
private abbrev O := encOption B

attribute [local irreducible] noSplit in
private theorem region_poly : ComputableInPolyTime
    (fun p : (Bank × XORSAT.System) × Edge => region p.1.1 p.1.2 p.2)
    (encPair (encPair G X) E) G := by
  let cache := encPair G X
  let I := encPair cache E
  let fields := fst I E
  let q := snd I E
  let linear := fields.fst'.snd'
  let ref := fields.snd'.fst'
  have guard : ComputableInPolyTime (fun p : ((Bank × XORSAT.System) × Edge) × Edge =>
      noSplit p.1.1.2 p.1.2.1 p.2.1) (encPair I E) B :=
    noSplit_poly.comp (linear.prod (ref.prod q.fst'))
  unfold region
  exact filterWithInput (test := fun (p : (Bank × XORSAT.System) × Edge) (q : Edge) =>
    noSplit p.1.2 p.2.1 q.1) (fst cache E).fst' guard

theorem regions_poly : ComputableInPolyTime regions G GS := by
  let cache := encPair G X
  have listing := mapWithInput (f := fun (p : Bank × XORSAT.System) e => region p.1 p.2 e)
    (fst G X) region_poly
  exact (AutarkyProfile.dedup_poly G).comp (listing.comp ((id' (encIn := G)).prod relaxed_poly))

private theorem edgeNames_poly : ComputableInPolyTime edgeNames E NS := by
  let l := fst P P
  let r := snd P P
  exact cons' l.fst'.fst' (cons' l.snd'.fst' (cons' r.fst'.fst' (cons' r.snd'.fst' (const []))))

private theorem names_poly : ComputableInPolyTime names G NS :=
  (AutarkyProfile.dedup_poly N).comp (flatMapWithInput id' (edgeNames_poly.comp (snd G E)))

theorem exported_poly : ComputableInPolyTime (fun p : List Bank × Bank => exported p.1 p.2)
    (encPair GS G) NS := by
  let I := encPair GS G
  let J := encPair I N
  let q := snd J G
  let g := (fst J G).fst'.snd'
  let n := (fst J G).snd'
  let different := bool_not.comp (beq q g)
  let shared := contains (names_poly.comp q) n
  have someOther := anyWithInput (test := fun (p : (List Bank × Bank) × Nat) q =>
    q != p.1.2 && (names q).contains p.2) (fst I N).fst' (bool_and' different shared)
  exact filterWithInput (test := fun (p : List Bank × Bank) n =>
    p.1.any fun q => q != p.2 && (names q).contains n) (names_poly.comp (snd GS G)) someOther

theorem interfaces_poly : ComputableInPolyTime interfaces G JS := by
  let worker := (snd GS G).prod exported_poly
  have list := mapWithInput (f := fun (gs : List Bank) g => (g,exported gs g)) id' worker
  exact list.comp regions_poly

theorem difference_poly : ComputableInPolyTime
    (fun p : (Nat × Nat) × Bool => difference p.1.1 p.1.2 p.2) (encPair K B) Z := by
  let names := (fst K B).fst'
  let next := (fst K B).snd'
  exact encAffineEquation_mk_polyTime N (cons' names (cons' next (const []))) (snd K B)

private theorem uniform_poly : ComputableInPolyTime uniform G B :=
  bool_or' (XORSAT.computableInPolyTime_solve.comp (fiber_poly true))
    (XORSAT.computableInPolyTime_solve.comp (fiber_poly false))

private theorem trial_poly : ComputableInPolyTime (fun p : (Bank × (Nat × Nat)) × Bool =>
    trial p.1.1 p.1.2 p.2) (encPair (encPair G K) B) B := by
  let I := encPair G K
  let b := (fst I B).fst'
  let x := (fst I B).snd'
  let pin := difference_poly.comp (x.prod (snd I B))
  let go (m : Bool) := XORSAT.computableInPolyTime_solve.comp (cons' pin ((fiber_poly m).comp b))
  exact bool_or' (go true) (go false)

private theorem pairSummary_poly : ComputableInPolyTime (fun p : Bank × (Nat × Nat) =>
    pairSummary p.1 p.2) (encPair G K) X := by
  let I := encPair G K
  let p := snd G K
  let low := trial_poly.comp ((id' (encIn := I)).prod (const (encOut := B) false))
  let high := trial_poly.comp ((id' (encIn := I)).prod (const (encOut := B) true))
  let row (d : Bool) := cons' (difference_poly.comp (p.prod (const (encOut := B) d))) (const (encOut := X) [])
  exact low.ite (high.ite (const []) (row false)) (high.ite (row true) (const impossible))

theorem summarize_poly : ComputableInPolyTime (fun p : Ported => summarize p.1 p.2) J X := by
  let g := fst G NS
  let ns := snd G NS
  let head := headD (encA := N) (encL := NS) 0
  let x := head.comp ns
  let y := head.comp ((tail (encA := N) (encL := NS)).comp ns)
  have two := unary_le' (const (encOut := U) 2) ((length_list N).comp ns)
  let complex := pairSummary_poly.comp (g.prod (x.prod y))
  let simple := (uniform_poly.comp g).ite (const (encOut := X) []) (const impossible)
  exact (two.ite complex simple).of_enc_eq (fun p => by
    by_cases h : 2 ≤ p.2.length <;> simp [summarize,h])

private theorem narrow_poly : ComputableInPolyTime narrow JS B := by
  unfold narrow
  exact allWithInput (test := fun (_ : List Ported) (p : Ported) => decide (p.2.length ≤ 2))
    (id' (encIn := JS)) (unary_le' ((length_list N).comp (snd JS J).snd') (const (encOut := U) 2))

private theorem board_poly : ComputableInPolyTime board JS X :=
  flatMapWithInput id' (summarize_poly.comp (snd JS J))

private theorem finishBank_poly : ComputableInPolyTime (fun p : Bank × List Ported =>
    finishBank p.1 p.2) (encPair G JS) O := by
  let ready := narrow_poly.comp (snd G JS)
  let answer := XORSAT.computableInPolyTime_solve.comp (board_poly.comp (snd G JS))
  exact ready.ite ((optionSome B).comp answer) (PairModes.solve_poly.comp (fst G JS))

attribute [local irreducible] finishBank interfaces in
theorem solve_poly : ComputableInPolyTime solve G O := by
  unfold solve
  exact finishBank_poly.comp ((id' (encIn := G)).prod interfaces_poly)

private theorem finishCNF_poly : ComputableInPolyTime (fun p : CNF Nat × Bank => finishCNF p.1 p.2)
    (encPair C G) O := by
  let W := encPair C G
  let data := fst W B
  let win := snd W B
  let coverage := covered_poly.comp ((encode_poly.comp data.snd').prod data.fst')
  let yes := coverage.ite (const (encOut := O) (some true)) (const none)
  let body := win.ite yes (const (some false))
  exact optionElimWithInput (body := fun (p : CNF Nat × Bank) v =>
    if v then if covered (encode p.2) p.1 then some true else none else some false)
    (solve_poly.comp (snd C G)) (const none) body

attribute [local irreducible] finishCNF extract in
theorem attemptCNF_poly : ComputableInPolyTime attemptCNF C O := by
  unfold attemptCNF
  exact finishCNF_poly.comp ((id' (encIn := C)).prod extract_poly)

end CanonicalResidual.NonGrowingPivot.Overlap.PairModes.Interfaces
