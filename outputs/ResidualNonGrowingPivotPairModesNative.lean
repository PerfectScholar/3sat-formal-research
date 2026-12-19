import ResidualNonGrowingPivotPairModesRaw
import ResidualNonGrowingPivotOverlapNative

namespace CanonicalResidual.NonGrowingPivot.Overlap.PairModes

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoShared (Pair arm)

set_option maxHeartbeats 1550000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev P := encPair L L
private abbrev T := encPair L P
private abbrev E := encPair P P
private abbrev G := encList E
private abbrev Q := encPair C R
private abbrev F := encPair C T
private abbrev Z := encAffineEquation N
private abbrev X := XORSAT.encoding
private abbrev O := encOption B

private theorem litTags_poly : ComputableInPolyTime
    (fun l : Lit => !l.2) L B := bool_not.comp (snd N B)

private theorem parity_pair_poly (bit : Bool) :
    ComputableInPolyTime (fun p : Pair => parity (lits p) bit) P Z := by
  let x := fst L L
  let y := snd L L
  let names := cons' x.fst' (cons' y.fst' (const []))
  let tags := bool_xor.comp ((litTags_poly.comp x).prod (litTags_poly.comp y))
  let rhs := bool_xor.comp ((const (encOut := B) bit).prod tags)
  refine (encAffineEquation_mk_polyTime N names rhs).of_enc_eq ?_
  intro p
  simp [parity,lits,Function.comp_apply,Bool.add_eq_xor]

private theorem parity_edge_poly (bit : Bool) :
    ComputableInPolyTime (fun e : Edge => parity (lits e.1 ++ lits e.2) bit) E Z := by
  let p := fst P P
  let q := snd P P
  let x := p.fst'
  let y := p.snd'
  let z := q.fst'
  let w := q.snd'
  let names := cons' x.fst' (cons' y.fst' (cons' z.fst' (cons' w.fst' (const []))))
  let tags := bool_xor.comp ((litTags_poly.comp x).prod
    (bool_xor.comp ((litTags_poly.comp y).prod
      (bool_xor.comp ((litTags_poly.comp z).prod (litTags_poly.comp w))))))
  let rhs := bool_xor.comp ((const (encOut := B) bit).prod tags)
  refine (encAffineEquation_mk_polyTime N names rhs).of_enc_eq ?_
  intro e
  simp [parity,lits,Function.comp_apply,Bool.add_eq_xor]

theorem relaxed_poly : ComputableInPolyTime relaxed G X :=
  map (parity_edge_poly false)

private theorem branchRows_poly (b : Bool) : ComputableInPolyTime (branchRows b) E X := by
  let left := fst P P
  let right := snd P P
  let pair := parity_pair_poly b
  let last := (parity_pair_poly true).comp (left.fst'.prod right.fst')
  cases b
  · exact cons' (pair.comp left) (cons' (pair.comp right) (cons' last (const [])))
  · exact cons' (pair.comp left) (cons' (pair.comp right) (const []))

theorem fiber_poly (b : Bool) : ComputableInPolyTime (fiber b) G X := by
  exact (AutarkyProfile.dedup_poly Z).comp
    (flatMapWithInput id' ((branchRows_poly b).comp (snd G E)))

private theorem reference_poly : ComputableInPolyTime reference G P :=
  (fst P P).comp (headD (encA := E) (encL := G) (((0,false),(0,false)),((0,false),(0,false))))

theorem noSplit_poly :
    ComputableInPolyTime (fun p : XORSAT.System × Edge => noSplit p.1 p.2.1 p.2.2) (encPair X E) B := by
  let fs := fst X E
  let row := (parity_edge_poly true).comp (snd X E)
  exact bool_not.comp (XORSAT.computableInPolyTime_solve.comp (cons' row fs))

attribute [local irreducible] relaxed reference noSplit in
theorem oneMode_poly : ComputableInPolyTime oneMode G B := by
  let Cache := encPair X P
  let In := encPair G Cache
  let cache := (fst In E).snd'
  let e := snd In E
  have guard : ComputableInPolyTime (fun p : (Bank × (XORSAT.System × Pair)) × Edge =>
      noSplit p.1.2.1 p.1.2.2 p.2.1) (encPair In E) B :=
    noSplit_poly.comp (cache.fst'.prod (cache.snd'.prod e.fst'))
  have read : ComputableInPolyTime (fun p : Bank × (XORSAT.System × Pair) =>
      p.1.all (fun e => noSplit p.2.1 p.2.2 e.1)) In B :=
    allWithInput (test := fun (p : Bank × (XORSAT.System × Pair)) (e : Edge) =>
      noSplit p.2.1 p.2.2 e.1) (fst G Cache) guard
  have cacheTime : ComputableInPolyTime (fun b : Bank => (b,(relaxed b,reference b))) G In :=
    (id' (encIn := G)).prod (relaxed_poly.prod reference_poly)
  unfold oneMode
  exact read.comp cacheTime

theorem solve_poly : ComputableInPolyTime solve G O := by
  let find (b : Bool) := XORSAT.computableInPolyTime_solve.comp (fiber_poly b)
  have verdict := bool_or' (find true) (find false)
  exact verdict.ite (const (some true)) (oneMode_poly.ite (const (some false)) (const none))

private theorem opposite_poly :
    ComputableInPolyTime (PropagationRepair.opposite (V := Nat)) L L :=
  (fst N B).prod litTags_poly

private theorem mirrored_poly :
    ComputableInPolyTime (fun t : Anchor => mirrored t.1 t.2.1 t.2.2) T C := by
  let a := fst L P
  let b := snd L P
  let row := cons' a (cons' b.fst' (cons' b.snd' (const [])))
  exact cons' row (cons' ((map opposite_poly).comp row) (const []))

private theorem arm_poly : ComputableInPolyTime (fun e : Edge => arm e.1 e.2) E C := by
  let p := fst P P
  let q := snd P P
  let u := p.fst'
  let v := p.snd'
  let x := q.fst'
  let y := q.snd'
  let a := mirrored_poly.comp (u.prod (v.prod x))
  let b := mirrored_poly.comp (u.prod (v.prod y))
  let c := mirrored_poly.comp (u.prod (x.prod y))
  let d := mirrored_poly.comp (v.prod (x.prod y))
  exact listAppend' a (listAppend' (listAppend' b c) d)

theorem encode_poly : ComputableInPolyTime encode G C :=
  flatMapWithInput id' (arm_poly.comp (snd G E))

private theorem orderPair_poly : ComputableInPolyTime orderPair P P := by
  let x := fst L L
  let y := snd L L
  have test := binary_le' x.fst' y.fst'
  exact (test.ite id' (y.prod x)).of_enc_eq (fun p => by
    by_cases le : p.1.1 ≤ p.2.1 <;> simp [orderPair,le])

theorem ordered_poly : ComputableInPolyTime ordered T T := by
  let x := fst L P
  let y := (snd L P).fst'
  let z := (snd L P).snd'
  let first := orderPair_poly.comp (x.prod y)
  let second := orderPair_poly.comp (first.snd'.prod z)
  let third := orderPair_poly.comp (first.fst'.prod second.fst')
  exact third.fst'.prod (third.snd'.prod second.snd')

theorem anchor_poly : ComputableInPolyTime anchor R T := by
  let head := headD (encA := L) (encL := R) (0,false)
  let tail := tail (encA := L) (encL := R)
  exact head.prod ((head.comp tail).prod (head.comp (tail.comp tail)))

private theorem framed_poly : ComputableInPolyTime framed Q F :=
  (fst C R).prod (ordered_poly.comp (anchor_poly.comp (snd C R)))

private theorem base_poly : ComputableInPolyTime base F B := by
  let p := snd C T
  let first := p.fst'
  let second := p.snd'.fst'
  let third := p.snd'.snd'
  let cover := covered_poly.comp ((fst C T).prod (mirrored_poly.comp p))
  exact bool_and'
    (bool_and' (bool_and' first.snd' (binary_lt' first.fst' second.fst'))
      (binary_lt' second.fst' third.fst')) cover

private theorem discovered_poly : ComputableInPolyTime discovered F G := by
  let ctx := fst F L
  let t := ctx.snd'
  let l := snd F L
  let chosen := filterWithInput (test := fun (p : Frame) l => p.2.2.2.1 < l.1)
    tails_poly (binary_lt' t.snd'.snd'.fst' l.fst')
  let read := (t.fst'.prod t.snd'.fst').prod (t.snd'.snd'.prod l)
  exact mapWithInput (f := fun (p : Frame) l => leg p.2 l) chosen read

private theorem fromRow_poly : ComputableInPolyTime fromRow Q G := by
  let width := decide_eq' ((length_list L).comp (snd C R)) (const (encOut := U) 3)
  have gate := bool_and' width (base_poly.comp framed_poly)
  exact gate.ite (discovered_poly.comp framed_poly) (const [])

theorem extract_poly : ComputableInPolyTime extract C G :=
  (AutarkyProfile.dedup_poly E).comp (flatMapWithInput id' fromRow_poly)

private theorem finish_poly : ComputableInPolyTime (fun p : CNF Nat × Bank => finish p.1 p.2)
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

attribute [local irreducible] finish extract in
theorem attemptCNF_poly : ComputableInPolyTime attemptCNF C O := by
  unfold attemptCNF
  exact finish_poly.comp ((id' (encIn := C)).prod extract_poly)

end CanonicalResidual.NonGrowingPivot.Overlap.PairModes
