import ResidualPairClauseSignSplitScope

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.PairBatch.SignSplit

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1400000
attribute [local irreducible] ComputableInPolyTime

abbrev encClauseBlock := encPair BatchBinary.encRow (encOption BatchBinary.encRow)
abbrev encBlocks := encList encClauseBlock

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev Lit := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev I := encPair R U
private abbrev J := encPair Lit U
private abbrev T := encPair Lit N
private abbrev TS := encList T
private abbrev NS := encList N
private abbrev KB := encClauseBlock
private abbrev KS := encBlocks

private theorem positive_poly : ComputableInPolyTime positive N Lit :=
  (binary_add' (binary_mul' (const 3) id') (const 1)).prod (const true)

private theorem relay_poly : ComputableInPolyTime relay N Lit :=
  (binary_add' (binary_mul' (const 3) id') (const 2)).prod (const true)

private theorem root_poly : ComputableInPolyTime root Lit Lit :=
  (binary_mul' (const 3) (fst N B)).prod (snd N B)

private theorem neg_poly : ComputableInPolyTime neg Lit Lit :=
  (fst N B).prod (bool_not.comp (snd N B))

private theorem markRow_poly : ComputableInPolyTime markRow I TS := by
  let p := fst I J
  let q := snd I J
  let idx := (unary_to_binary.comp p.snd')
  let slot := (unary_to_binary.comp q.snd')
  exact mapWithInput (f := fun (r : Clause Nat × Nat) (l : L × Nat) => (l.1,Nat.pair r.2 l.2))
    ((zipIdx Lit).comp (fst R U)) (q.fst'.prod (binary_pair' idx slot))

private theorem tagged_poly : ComputableInPolyTime tagged C TS :=
  flatMapWithInput (f := fun (_ : CNF Nat) (q : Clause Nat × Nat) => markRow q)
    (zipIdx R) (markRow_poly.comp (snd C I))

private theorem group_poly : ComputableInPolyTime (fun q : List Tagged × L => group q.1 q.2)
    (encPair TS Lit) NS := by
  let P := encPair TS Lit
  have select := filterWithInput (test := fun (q : List Tagged × L) p => p.1 == q.2)
    (fst TS Lit) (beq (snd P T).fst' (fst P T).snd')
  exact (map (snd Lit N)).comp select

private theorem feed_poly : ComputableInPolyTime (fun q : Nat × L => feed q.1 q.2)
    (encPair N Lit) KB := by
  let i := fst N Lit
  let target := cons' (snd N Lit) (const (encOut := R) [])
  have left := cons' (neg_poly.comp (positive_poly.comp i)) target
  have right := cons' (neg_poly.comp (relay_poly.comp i)) target
  exact left.prod ((optionSome R).comp right)

private theorem chain_poly : ComputableInPolyTime (fun q : L × List Nat => chain q.1 q.2)
    (encPair Lit NS) KS := by
  let target := fst Lit NS
  let ids := snd Lit NS
  have rest := (ComputableInPolyTime.tail (encA := N) (encL := NS)).comp ids
  have relayTargets := (map relay_poly).comp rest
  have heads := listAppend' relayTargets (cons' target (const (encOut := R) []))
  have joined := (zip N Lit).comp (ids.prod heads)
  apply ((map feed_poly).comp joined).of_enc_eq
  intro p
  apply congrArg KS
  simp only [chain,List.drop_one,Function.comp_apply]

private theorem rowBlock_poly : ComputableInPolyTime rowBlock I KB := by
  have copies := (map (positive_poly.comp (snd Lit N))).comp markRow_poly
  exact copies.prod (const none)

theorem compile_poly : ComputableInPolyTime compile C KS := by
  have source := (map rowBlock_poly).comp (zipIdx R)
  have all := flatMapWithInput (f := fun (_ : CNF Nat) (r : Clause Nat) => r)
    (id' (encIn := C)) (snd C R)
  have labels := (CanonicalResidual.AutarkyProfile.dedup_poly Lit).comp all
  let x := snd C Lit
  have ids := group_poly.comp ((tagged_poly.comp (fst C Lit)).prod x)
  have body := flatMapWithInput (f := fun (f : CNF Nat) l => chain (root l) (group (tagged f) l))
    labels (chain_poly.comp ((root_poly.comp x).prod ids))
  apply (listAppend' source body).of_enc_eq
  intro f
  apply congrArg KS
  simp only [compile,Function.comp_apply,List.flatMap_id']

theorem threeSAT_to_paired : PolyTimeReducible encCNF encBlocks ThreeSAT PairedSAT :=
  ⟨compile,compile_poly,fun f => (compile_paired_iff f).symm⟩

theorem paired_npHard : NPHard encBlocks PairedSAT :=
  ThreeSAT_npHard.trans threeSAT_to_paired

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.PairBatch.SignSplit
