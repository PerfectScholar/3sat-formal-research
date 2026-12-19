import ResidualChoiceFrontierMajorityTies

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.Ties

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev V := encOption encBool
private abbrev W := encList V
private abbrev N := encList encNat
private abbrev T := encPair N (encList W)
private abbrev F := encList T
private abbrev G := encPair V V
private abbrev R := encList G

theorem word_poly : ComputableInPolyTime word G W :=
  cons' (fst V V) (cons' (snd V V) (const ([] : Word)))

theorem active_poly : ComputableInPolyTime active T R :=
  filterWithInput (test := fun (t : Table) p => t.2.contains (word p)) (const grid)
    (contains (fst T G).snd' (word_poly.comp (snd T G)))

private theorem chooseTie_poly :
    ComputableInPolyTime (fun p : Value × Value × Value × Value => chooseTie p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair V (encPair V (encPair V V))) V := by
  let tail := snd V (encPair V (encPair V V))
  let x := tail.fst'
  let y := tail.snd'.fst'
  let z := tail.snd'.snd'
  exact (bool_or' (beq x y) (beq x z)).ite x ((beq y z).ite y (fst V (encPair V (encPair V V))))

private theorem pointVote_poly :
    ComputableInPolyTime (fun p : Point × Point × Point × Point => pointVote p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair G (encPair G (encPair G G))) G := by
  let k := fst G (encPair G (encPair G G))
  let tail := snd G (encPair G (encPair G G))
  let x := tail.fst'
  let y := tail.snd'.fst'
  let z := tail.snd'.snd'
  exact (chooseTie_poly.comp (k.fst'.prod (x.fst'.prod (y.fst'.prod z.fst')))).prod
    (chooseTie_poly.comp (k.snd'.prod (x.snd'.prod (y.snd'.prod z.snd'))))

private theorem checked_poly :
    ComputableInPolyTime (fun p : List Point × Point => checked (pointVote p.2) p.1) (encPair R G) encBool := by
  let context := encPair R G
  let one := encPair context G
  let two := encPair one G
  let input := fst two G
  let source := input.fst'.fst'.fst'
  let k := input.fst'.fst'.snd'
  let a := input.fst'.snd'
  let b := input.snd'
  let c := snd two G
  have test := contains source (pointVote_poly.comp (k.prod (a.prod (b.prod c))))
  have allC := allWithInput (test := fun p c =>
    p.1.1.1.contains (pointVote p.1.1.2 p.1.2 p.2 c))
    (fst one G).fst'.fst' test
  have allB := allWithInput (test := fun p b =>
    p.1.1.all fun c => p.1.1.contains (pointVote p.1.2 p.2 b c))
    (fst context G).fst' allC
  exact allWithInput (test := fun (p : List Point × Point) a =>
    p.1.all fun b => p.1.all fun c => p.1.contains (pointVote p.2 a b c))
    (fst R G) allB

theorem admissible_poly : ComputableInPolyTime admissible R R :=
  filterWithInput (test := fun (rs : List Point) p => checked (pointVote p) rs) (const grid) checked_poly

theorem constraints_poly : ComputableInPolyTime constraints T T := by
  let header := fst N (encList W)
  have u := listGetDWithInput header (const 0) 0
  have v := listGetDWithInput header (const 1) 0
  have two := beq ((length_list encNat).comp header) (const 2)
  have distinct := bool_not.comp (beq u v)
  have rows := (map word_poly).comp (admissible_poly.comp active_poly)
  refine ((bool_and' two distinct).ite (header.prod rows) (const trivial)).of_enc_eq ?_
  rintro ⟨_ | ⟨u,_ | ⟨v,_ | ⟨w,rest⟩⟩⟩,rs⟩
  · rfl
  · rfl
  · by_cases same : u = v <;> simp [constraints,trivial,same]
  · rfl

theorem carrier_poly : ComputableInPolyTime carrier F F := map constraints_poly

theorem recognizes_poly : ComputableInPolyTime recognizes F encBool :=
  BlockSummary.check_poly.comp ((sweep_poly.comp carrier_poly).prod (const (([],[]) : List Nat × Word)))

theorem decideSymmetric_poly : ComputableInPolyTime decideSymmetric F (encOption encBool) := by
  have limited : ComputableInPolyTime (fun t : Table => decide (t.1.length ≤ 2)) T encBool :=
    unary_le' ((length_list encNat).comp (fst N (encList W))) (const 2)
  have rank := allWithInput (test := fun (_ : Network) t => decide (t.1.length ≤ 2)) id'
    (limited.comp (snd F T))
  have verdict := BlockSummary.check_poly.comp (sweep_poly.prod (const (([],[]) : List Nat × Word)))
  exact (bool_and' rank recognizes_poly).ite ((optionSome encBool).comp verdict) (const none)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.Ties
