import ResidualColourCrownRecovery
import ResidualColourApexFoldNative

namespace CanonicalResidual.ColourApexFold.CrownRecovery

open Turing.MultiTapeTM ComputableInPolyTime
open TerminalPadding.PairBank.Choice

private abbrev N := encNat
private abbrev V := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev G := encPair V Es
private abbrev P := encPair V V
private abbrev B := encBool

set_option maxHeartbeats 850000

private theorem names_poly : ComputableInPolyTime (fun g : Graph => g.1.dedup) G V :=
  (AutarkyProfile.dedup_poly N).comp (fst V Es)

theorem neighbours_poly : ComputableInPolyTime (fun p : Graph × Nat => neighbours p.1 p.2) (encPair G N) V := by
  let Pn := encPair G N
  let anchor := fst Pn N
  let edge := (anchor.snd').prod (snd Pn N)
  exact filterWithInput (test := fun (p : Graph × Nat) w => adjacent p.1 p.2 w)
    (names_poly.comp (fst G N)) (adjacent_poly.comp (anchor.fst'.prod edge))

theorem degree_poly : ComputableInPolyTime (fun p : Graph × Nat => degree p.1 p.2) (encPair G N) N :=
  unary_to_binary.comp ((length_list N).comp neighbours_poly)

theorem degree_table_poly : ComputableInPolyTime degreeTable G Es := by
  exact mapWithInput (f := fun (g : Graph) v => (v,degree g v)) names_poly
    ((snd G N).prod degree_poly)

private theorem minimum_row_poly :
    ComputableInPolyTime (fun p : List Edge × Edge => isMinimum p.1 p.2) (encPair Es E) B := by
  let C := encPair Es E
  exact allWithInput (test := fun (p : List Edge × Edge) r => decide (p.2.2 ≤ r.2))
    (fst Es E) (binary_le' (fst C E).snd'.snd' (snd C E).snd')

theorem minimum_poly : ComputableInPolyTime minimum G V := by
  let kept := filterWithInput (test := fun (rows : List Edge) r => isMinimum rows r)
    (id' (encIn := Es)) minimum_row_poly
  exact (map (fst N N)).comp (kept.comp degree_table_poly)

theorem expand_poly : ComputableInPolyTime (fun p : Graph × List Nat => expand p.1 p.2) (encPair G V) V := by
  let C := encPair G V
  let Q := encPair C N
  let q := fst Q N
  let ends := (snd Q N).prod q.snd'
  let hit := anyWithInput (test := fun (p : (Graph × List Nat) × Nat) u => adjacent p.1.1 u p.2)
    (fst C N).snd' (adjacent_poly.comp (q.fst'.fst'.prod ends))
  exact filterWithInput (test := fun (p : Graph × List Nat) v => p.2.any (fun u => adjacent p.1 u v))
    (names_poly.comp (fst G V)) hit

theorem find_hub_poly : ComputableInPolyTime (fun p : Graph × List Nat => findHub p.1 p.2) (encPair G V) V := by
  let C := encPair G V
  have twice := expand_poly.comp ((fst G V).prod expand_poly)
  exact filterWithInput (test := fun (p : Graph × List Nat) v => !p.2.contains v) twice
    (bool_not.comp (contains (fst C N).snd' (snd C N)))

private abbrev View := Graph × (List Nat × (List Nat × List Nat))
private abbrev C := encPair G (encPair V (encPair V V))

private theorem remaining_poly : ComputableInPolyTime (fun p : View => remaining p.1 p.2.1 p.2.2.1 p.2.2.2) C V := by
  let x := snd C N
  let view := (fst C N).snd'
  let notLeaf := bool_not.comp (contains view.fst' x)
  let notHub := bool_not.comp (contains view.snd'.fst' x)
  let notStem := bool_not.comp (contains view.snd'.snd' x)
  exact filterWithInput (test := fun (p : View) v =>
    !p.2.1.contains v && !p.2.2.1.contains v && !p.2.2.2.contains v)
    (names_poly.comp (fst G (encPair V (encPair V V)))) (bool_and' (bool_and' notLeaf notHub) notStem)

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem layout_poly : ComputableInPolyTime layout G P := by
  let A := encPair G V
  let D := encPair G (encPair V V)
  have leveled : ComputableInPolyTime (fun p : Graph × List Nat => (p.1,(p.2,findHub p.1 p.2))) A D :=
    (fst G V).prod ((snd G V).prod find_hub_poly)
  let view := fst G (encPair V V)
  let rest := snd G (encPair V V)
  have stems := expand_poly.comp (view.prod rest.snd')
  have layers : ComputableInPolyTime (fun p : Graph × (List Nat × List Nat) =>
      (p.1,(p.2.1,(p.2.2,expand p.1 p.2.2)))) D C :=
    view.prod (rest.fst'.prod (rest.snd'.prod stems))
  have result := remaining_poly.prod ((snd G (encPair V (encPair V V))).snd'.snd')
  exact result.comp (layers.comp (leveled.comp (id'.prod minimum_poly)))

theorem share_stem_poly :
    ComputableInPolyTime (fun p : (Graph × List Nat) × Edge => shareStem p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair G V) E) B := by
  let C := encPair (encPair G V) E
  let head := fst C N
  let stone := snd C N
  let g := head.fst'.fst'
  let a := adjacent_poly.comp (g.prod (head.snd'.fst'.prod stone))
  let b := adjacent_poly.comp (g.prod (head.snd'.snd'.prod stone))
  exact anyWithInput (test := fun (p : (Graph × List Nat) × Edge) s => adjacent p.1.1 p.2.1 s && adjacent p.1.1 p.2.2 s)
    (fst (encPair G V) E).snd' (bool_and' a b)

theorem representative_poly :
    ComputableInPolyTime (fun p : (Graph × Layout) × Nat => representative p.1.1 p.1.2 p.2)
      (encPair (encPair G P) N) N := by
  let C := encPair G P
  let Q := encPair C N
  let payload := fst Q N
  let h := payload.fst'.fst'
  let stems := payload.fst'.snd'.snd'
  let ends := payload.snd'.prod (snd Q N)
  let test := share_stem_poly.comp ((h.prod stems).prod ends)
  let choices := (fst C N).snd'.fst'
  let found := findWithInput (test := fun (p : (Graph × Layout) × Nat) w => shareStem p.1.1 p.1.2.2 p.2 w)
    choices test
  exact optionGetDWithInput found (snd C N)

theorem representatives_poly : ComputableInPolyTime (fun p : Graph × Layout => representatives p.1 p.2)
    (encPair G P) Es := by
  let C := encPair G P
  exact mapWithInput (f := fun (p : Graph × Layout) v => (v,representative p.1 p.2 v))
    (snd G P).fst' ((snd C N).prod representative_poly)

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem compress_with_poly : ComputableInPolyTime (fun p : Graph × Layout => compressWith p.1 p.2)
    (encPair G P) G := by
  let base := induce_poly.comp ((fst G P).prod (snd G P).fst')
  let unique := ((AutarkyProfile.dedup_poly N).comp (fst V Es)).prod
    ((AutarkyProfile.dedup_poly E).comp (snd V Es))
  exact unique.comp (SignedTwin.emit_poly.comp (base.prod representatives_poly))

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem compress_poly : ComputableInPolyTime compress G G :=
  compress_with_poly.comp ((id' (encIn := G)).prod layout_poly)

end CanonicalResidual.ColourApexFold.CrownRecovery
