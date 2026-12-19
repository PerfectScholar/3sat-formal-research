import ResidualTernaryMixedRelation
import ResidualUniqueAutarky
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite

namespace CanonicalResidual.TernaryMixedRelation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

abbrev encPoint := encPair encBool (encPair encBool encBool)
abbrev encTable := encList encPoint
abbrev encCoordinate := encFinEnum Coordinate
abbrev encLocalLit := encPair encCoordinate encBool
abbrev encLocalRow := encList encLocalLit
abbrev encLocalCNF := encList encLocalRow

private abbrev P := encPoint
private abbrev T := encTable
private abbrev I := encCoordinate
private abbrev L := encLocalLit
private abbrev R := encLocalRow
private abbrev C := encLocalCNF
private abbrev B := encBool
private abbrev O := encOption B
private abbrev TP := encPair T P
private abbrev PI := encPair P I

theorem toggle_poly : ComputableInPolyTime (fun p : Point × Coordinate => toggle p.1 p.2) PI P := by
  let a := fst P I
  let i := snd P I
  let x := a.fst'
  let y := a.snd'.fst'
  let z := a.snd'.snd'
  let first := (bool_not.comp x).prod (y.prod z)
  let second := x.prod ((bool_not.comp y).prod z)
  let third := x.prod (y.prod (bool_not.comp z))
  have routine := (decide_eq' i (const (encOut := I) 0)).ite first ((decide_eq' i (const (encOut := I) 1)).ite second third)
  exact routine.of_enc_eq (fun p => by by_cases z : p.2 = 0 <;> by_cases o : p.2 = 1 <;> simp [toggle,z,o])

theorem parity_poly : ComputableInPolyTime parity P B := by
  let last := snd B (encPair B B)
  exact bool_xor.comp ((bool_xor.comp ((fst B (encPair B B)).prod last.fst')).prod last.snd')

theorem block_poly : ComputableInPolyTime (fun p : Point × Coordinate => block p.1 p.2) PI R := by
  let a := fst P I
  let i := snd P I
  let x := (const (encOut := I) 0).prod (bool_not.comp a.fst')
  let y := (const (encOut := I) 1).prod (bool_not.comp a.snd'.fst')
  let z := (const (encOut := I) 2).prod (bool_not.comp a.snd'.snd')
  let empty := const (encIn := PI) (encOut := R) []
  have routine := (decide_eq' i (const (encOut := I) 0)).ite (cons' y (cons' z empty))
    ((decide_eq' i (const (encOut := I) 1)).ite (cons' x (cons' z empty)) (cons' x (cons' y empty)))
  exact routine.of_enc_eq (fun p => by by_cases z : p.2 = 0 <;> by_cases o : p.2 = 1 <;> simp [block,z,o])

private theorem alternative_poly : ComputableInPolyTime
    (fun q : (Table × Point) × Coordinate => q.1.1.contains (toggle q.1.2 q.2)) (encPair TP I) B := by
  let carry := fst TP I
  let other := toggle_poly.comp (carry.snd'.prod (snd TP I))
  exact contains carry.fst' other

private theorem holeAt_poly : ComputableInPolyTime (fun q : Table × Point => holeAt q.1 q.2) TP B := by
  have each := allWithInput (test := fun (q : Table × Point) i => q.1.contains (toggle q.2 i))
    (const (encOut := encList I) indices) alternative_poly
  exact bool_and' (bool_not.comp (contains (fst T P) (snd T P))) each

theorem hasHole_poly : ComputableInPolyTime hasHole T B :=
  anyWithInput (test := holeAt) (const (encOut := T) points) holeAt_poly

private theorem isParity_poly : ComputableInPolyTime (fun q : Table × Bool => isParity q.1 q.2) (encPair T B) B := by
  let q := fst (encPair T B) P
  let p := snd (encPair T B) P
  exact allWithInput (test := fun (q : Table × Bool) p => parity p == q.2) (fst T B)
    (beq (parity_poly.comp p) q.snd')

theorem mode_poly : ComputableInPolyTime mode T (encOption O) := by
  let even := isParity_poly.comp (id'.prod (const (encOut := B) false))
  let odd := isParity_poly.comp (id'.prod (const (encOut := B) true))
  exact hasHole_poly.ite
    (even.ite (const (some (some false))) (odd.ite (const (some (some true))) (const none))) (const (some none))

private def clausesAt (q : Table × Point) : CNF Coordinate :=
  if q.1.contains q.2 then [] else
    (indices.filter (fun i => !(q.1.contains (toggle q.2 i)))).map (block q.2)

private theorem clausesAt_poly : ComputableInPolyTime clausesAt TP C := by
  let a := fst TP I
  let i := snd TP I
  have no : ComputableInPolyTime (fun p : (Table × Point) × Coordinate => !p.1.1.contains (toggle p.1.2 p.2))
      (encPair TP I) B := bool_not.comp alternative_poly
  have remaining := filterWithInput (test := fun (p : Table × Point) i => !p.1.contains (toggle p.2 i))
    (const (encOut := encList I) indices) no
  have clauses := mapWithInput (f := fun (p : Table × Point) i => block p.2 i) remaining
    (block_poly.comp (a.snd'.prod i))
  exact (contains (fst T P) (snd T P)).ite (const (encOut := C) []) clauses

private theorem pairClosures_poly : ComputableInPolyTime (fun t : Table => pairClosures t.contains) T C :=
  flatMapWithInput (f := fun (t : Table) p => clausesAt (t,p)) (const (encOut := T) points) clausesAt_poly

private theorem patches_poly : ComputableInPolyTime (fun q : Table × Bool => patches q.1 q.2) (encPair T B) C := by
  let a := fst (encPair T B) P
  let p := snd (encPair T B) P
  have hit := bool_and' (beq (parity_poly.comp p) a.snd') (bool_not.comp (contains a.fst' p))
  have missed := filterWithInput (test := fun (a : Table × Bool) p => parity p == a.2 && !a.1.contains p)
    (const (encOut := T) points) hit
  have row := block_poly.comp (id'.prod (const (encOut := I) 0))
  exact (map row).comp missed

theorem output_poly : ComputableInPolyTime (fun p : Table × Option Bool => output p.1 p.2) (encPair T O) C := by
  let input := encPair T O
  let carry := fst input B
  let b := snd input B
  have binaryPath := (AutarkyProfile.dedup_poly R).comp pairClosures_poly
  have finish := optionElimWithInput (body := fun (p : Table × Option Bool) v => patches p.1 v) (snd T O)
    (binaryPath.comp (fst T O)) (patches_poly.comp (carry.fst'.prod b))
  exact finish.of_enc_eq (fun p => by cases p.2 <;> rfl)

end CanonicalResidual.TernaryMixedRelation
