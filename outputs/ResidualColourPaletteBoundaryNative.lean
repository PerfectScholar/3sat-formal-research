import ResidualColourPaletteBoundaryTables

namespace CanonicalResidual.ColourApexFold.PaletteBoundary

open Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Complexity hiding Graph
open TerminalPadding.PairBank.Choice
open PalettePaths (slots)
open CrownSideRepair (boundary boundary_poly)
open TwoPortProjection.Discovery (component component_poly)
open SameScopeTrim (value value_poly)
open ClosedComponentSqueeze (assignments assignments_poly)

private abbrev N := encNat
private abbrev B := encBool
private abbrev V := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev G := encPair V Es
private abbrev Tr := encPair N (encPair N N)
private abbrev P := encPair G Tr
private abbrev PN := encPair P N
private abbrev PV := encPair P V
private abbrev PE := encPair P E
private abbrev W := encList B
private abbrev NW := encPair V W
private abbrev L := encPair N B
private abbrev Row := encList L
private abbrev F := encCNF
private abbrev O := encOption F

set_option maxHeartbeats 650000
set_option maxRecDepth 5500

private theorem slots_native : ComputableInPolyTime slots Tr V := by
  let t := id' (encIn := Tr)
  exact cons' t.fst' (cons' t.snd'.fst' (cons' t.snd'.snd' (const [])))

private theorem anchors_poly : ComputableInPolyTime (fun p : Input => slots p.2) P V :=
  slots_native.comp (snd G Tr)

private theorem triangle_poly : ComputableInPolyTime graphTriangle P B := by
  let f := fst P N
  let v := snd P N
  let hasVertex := contains f.fst'.fst' v
  let allLive := allWithInput (test := fun (p : Input) v => p.1.1.contains v) anchors_poly hasVertex
  let p := id' (encIn := P)
  let three := beq (length_list_binary' ((AutarkyProfile.dedup_poly N).comp anchors_poly)) (const 3)
  let oneTwo := adjacent_poly.comp (p.fst'.prod (p.snd'.fst'.prod p.snd'.snd'.fst'))
  let oneBase := adjacent_poly.comp (p.fst'.prod (p.snd'.fst'.prod p.snd'.snd'.snd'))
  let twoBase := adjacent_poly.comp (p.fst'.prod (p.snd'.snd'.fst'.prod p.snd'.snd'.snd'))
  exact bool_and' (bool_and' (bool_and' (bool_and' allLive three) oneTwo) oneBase) twoBase

private theorem fence_poly : ComputableInPolyTime (fun q : Input × Nat => fence q.1 q.2) PN B := by
  let p := fst P N
  let x := snd P N
  let hits := adjacent_poly.comp (p.fst'.prod (p.snd'.snd'.snd'.prod x))
  exact bool_or' (contains (anchors_poly.comp p) x) hits

private theorem names_poly : ComputableInPolyTime (fun p : Input => p.1.1.dedup) P V :=
  (AutarkyProfile.dedup_poly N).comp (fst G Tr).fst'

theorem outer_poly : ComputableInPolyTime outer P V :=
  filterWithInput (test := fence) names_poly fence_poly

theorem inner_poly : ComputableInPolyTime inner P V :=
  filterWithInput (test := fun p x => !fence p x) names_poly (bool_not.comp fence_poly)

private theorem hidden_poly : ComputableInPolyTime hidden P G :=
  induce_poly.comp ((fst G Tr).prod inner_poly)

theorem pieces_poly : ComputableInPolyTime pieces P (encList V) := by
  have perName : ComputableInPolyTime (fun q : Input × Nat => piece q.1 q.2) PN V :=
    (component_poly.comp ((hidden_poly.comp (fst P N)).prod (snd P N))).of_enc_eq (fun q =>
      congrArg V (piece_eq_component q.1 q.2))
  exact (AutarkyProfile.dedup_poly V).comp (mapWithInput (f := piece) inner_poly perName)

private theorem border_poly : ComputableInPolyTime (fun q : Input × List Nat => boundary q.1.1 q.2) PV V :=
  boundary_poly.comp ((fst P V).fst'.prod (snd P V))

private theorem local_edges_poly :
    ComputableInPolyTime (fun q : Input × List Nat => (localGraph q.1 q.2).2) PV Es := by
  let raw := (fst P V).fst'
  let all := listAppend' (snd P V) border_poly
  exact (snd V Es).comp (induce_poly.comp (raw.prod all))

private theorem pinned_poly : ComputableInPolyTime (fun q : Input × Nat => pinned q.1 q.2) PN (encOption N) := by
  let p := fst P N
  let x := snd P N
  let a := p.snd'.fst'
  let b := p.snd'.snd'.fst'
  let first := adjacent_poly.comp (p.fst'.prod (x.prod a))
  let second := adjacent_poly.comp (p.fst'.prod (x.prod b))
  let n := const (encIn := PN) (encOut := encOption N) none
  let k0 := const (encIn := PN) (encOut := encOption N) (some 0)
  let k1 := const (encIn := PN) (encOut := encOption N) (some 1)
  let k2 := const (encIn := PN) (encOut := encOption N) (some 2)
  exact (beq x a).ite k0 ((beq x b).ite k1 ((beq x p.snd'.snd'.snd').ite k2 (first.ite k1 (second.ite k0 n))))

private theorem free_poly : ComputableInPolyTime (fun q : Input × List Nat => free q.1 q.2) PV V := by
  let q := fst PV N
  let lookup := pinned_poly.comp (q.fst'.prod (snd PV N))
  have good : ComputableInPolyTime (fun q : (Input × List Nat) × Nat => (pinned q.1.1 q.2).isNone)
      (encPair PV N) B := (beq lookup (const none)).of_enc_eq (fun p => by
        cases found : pinned p.1.1 p.2 <;> simp [found])
  exact filterWithInput (test := fun q x => (pinned q.1 x).isNone)
    ((AutarkyProfile.dedup_poly N).comp (snd P V)) good

private theorem free_border_poly :
    ComputableInPolyTime (fun q : Input × List Nat => free q.1 (boundary q.1.1 q.2)) PV V :=
  free_poly.comp ((fst P V).prod border_poly)

private theorem colour_number_poly :
    ComputableInPolyTime (fun q : (Input × Bool) × Nat => colourNumber q.1.1 q.1.2 q.2)
      (encPair (encPair P B) N) N := by
  let q := fst (encPair P B) N
  let generated := pinned_poly.comp (q.fst'.prod (snd (encPair P B) N))
  let bitValue := q.snd'.ite (const (encOut := N) 1) (const (encOut := N) 0)
  exact (optionGetDWithInput generated bitValue).of_enc_eq (fun ⟨⟨q,b⟩,x⟩ => by cases b <;> rfl)

private theorem block_poly : ComputableInPolyTime (fun p : List Nat × List Bool => block p.1 p.2) NW Row := by
  let x := snd NW N
  let sign := bool_not.comp value_poly
  exact mapWithInput (f := fun (q : List Nat × List Bool) x => (x,!(value q.1 q.2 x))) (fst V W) (x.prod sign)

private theorem deny_rows_poly {A : Type} {enc : A ↪ List Bool} {ns : A → List Nat}
    {test : A → List Bool → Bool} (k : Nat) (names : ComputableInPolyTime ns enc V)
    (checks : ComputableInPolyTime (fun p : A × List Bool => test p.1 p.2) (encPair enc W) B) :
    ComputableInPolyTime (fun q => denyRows k (ns q) (test q)) enc F := by
  let words := (assignments_poly k).comp names
  let failures := filterWithInput (test := fun q w => !(test q w)) words (bool_not.comp checks)
  exact mapWithInput (f := fun q w => block (ns q) w) failures
    (block_poly.comp ((names.comp (fst enc W)).prod (snd enc W)))

private theorem guesses_poly (m : Nat) : ComputableInPolyTime (guesses m) V (encList V) := by
  let table := const (encIn := V) (encOut := encList (encList V)) (colourTable m)
  let lookup := listGetDWithInput table (length_list N) []
  exact lookup.of_enc_eq (fun _ => by rw [guesses,List.getD_eq_getElem?_getD])

private theorem colour_at_poly : ComputableInPolyTime
    (fun q : (List Nat × List Nat) × Nat => colourAt q.1.1 q.1.2 q.2) (encPair (encPair V V) N) N := by
  let p := fst (encPair V V) N
  let x := snd (encPair V V) N
  exact (listGetDWithInput p.snd' (idxOfWithInput p.fst' x) 0).of_enc_eq (fun _ => by
    rw [colourAt,List.getD_eq_getElem?_getD])

private theorem num_with_word_poly : ComputableInPolyTime
    (fun q : (Input × (List Nat × List Bool)) × Nat => colourNumber q.1.1 (value q.1.2.1 q.1.2.2 q.2) q.2)
      (encPair (encPair P NW) N) N := by
  let q := fst (encPair P NW) N
  let x := snd (encPair P NW) N
  let read := value_poly.comp (q.snd'.prod x)
  exact colour_number_poly.comp ((q.fst'.prod read).prod x)

private theorem edge_rows_poly : ComputableInPolyTime (fun q : Input × Edge => edgeRows q.1 q.2) PE F := by
  let q := id' (encIn := PE)
  let ns := free_poly.comp (q.fst'.prod (cons' q.snd'.fst' (cons' q.snd'.snd' (const []))))
  let start := fst PE W
  let word := snd PE W
  let reading := start.fst'.prod ((ns.comp start).prod word)
  let left := num_with_word_poly.comp (reading.prod start.snd'.fst')
  let right := num_with_word_poly.comp (reading.prod start.snd'.snd')
  exact deny_rows_poly 2 ns (bne left right)

private abbrev Rows := encPair PV W
private abbrev Batch := encPair Rows Es
private abbrev LocalWord := encPair Batch V

attribute [local irreducible] ComputableInPolyTime encPair encList in
private theorem region_read_poly : ComputableInPolyTime (fun q : (((Input × List Nat) × List Bool) × List Edge) × List Nat × Nat =>
    let p := q.1.1.1.1
    let r := q.1.1.1.2
    let ns := free p (boundary p.1 r)
    localColour p r q.2.1 (value ns q.1.1.2) q.2.2) (encPair Batch (encPair V N)) N := by
  let q := fst Batch (encPair V N)
  let r := q.fst'.fst'.snd'
  let w := (snd Batch (encPair V N)).fst'
  let x := (snd Batch (encPair V N)).snd'
  let words := (free_border_poly.comp q.fst'.fst').prod q.fst'.snd'
  let out := num_with_word_poly.comp ((q.fst'.fst'.fst'.prod words).prod x)
  let inside := colour_at_poly.comp ((r.prod w).prod x)
  exact (contains r x).ite inside out

attribute [local irreducible] ComputableInPolyTime encPair encList in
private theorem region_word_poly : ComputableInPolyTime (fun q : (((Input × List Nat) × List Bool) × List Edge) × List Nat =>
    let p := q.1.1.1.1
    let r := q.1.1.1.2
    let ns := free p (boundary p.1 r)
    q.1.2.all (edgeGood (localColour p r q.2 (value ns q.1.1.2)))) LocalWord B := by
  let src := fst LocalWord E
  let edge := snd LocalWord E
  let left := region_read_poly.comp (src.fst'.prod (src.snd'.prod edge.fst'))
  let right := region_read_poly.comp (src.fst'.prod (src.snd'.prod edge.snd'))
  exact allWithInput
    (test := fun (q : (((Input × List Nat) × List Bool) × List Edge) × List Nat) e =>
      edgeGood (localColour q.1.1.1.1 q.1.1.1.2 q.2
      (value (free q.1.1.1.1 (boundary q.1.1.1.1.1 q.1.1.1.2)) q.1.1.2)) e)
    (fst Batch V).snd' (bne left right)

attribute [local irreducible] ComputableInPolyTime encPair encList in
private theorem region_check_poly (m : Nat) : ComputableInPolyTime (fun q : (Input × List Nat) × List Bool =>
    regionGood m q.1.1 q.1.2 (value (free q.1.1 (boundary q.1.1.1 q.1.2)) q.2)) Rows B := by
  let cached := (id' (encIn := Rows)).prod (local_edges_poly.comp (fst PV W))
  let words := (guesses_poly m).comp (fst Rows Es).fst'.snd'
  have tester : ComputableInPolyTime (fun q : ((Input × List Nat) × List Bool) × List Edge =>
      (guesses m q.1.1.2).any fun w => q.2.all (edgeGood
        (localColour q.1.1.1 q.1.1.2 w (value (free q.1.1.1 (boundary q.1.1.1.1 q.1.1.2)) q.1.2)))) Batch B :=
    anyWithInput words region_word_poly
  exact tester.comp cached

private theorem region_rows_poly (m k : Nat) :
    ComputableInPolyTime (fun q : Input × List Nat => regionRows m k q.1 q.2) PV F :=
  deny_rows_poly k free_border_poly (region_check_poly m)

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem compiled_poly (m k : Nat) : ComputableInPolyTime (compiled m k) P F := by
  let scope := induce_poly.comp ((fst G Tr).prod outer_poly)
  let edges := (snd V Es).comp scope
  let outer := flatMapWithInput (f := edgeRows) edges edge_rows_poly
  let inside := flatMapWithInput (f := regionRows m k) pieces_poly (region_rows_poly m k)
  exact listAppend' outer inside

private theorem capacity_poly (m k : Nat) :
    ComputableInPolyTime (fun q : Input × List Nat => capacity m k q.1 q.2) PV B := by
  let small := binary_le' (length_list_binary' (snd P V)) (const m)
  let narrow := binary_le' (length_list_binary' free_border_poly) (const k)
  exact bool_and' small narrow

theorem compile_poly (m k : Nat) : ComputableInPolyTime (compile m k) P O := by
  let all := allWithInput (test := capacity m k) pieces_poly (capacity_poly m k)
  exact (bool_and' triangle_poly all).ite ((optionSome F).comp (compiled_poly m k)) (const none)

end CanonicalResidual.ColourApexFold.PaletteBoundary
