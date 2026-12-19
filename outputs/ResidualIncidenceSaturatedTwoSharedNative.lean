import ResidualIncidenceSaturatedTwoShared

namespace CanonicalResidual.WideAuxiliary.JointBoundary.TwoShared

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open IncidenceSaturated (Input)
open Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 1100000
set_option maxRecDepth 13500

attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev N := encNat
private abbrev Ns := encList N
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev O := encOption C
private abbrev DuoCode := encPair L L
private abbrev W := encPair DuoCode (encPair DuoCode DuoCode)
private abbrev Bits := encPair B B
abbrev encLayout := encPair W Bits
private abbrev E := encPair C C
private abbrev Ends := encPair N N
private abbrev I := encPair C Ends
private abbrev D := encPair I encLayout

private theorem wire_poly (i : Fin 6) :
    ComputableInPolyTime (fun p : Layout => wire p i) encLayout L := by
  let w := fst W Bits
  fin_cases i
  · exact w.fst'.fst'
  · exact w.fst'.snd'
  · exact w.snd'.fst'.fst'
  · exact w.snd'.fst'.snd'
  · exact w.snd'.snd'.fst'
  · exact w.snd'.snd'.snd'

private theorem toggle_poly : ComputableInPolyTime (fun p : Cell × Bool => toggle p.2 p.1)
    (encPair L B) L :=
  (fst L B).fst'.prod (ComputableInPolyTime.bne (fst L B).snd' (snd L B))

private theorem row_poly {X : Type} {enc : X ↪ List Bool}
    {l r : X → Cell} (left : ComputableInPolyTime l enc L)
    (right : ComputableInPolyTime r enc L) :
    ComputableInPolyTime (fun p => ([l p,r p] : Clause Nat)) enc R :=
  cons' left (cons' right (const []))

private theorem single_poly {X : Type} {enc : X ↪ List Bool} {r : X → Clause Nat}
    (once : ComputableInPolyTime r enc R) :
    ComputableInPolyTime (fun p => ([r p] : CNF Nat)) enc C :=
  cons' once (const [])

private theorem double_poly {X : Type} {enc : X ↪ List Bool} {l r : X → Clause Nat}
    (first : ComputableInPolyTime l enc R) (second : ComputableInPolyTime r enc R) :
    ComputableInPolyTime (fun p => ([l p,r p] : CNF Nat)) enc C :=
  cons' first (single_poly second)

private theorem guard_poly : ComputableInPolyTime (fun p : Cell × CNF Nat => guard p.1.1 p.1.2 p.2)
    (encPair L C) C := by
  unfold guard
  exact mapWithInput (f := fun (p : Cell × CNF Nat) (r : Clause Nat) => p.1 :: r) (snd L C)
    (cons' (fst (encPair L C) R).fst' (snd (encPair L C) R))

theorem selector_poly : ComputableInPolyTime (fun p : Nat × Banks => selector p.1 p.2)
    (encPair N E) C := by
  let x := fst N E
  let f := snd N E
  exact listAppend' (guard_poly.comp ((x.prod (const (encOut := B) true)).prod f.fst'))
    (guard_poly.comp ((x.prod (const (encOut := B) false)).prod f.snd'))

private theorem aligned_poly : ComputableInPolyTime aligned encLayout E :=
  (single_poly (row_poly (wire_poly 0) (wire_poly 1))).prod
    (double_poly (row_poly (wire_poly 2) (wire_poly 3)) (row_poly (wire_poly 4) (wire_poly 5)))

private theorem crossed_poly : ComputableInPolyTime crossed encLayout E := by
  let flip (i : Fin 6) := toggle_poly.comp ((wire_poly i).prod (const (encOut := B) true))
  exact (double_poly (row_poly (wire_poly 0) (wire_poly 2)) (row_poly (flip 1) (wire_poly 4))).prod
    (double_poly (row_poly (wire_poly 1) (wire_poly 3)) (row_poly (flip 0) (wire_poly 5)))

private theorem separate_left_poly : ComputableInPolyTime separateLeft encLayout E :=
  (single_poly (row_poly (wire_poly 0) (wire_poly 1))).prod
    (single_poly (row_poly (wire_poly 2) (wire_poly 3)))

private theorem separate_right_poly : ComputableInPolyTime separateRight encLayout E := by
  let flags := snd W Bits
  let l := toggle_poly.comp ((wire_poly 0).prod flags.fst')
  let r := toggle_poly.comp ((wire_poly 1).prod flags.snd')
  exact (single_poly (row_poly l r)).prod (single_poly (row_poly (wire_poly 4) (wire_poly 5)))

theorem one_poly : ComputableInPolyTime (fun p : Layout × Nat => one p.1 p.2)
    (encPair encLayout N) C := by
  let both := ((snd W Bits).fst').ite crossed_poly aligned_poly
  exact selector_poly.comp ((snd encLayout N).prod (both.comp (fst encLayout N)))

theorem two_poly : ComputableInPolyTime (fun p : Layout × Nat × Nat => two p.1 p.2.1 p.2.2)
    (encPair encLayout Ends) C := by
  let layout := fst encLayout Ends
  let ends := snd encLayout Ends
  exact listAppend'
    (selector_poly.comp (ends.fst'.prod (separate_left_poly.comp layout)))
    (selector_poly.comp (ends.snd'.prod (separate_right_poly.comp layout)))

theorem decode_poly : ComputableInPolyTime decode C encLayout := by
  let row (i : Nat) := listGetDWithInput (id' (encIn := C)) (const i) ([] : Clause Nat)
  let lit (i j : Nat) := listGetDWithInput (row i) (const j) ((0,false) : Cell)
  let u := lit 0 1
  let v := lit 0 2
  let layout := (u.prod v).prod (((lit 1 1).prod (lit 1 2)).prod ((lit 3 1).prod (lit 3 2)))
  let first := ComputableInPolyTime.bne u.snd' (lit 2 1).snd'
  let second := ComputableInPolyTime.bne v.snd' (lit 2 2).snd'
  exact layout.prod (first.prod second)

private theorem names_poly : ComputableInPolyTime names encLayout Ns := by
  let n (i : Fin 6) := (wire_poly i).fst'
  exact cons' (n 0) (cons' (n 1) (cons' (n 2) (cons' (n 3) (cons' (n 4) (cons' (n 5) (const []))))))

private theorem shape_check_poly : ComputableInPolyTime shapeCheck encLayout B :=
  beq ((length_list N).comp ((AutarkyProfile.dedup_poly N).comp names_poly)) (const 6)

private theorem fresh_check_poly : ComputableInPolyTime (fun p : Layout × Nat => freshCheck p.1 p.2)
    (encPair encLayout N) B :=
  bool_not.comp (contains (names_poly.comp (fst encLayout N)) (snd encLayout N))

private theorem valid_against_poly : ComputableInPolyTime
    (fun p : Candidate × CNF Nat => validAgainst p.1 p.2) (encPair D C) B := by
  let d := fst D C
  let input := d.fst'
  let ends := input.snd'
  let p := d.snd'
  let flags := p.snd'
  let diff := ComputableInPolyTime.bne ends.fst' ends.snd'
  let shape := shape_check_poly.comp p
  let fx := fresh_check_poly.comp (p.prod ends.fst')
  let fy := fresh_check_poly.comp (p.prod ends.snd')
  let same := beq flags.fst' flags.snd'
  let actual := snd D C
  let expected := two_poly.comp (p.prod ends)
  exact bool_and' (bool_and' (bool_and' (bool_and' (bool_and' diff shape) fx) fy) same) (beq actual expected)

private theorem replacement_poly : ComputableInPolyTime replacement D C := by
  let input := fst I encLayout
  exact listAppend' (IncidenceSaturated.retained_poly.comp input)
    (one_poly.comp ((snd I encLayout).prod input.snd'.fst'))

private theorem check_against_poly : ComputableInPolyTime
    (fun p : Candidate × CNF Nat => checkAgainst p.1 p.2) (encPair D C) O :=
  valid_against_poly.ite ((optionSome C).comp (replacement_poly.comp (fst D C))) (const none)

attribute [local irreducible] checkAgainst IncidenceSaturated.touched in
theorem check_poly : ComputableInPolyTime check D O := by
  unfold check
  have assemble : ComputableInPolyTime (fun p : Candidate => (p,IncidenceSaturated.touched p.1))
      D (encPair D C) :=
    id'.prod (IncidenceSaturated.touched_poly.comp (fst I encLayout))
  exact check_against_poly.comp assemble

attribute [local irreducible] checkAgainst decode IncidenceSaturated.touched in
theorem compile_poly : ComputableInPolyTime compile I O := by
  unfold compile
  let rows := snd I C
  have assembled : ComputableInPolyTime (fun p : Input × CNF Nat => ((p.1,decode p.2),p.2))
      (encPair I C) (encPair D C) :=
    ((fst I C).prod (decode_poly.comp rows)).prod rows
  have read : ComputableInPolyTime (fun p : Input => (p,IncidenceSaturated.touched p))
      I (encPair I C) :=
    id'.prod IncidenceSaturated.touched_poly
  exact check_against_poly.comp (assembled.comp read)

def reduce (f : CNF Nat) : Option (CNF Nat) :=
  (PairUniversalErase.pairs f).findSome? fun e => compile (f,e)

private theorem reduce_found {f g : CNF Nat} (hit : reduce f = some g) :
    ∃ x y,compile (f,x,y) = some g := by
  obtain ⟨_,⟨x,y⟩,_,_,found,_⟩ := List.findSome?_eq_some_iff.mp hit
  exact ⟨x,y,found⟩

theorem reduce_sat {f g : CNF Nat} (hit : reduce f = some g) : g.Satisfiable ↔ f.Satisfiable := by
  obtain ⟨_,_,found⟩ := reduce_found hit
  exact compile_sat found

theorem reduce_width {f g : CNF Nat} (hit : reduce f = some g) (width : ∀ r ∈ f,r.length ≤ 3) :
    ∀ r ∈ g,r.length ≤ 3 := by
  obtain ⟨_,_,found⟩ := reduce_found hit
  exact check_width found width

theorem reduce_poly : ComputableInPolyTime reduce C O :=
  findSome_poly (offer := fun f e => compile (f,e)) PairUniversalErase.pairs_poly compile_poly

end CanonicalResidual.WideAuxiliary.JointBoundary.TwoShared
