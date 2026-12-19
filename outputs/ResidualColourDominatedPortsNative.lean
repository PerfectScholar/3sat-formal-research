import ResidualColourDominatedPorts
import ResidualColourOnePortPeelNative
import ResidualColourTwoPortBoundedNative
import ResidualColourTileKeysNative

namespace CanonicalResidual.ColourApexFold

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev E := TileKeys.encPorts
private abbrev Es := encList E
private abbrev H := TileKeys.encNetwork
private abbrev V := encList N

namespace BinaryMenus

abbrev encTable := encList (encPair N E)
abbrev encInput := encPair H encTable

private abbrev T := encTable
private abbrev I := encInput
private abbrev BB := encPair B B
private abbrev F := encPair T E
private abbrev J := encPair F BB
private abbrev R := BatchBinary.encRow

set_option maxHeartbeats 950000

private theorem code_poly :
    ComputableInPolyTime (fun p : Edge × Bool => code p.1 p.2) (encPair E B) N := by
  let options := fst E B
  exact binary_mod' ((snd E B).ite options.snd' options.fst') (const (encOut := N) 3)

attribute [local irreducible] code in
private theorem collision_poly :
    ComputableInPolyTime (fun p : (Table × Edge) × (Bool × Bool) => collision p.1.1 p.1.2 p.2) J B := by
  let q := fst F BB
  let b := snd F BB
  let lookup := TileKeys.lookup_poly E (0,0)
  let atX := lookup.comp (q.fst'.prod q.snd'.fst')
  let atY := lookup.comp (q.fst'.prod q.snd'.snd')
  exact beq (code_poly.comp (atX.prod b.fst')) (code_poly.comp (atY.prod b.snd'))

private theorem forbidden_poly :
    ComputableInPolyTime (fun p : Edge × (Bool × Bool) => forbidden p.1 p.2) (encPair E BB) R := by
  let e := fst E BB
  let b := snd E BB
  let x := e.fst'.prod (bool_not.comp b.fst')
  let y := e.snd'.prod (bool_not.comp b.snd')
  exact cons' x (cons' y (const (encOut := R) []))

attribute [local irreducible] collision forbidden in
private theorem edgeRows_poly :
    ComputableInPolyTime (fun p : Table × Edge => edgeRows p.1 p.2) F encCNF := by
  let plans := const (encIn := F) (encOut := encList BB) bits
  let conflicts := filterWithInput (test := fun (p : Table × Edge) b => collision p.1 p.2 b) plans collision_poly
  let inputs := (fst F BB).snd'.prod (snd F BB)
  exact mapWithInput (f := fun (p : Table × Edge) b => forbidden p.2 b) conflicts (forbidden_poly.comp inputs)

attribute [local irreducible] edgeRows in
theorem compile_poly : ComputableInPolyTime compile I encCNF := by
  let p := fst I E
  let row := edgeRows_poly.comp (p.snd'.prod (snd I E))
  exact flatMapWithInput (f := fun (q : Input) e => edgeRows q.2 e) (fst H T).snd' row

theorem solve_poly : ComputableInPolyTime solve I B := TwoSAT.computableInPolyTime_solve.comp compile_poly

end BinaryMenus

namespace DominatedPorts

open TwoPortProjection (Proposal)

abbrev encProposal := encPair H (encPair E V)
abbrev encPhases := encPair B B
private abbrev Q := encProposal
private abbrev P := encPair H (encPair E B)
private abbrev S := encOption H

set_option maxHeartbeats 1000000

theorem dominated_poly : ComputableInPolyTime dominated Q B := by
  let q := fst Q N
  let v := snd Q N
  let left := adjacent_poly.comp (q.fst'.prod (q.snd'.fst'.fst'.prod v))
  let right := adjacent_poly.comp (q.fst'.prod (q.snd'.fst'.snd'.prod v))
  exact allWithInput (test := fun (p : Proposal) v => adjacent p.1 p.2.1.1 v || adjacent p.1 p.2.1.2 v)
    (snd H (encPair E V)).snd' (bool_or' left right)

theorem eligible_poly : ComputableInPolyTime eligible Q B := by
  let region := (snd H (encPair E V)).snd'
  let used := bool_not.comp ((listIsEmpty' N).comp region)
  exact bool_and' (bool_and' used TwoPortProjection.closedCheck_poly) dominated_poly

private theorem menu_poly : ComputableInPolyTime (fun p : Context × Nat => menu p.1 p.2) (encPair P N) E := by
  let p := fst P N
  let v := snd P N
  let first := p.snd'.fst'.fst'
  let last := p.snd'.fst'.snd'
  let same := p.snd'.snd'
  let right := same.ite (const (encOut := N) 0) (const (encOut := N) 1)
  let vetoZero := bool_or' (adjacent_poly.comp (p.fst'.prod (first.prod v))) same
  let free := vetoZero.ite (const (encOut := E) (1,2)) (const (encOut := E) (0,2))
  exact (beq v first).ite (const (encOut := E) (0,0)) ((beq v last).ite (right.prod right) free)

attribute [local irreducible] menu in
theorem menus_poly : ComputableInPolyTime menus P BinaryMenus.encInput := by
  let v := snd P N
  let g := fst H (encPair E B)
  let choices := mapWithInput (f := fun (q : Context) x => (x,menu q x)) g.fst' (v.prod menu_poly)
  exact g.prod choices

private theorem inside_poly : ComputableInPolyTime inside Q H := by
  let g := fst H (encPair E V)
  let pair := (snd H (encPair E V)).fst'
  let r := (snd H (encPair E V)).snd'
  exact induce_poly.comp (g.prod (cons' pair.fst' (cons' pair.snd' r)))

private theorem solvePhase_poly : ComputableInPolyTime solvePhase P B :=
  BinaryMenus.solve_poly.comp menus_poly

attribute [local irreducible] solvePhase inside in
theorem phase_poly : ComputableInPolyTime phaseCheck (encPair Q B) B := by
  let p := fst Q B
  let graph := inside_poly.comp p
  let packed := graph.prod (p.snd'.fst'.prod (snd Q B))
  exact solvePhase_poly.comp packed

attribute [local irreducible] solvePhase inside in
theorem phases_poly : ComputableInPolyTime phases Q encPhases := by
  let both := encPair H E
  let pair := (snd H (encPair E V)).fst'
  let separately := fun same => solvePhase_poly.comp
    ((fst H E).prod ((snd H E).prod (const (encIn := both) (encOut := B) same)))
  exact ((separately true).prod (separately false)).comp (inside_poly.prod pair)

attribute [local irreducible] phases eligible TwoPortProjection.rewrite in
theorem project_poly : ComputableInPolyTime project Q (encOption S) := by
  let p := id' (encIn := Q)
  let rewrite := TwoPortProjection.rewrite_polytime.comp (p.prod phases_poly)
  exact eligible_poly.ite ((optionSome S).comp rewrite) (const (encOut := encOption S) none)

attribute [local irreducible] OnePortPeel.check shadows in
theorem bad_neighbourhood_poly : ComputableInPolyTime badNeighbourhood H B := by
  let neighbourhood := (fst H N).prod shadows_poly
  exact anyWithInput (test := fun (g : Graph) v => !OnePortPeel.check g (shadows g v))
    (fst V Es) (bool_not.comp (OnePortPeel.check_poly.comp neighbourhood))

end DominatedPorts

end CanonicalResidual.ColourApexFold
