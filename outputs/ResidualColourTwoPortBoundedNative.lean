import ResidualColourTwoPortBounded

namespace CanonicalResidual.ColourApexFold.TwoPortProjection

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev N := encNat
private abbrev V := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev B := encBool
private abbrev H := encPair V Es
private abbrev Q := encPair H (encPair E V)
private abbrev T := encPair (encPair H (encPair E B)) Es
private abbrev A := encPair E (encPair B Es)
private abbrev S := encOption H

set_option maxHeartbeats 1300000

theorem closedCheck_poly : ComputableInPolyTime closedCheck Q B := by
  let q := id' (encIn := Q)
  let g := q.fst'
  let ports := q.snd'.fst'
  let r := q.snd'.snd'
  let different := bool_not.comp (beq ports.fst' ports.snd')
  let endpoints := bool_and' (bool_and' (contains g.fst' ports.fst') (contains g.fst' ports.snd')) different
  let excludes := bool_and' (bool_not.comp (contains r ports.fst')) (bool_not.comp (contains r ports.snd'))
  let p := fst Q N
  let x := snd Q N
  let coverage := allWithInput (test := fun (p : Proposal) x => p.1.1.contains x) r (contains p.fst'.fst' x)
  let xp := fst (encPair Q N) N
  let y := snd (encPair Q N) N
  let p' := xp.fst'
  let e' := p'.snd'.fst'
  let reach := bool_or' (bool_or' (beq y e'.fst') (beq y e'.snd')) (contains p'.snd'.snd' y)
  let link := adjacent_poly.comp (p'.fst'.prod (xp.snd'.prod y))
  have shuts := allWithInput (test := fun (p : Proposal × Nat) y =>
    !adjacent p.1.1 p.2 y || insideBoundary p.1 y) p.fst'.fst' (bool_or' (bool_not.comp link) reach)
  have isolation := allWithInput (test := fun (p : Proposal) x =>
    p.1.1.all (fun y => !adjacent p.1 x y || insideBoundary p y)) r shuts
  exact bool_and' (bool_and' endpoints (bool_and' excludes coverage)) isolation

theorem indexedColour_poly : ComputableInPolyTime
    (fun p : (Edge × Bool × List Edge) × Nat => indexedColour p.1.1 p.1.2.1 p.1.2.2 p.2)
    (encPair A N) N := by
  let p := fst A N
  let v := snd A N
  let item := snd (encPair A N) E
  let key := fst (encPair A N) E
  let found := findWithInput (test := fun (p : (Edge × Bool × List Edge) × Nat) (e : Edge) => e.1 == p.2)
    p.snd'.snd' (beq item.fst' key.snd')
  let record := optionGetDWithInput found (const (encOut := E) (0,0))
  let remainder := binary_mod' record.snd' (const (encOut := N) 3)
  let zero := const (encIn := encPair A N) (encOut := N) 0
  let one := const (encIn := encPair A N) (encOut := N) 1
  exact (beq v p.fst'.fst').ite zero ((beq v p.fst'.snd').ite (p.snd'.fst'.ite zero one) remainder)

theorem properIndexed_poly : ComputableInPolyTime properIndexed T B := by
  let h := fst T E
  let e := snd T E
  let key := h.fst'.snd'.fst'.prod (h.fst'.snd'.snd'.prod h.snd')
  let left := indexedColour_poly.comp (key.prod e.fst')
  let right := indexedColour_poly.comp (key.prod e.snd')
  exact allWithInput (test := fun (p : (Graph × Edge × Bool) × List Edge) (e : Edge) =>
    indexedColour p.1.2.1 p.1.2.2 p.2 e.1 != indexedColour p.1.2.1 p.1.2.2 p.2 e.2)
    (fst (encPair H (encPair E B)) Es).fst'.snd' (bool_not.comp (beq left right))

theorem interior_poly : ComputableInPolyTime (fun p : Proposal => interior p.1 p.2.1 p.2.2) Q H := by
  let p := id' (encIn := Q)
  let e := p.snd'.fst'
  exact induce_poly.comp (p.fst'.prod (cons' e.fst' (cons' e.snd' p.snd'.snd')))

theorem exterior_poly : ComputableInPolyTime (fun p : Proposal => exterior p.1 p.2.2) Q H := by
  let p := fst Q N
  let x := snd Q N
  have kept := filterWithInput (test := fun (p : Proposal) x => !p.2.2.contains x)
    (fst H (encPair E V)).fst' (bool_not.comp (contains p.snd'.snd' x))
  exact induce_poly.comp ((fst H (encPair E V)).prod kept)

private theorem checkWord_poly : ComputableInPolyTime (fun p : (Proposal × Bool) × List Nat => checkWord p.1 p.2)
    (encPair (encPair Q B) V) B := by
  let p := fst (encPair Q B) V
  let word := snd (encPair Q B) V
  let portsAndPhase := p.fst'.snd'.fst'.prod p.snd'
  let labels := (zip N N).comp (p.fst'.snd'.snd'.prod word)
  exact properIndexed_poly.comp ((p.fst'.fst'.prod portsAndPhase).prod labels)

private theorem localProblem_poly : ComputableInPolyTime localProblem Q Q :=
  interior_poly.prod (snd H (encPair E V))

private theorem checkInterior_poly (cap : Nat) : ComputableInPolyTime (checkInterior cap) (encPair Q B) B :=
  anyWithInput (test := checkWord) (const (encOut := encList V) (paletteWords cap)) checkWord_poly

theorem phaseCheck_poly (cap : Nat) : ComputableInPolyTime (phaseCheck cap) (encPair Q B) B :=
  (checkInterior_poly cap).comp ((localProblem_poly.comp (fst Q B)).prod (snd Q B))

private theorem eligibleRegion_poly (cap : Nat) : ComputableInPolyTime (eligibleRegion cap) Q B := by
  let r := (snd H (encPair E V)).snd'
  let nonempty := bool_not.comp ((listIsEmpty' N).comp r)
  let small := binary_le' (length_list_binary' r) (const (encOut := N) cap)
  exact bool_and' (bool_and' nonempty small) closedCheck_poly

private theorem rewrite_poly : ComputableInPolyTime
    (fun p : Proposal × Bool × Bool => rewrite p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
    (encPair Q (encPair B B)) S := by
  let p := fst Q (encPair B B)
  let same := (snd Q (encPair B B)).fst'
  let different := (snd Q (encPair B B)).snd'
  let outer := exterior_poly.comp p
  let atPorts := outer.prod p.snd'.fst'
  let finish := (optionSome H).comp PairQuotient.normalize_poly
  let identity := finish.comp outer
  let equated := finish.comp (PairQuotient.identify_poly.comp atPorts)
  let apart := finish.comp (PairQuotient.add_edge_poly.comp atPorts)
  exact same.ite (different.ite identity equated) (different.ite apart (const (encOut := S) none))

theorem project_poly (cap : Nat) : ComputableInPolyTime (project cap) Q (encOption S) := by
  let p := fst Q Q
  let inside := snd Q Q
  let same := (checkInterior_poly cap).comp (inside.prod (const (encOut := B) true))
  let different := (checkInterior_poly cap).comp (inside.prod (const (encOut := B) false))
  let packed := (optionSome S).comp (rewrite_poly.comp (p.prod (same.prod different)))
  let result := packed.comp ((id' (encIn := Q)).prod localProblem_poly)
  exact (eligibleRegion_poly cap).ite result (const (encOut := encOption S) none)

theorem rewrite_polytime :
    ComputableInPolyTime
      (fun p : Proposal × Bool × Bool => rewrite p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
      (encPair Q (encPair B B)) S :=
  rewrite_poly

end CanonicalResidual.ColourApexFold.TwoPortProjection
