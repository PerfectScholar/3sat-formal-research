import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourStarHorn
import ResidualNAEWireNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ColourApexFold (Edge adjacent_poly)

set_option maxRecDepth 17000
set_option maxHeartbeats 4300000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev V := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev H := encPair V Es
private abbrev T := encPair N E
private abbrev Ts := encList T
private abbrev A := encOption N
private abbrev R := encPair V A
private abbrev Rs := encList R
private abbrev C := encCNF
private abbrev O := encOption B
private abbrev OH := encOption H

theorem atom_poly (kind : Bool) : ComputableInPolyTime (fun p : Edge => atom kind p.1 p.2) E N :=
  CanonicalResidual.NAE.pair_nat_poly.comp
    ((const (encOut := N) (if kind then 1 else 0)).prod CanonicalResidual.NAE.pair_nat_poly)

private theorem facts_at_poly : ComputableInPolyTime factsAt N Rs := by
  let doubled := (id' (encIn := N)).prod (id' (encIn := N))
  let reflexive := (const (encOut := V) []).prod ((optionSome N).comp ((atom_poly false).comp doubled))
  let falseSelf := (cons' ((atom_poly true).comp doubled) (const (encOut := V) [])).prod
    (const (encOut := A) none)
  exact cons' reflexive (cons' falseSelf (const (encOut := Rs) []))

private theorem across_poly : ComputableInPolyTime across E Rs := by
  let reversed := (snd N N).prod (fst N N)
  let facts := const (encIn := E) (encOut := V) []
  let head := (optionSome N).comp (atom_poly true)
  exact cons' (facts.prod head) (cons' (facts.prod (head.comp reversed)) (const (encOut := Rs) []))

private theorem symmetric_poly : ComputableInPolyTime symmetric E Rs := by
  let reversed := (snd N N).prod (fst N N)
  let row := fun kind => (cons' (atom_poly kind) (const (encOut := V) [])).prod
    ((optionSome N).comp ((atom_poly kind).comp reversed))
  exact cons' (row false) (cons' (row true) (const (encOut := Rs) []))

theorem pairs_poly : ComputableInPolyTime pairs V Es := by
  let pair := encPair V N
  let p := fst pair N
  let y := snd pair N
  let row := mapWithInput (f := fun (q : List Nat × Nat) v => (q.2,v)) (fst V N) (p.snd'.prod y)
  exact flatMapWithInput (f := fun (ns : List Nat) u => ns.map (u,·)) (id' (encIn := V)) row

private theorem triples_poly : ComputableInPolyTime triples V Ts := by
  let first := encPair V N
  let second := encPair first N
  let args := fst second N
  let w := snd second N
  let build := args.fst'.snd'.prod (args.snd'.prod w)
  let tail := mapWithInput (f := fun (p : (List Nat × Nat) × Nat) w => (p.1.2,p.2,w))
    (fst first N).fst' build
  let pair := flatMapWithInput (f := fun (p : List Nat × Nat) v => p.1.map fun w => (p.2,v,w))
    (fst V N) tail
  exact flatMapWithInput (f := fun (ns : List Nat) u => ns.flatMap fun v => ns.map fun w => (u,v,w))
    (id' (encIn := V)) pair

private theorem triple_rules_poly : ComputableInPolyTime tripleRules T Rs := by
  let t := id' (encIn := T)
  let ab := t.fst'.prod t.snd'.fst'
  let bc := t.snd'
  let ac := t.fst'.prod t.snd'.snd'
  let nil := const (encIn := T) (encOut := V) []
  let first := cons' ((atom_poly false).comp ab)
    (cons' ((atom_poly false).comp bc) nil)
  let next := cons' ((atom_poly false).comp ab)
    (cons' ((atom_poly true).comp bc) nil)
  let same := (optionSome N).comp ((atom_poly false).comp ac)
  let different := (optionSome N).comp ((atom_poly true).comp ac)
  exact cons' (first.prod same) (cons' (next.prod different) (const (encOut := Rs) []))

private theorem has_star_poly : ComputableInPolyTime
    (fun p : ColourGraph × Triple => hasStar p.1 p.2) (encPair H T) B := by
  let input := encPair H T
  let p := fst input N
  let u := snd input N
  let t := p.snd'
  let first := adjacent_poly.comp (p.fst'.prod (u.prod t.fst'))
  let second := adjacent_poly.comp (p.fst'.prod (u.prod t.snd'.fst'))
  let third := adjacent_poly.comp (p.fst'.prod (u.prod t.snd'.snd'))
  exact anyWithInput (test := fun (s : ColourGraph × Triple) v =>
    ColourApexFold.adjacent s.1 v s.2.1 && ColourApexFold.adjacent s.1 v s.2.2.1 &&
      ColourApexFold.adjacent s.1 v s.2.2.2)
    (fst H T).fst' (bool_and' (bool_and' first second) third)

private theorem star_rule_poly : ComputableInPolyTime starRule T R := by
  let t := id' (encIn := T)
  let first := (atom_poly true).comp (t.fst'.prod t.snd'.fst')
  let last := (atom_poly true).comp t.snd'
  let conclusion := (atom_poly false).comp (t.fst'.prod t.snd'.snd')
  exact (cons' first (cons' last (const (encOut := V) []))).prod ((optionSome N).comp conclusion)

private theorem rules_poly : ComputableInPolyTime rules H Rs := by
  let names := (CanonicalResidual.AutarkyProfile.dedup_poly N).comp (fst V Es)
  let ts := triples_poly.comp names
  let root := CanonicalResidual.NAE.listFlatMap_poly facts_at_poly |>.comp names
  let edge := CanonicalResidual.NAE.listFlatMap_poly across_poly |>.comp (snd V Es)
  let together := CanonicalResidual.NAE.listFlatMap_poly symmetric_poly |>.comp (pairs_poly.comp names)
  let everyTriple := CanonicalResidual.NAE.listFlatMap_poly triple_rules_poly |>.comp ts
  let stars := filterWithInput (test := hasStar) ts has_star_poly
  let fix := (map star_rule_poly).comp stars
  exact listAppend' root (listAppend' edge (listAppend' together (listAppend' everyTriple fix)))

private theorem emit_poly : ComputableInPolyTime emit R (encList (encPair N B)) := by
  let negative := (map ((id' (encIn := N)).prod (const (encOut := B) false))).comp (fst V A)
  let p := fst R N
  let x := snd R N
  let pos := x.prod (const (encOut := B) true)
  refine (optionElimWithInput (body := fun (s : Rule) n => (n,true) :: s.1.map (fun x => (x,false)))
    (snd V A) negative (cons' pos (negative.comp p))).of_enc_eq ?_
  intro r
  unfold emit
  simp only [Function.comp_apply]
  cases r.2 <;> rfl

theorem board_poly : ComputableInPolyTime board H C :=
  (map emit_poly).comp rules_poly

theorem closure_poly : ComputableInPolyTime closure H V :=
  HornSAT.computableInPolyTime_forced.comp board_poly

theorem representative_poly :
    ComputableInPolyTime (fun p : (ColourGraph × List Nat) × Nat => representative p.1.1 p.1.2 p.2)
      (encPair (encPair H V) N) N := by
  let q := encPair H V
  let p := encPair q N
  let state := fst p N
  let u := snd p N
  let atom := (atom_poly false).comp (u.prod state.snd')
  let hit := contains state.fst'.snd' atom
  let found := findWithInput (test := fun (p : (ColourGraph × List Nat) × Nat) u =>
    p.1.2.contains (StarHorn.atom false u p.2)) (fst q N).fst'.fst' hit
  exact optionGetDWithInput found (snd q N)

theorem contract_poly : ComputableInPolyTime contract H H := by
  let q := encPair H V
  let p := fst q E
  let edge := snd q E
  let u := representative_poly.comp (p.prod edge.fst')
  let v := representative_poly.comp (p.prod edge.snd')
  let names := mapWithInput (f := fun (p : ColourGraph × List Nat) v => representative p.1 p.2 v)
    (fst H V).fst' representative_poly
  let edges := mapWithInput (f := fun (p : ColourGraph × List Nat) (e : Edge) =>
    (representative p.1 p.2 e.1,representative p.1 p.2 e.2)) (fst H V).snd' (u.prod v)
  exact (((CanonicalResidual.AutarkyProfile.dedup_poly N).comp names).prod edges).comp
    ((id' (encIn := H)).prod closure_poly)

theorem reduce_poly : ComputableInPolyTime reduce H OH :=
  (HornSAT.computableInPolyTime_solve.comp board_poly).ite
    ((optionSome H).comp contract_poly) (const (encOut := OH) none)

theorem solve_graph_poly (cap : Nat) : ComputableInPolyTime (solveGraph cap) H O := by
  let downstream := ThreePort.solve_graph_poly (ThreePort.capped_poly cap)
  refine (optionElimWithInput (body := fun (_ : ColourGraph) h => ThreePort.solveGraph (ThreePort.capped cap) h)
    reduce_poly (const (encOut := O) (some false)) (downstream.comp (snd H H))).of_enc_eq ?_
  intro g
  rfl

theorem solve_cnf_poly (cap : Nat) : ComputableInPolyTime (solveCNF cap) C O :=
  (optionElimWithInput (body := fun (_ : CNF Nat) g => solveGraph cap g)
    (read_colour_graph_poly.comp parity_source_poly) (const (encOut := O) none)
    ((solve_graph_poly cap).comp (snd C H))).of_enc_eq (fun f => by
      unfold solveCNF
      simp only [Function.comp_apply]
      cases readColourGraph (paritySource f) <;> rfl)

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn
