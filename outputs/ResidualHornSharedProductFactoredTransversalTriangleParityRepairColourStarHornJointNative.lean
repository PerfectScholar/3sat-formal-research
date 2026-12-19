import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourStarHornJoint

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxRecDepth 16500
set_option maxHeartbeats 550000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev V := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev H := encPair V Es
private abbrev K := encPair B E
private abbrev Ks := encList K
private abbrev D := encPair K K
private abbrev Ds := encList D
private abbrev C := encCNF
private abbrev R := encList (encPair N B)
private abbrev I := encPair C Ks
private abbrev O := encOption B
private abbrev OH := encOption H

theorem combinations_poly : ComputableInPolyTime combinations Ks Ds := by
  let u := fst (encPair Ks K) K
  let v := snd (encPair Ks K) K
  let row := mapWithInput (f := fun (p : List Test × Test) y => (p.2,y)) (fst Ks K) (u.snd'.prod v)
  exact flatMapWithInput (f := fun (ts : List Test) x => ts.map (x,·)) (id' (encIn := Ks)) row

private theorem trial_poly : ComputableInPolyTime (fun p : CNF Nat × Query => trial p.1 p.2) (encPair C D) C := by
  let q := snd C D
  let entries := cons' q.fst' (cons' q.snd' (const (encOut := Ks) []))
  exact listAppend' (units_poly.comp entries) (fst C D)

private theorem rejects_poly : ComputableInPolyTime (fun p : CNF Nat × Query => rejects p.1 p.2) (encPair C D) B :=
  bool_not.comp (HornSAT.computableInPolyTime_solve.comp trial_poly)

private theorem implication_poly : ComputableInPolyTime implication D R := by
  let a := atom_of_poly.comp (fst K K)
  let b := atom_of_poly.comp (other_poly.comp (snd K K))
  exact cons' (b.prod (const (encOut := B) true))
    (cons' (a.prod (const (encOut := B) false)) (const (encOut := R) []))

section
attribute [local irreducible] rejects combinations implication board targets

theorem compiled_poly : ComputableInPolyTime compiled H C := by
  have mesh : ComputableInPolyTime (fun i : Input => combinations i.2) I Ds :=
    combinations_poly.comp (snd C Ks)
  have unpack : ComputableInPolyTime (fun z : Input × Query => (z.1.1,z.2))
      (encPair I D) (encPair C D) :=
    ((fst I D).fst').prod (snd I D)
  have check : ComputableInPolyTime (fun z : Input × Query => rejects z.1.1 z.2)
      (encPair I D) B := rejects_poly.comp unpack
  have kept : ComputableInPolyTime (fun i : Input => (combinations i.2).filter (rejects i.1)) I Ds :=
    filterWithInput (test := fun (i : Input) (k : Query) => rejects i.1 k) mesh check
  have additions : ComputableInPolyTime
      (fun i : Input => ((combinations i.2).filter (rejects i.1)).map implication) I C :=
    (map implication_poly).comp kept
  have fullBoard : ComputableInPolyTime
      (fun i : Input => i.1 ++ ((combinations i.2).filter (rejects i.1)).map implication) I C :=
    listAppend' (fst C Ks) additions
  have entry : ComputableInPolyTime (fun g : ColourGraph => (board g,targets g)) H I :=
    board_poly.prod targets_poly
  unfold compiled
  exact fullBoard.comp entry

end

theorem finish_poly : ComputableInPolyTime finish H C := by
  let setupTime := compiled_poly.prod targets_poly
  exact formula_poly.comp ((id' (encIn := I)).prod learned_poly) |>.comp setupTime

theorem reduce_poly : ComputableInPolyTime reduce H OH := by
  let g := fst H C
  let b := snd H C
  let accepted := HornSAT.computableInPolyTime_solve.comp b
  let least := HornSAT.computableInPolyTime_forced.comp b
  let result := (optionSome H).comp (transfer_poly.comp (g.prod least))
  exact (accepted.ite result (const (encOut := OH) none)).comp ((id' (encIn := H)).prod finish_poly)

theorem solve_graph_poly (cap : Nat) : ComputableInPolyTime (solveGraph cap) H O :=
  optionElimWithInput (body := fun (_ : ColourGraph) h => ThreePort.solveGraph (ThreePort.capped cap) h)
    reduce_poly (const (encOut := O) (some false))
    ((ThreePort.solve_graph_poly (ThreePort.capped_poly cap)).comp (snd H H))

theorem solve_cnf_poly (cap : Nat) : ComputableInPolyTime (solveCNF cap) C O :=
  (optionElimWithInput (body := fun (_ : CNF Nat) g => solveGraph cap g)
    (read_colour_graph_poly.comp parity_source_poly) (const (encOut := O) none)
    ((solve_graph_poly cap).comp (snd encCNF H))).of_enc_eq (fun f => by
      unfold solveCNF
      simp only [Function.comp_apply]
      cases readColourGraph (paritySource f) <;> rfl)

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint
