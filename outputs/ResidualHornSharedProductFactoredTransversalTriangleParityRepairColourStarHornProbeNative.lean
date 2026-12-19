import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourStarHornProbe

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ColourApexFold (Edge)

set_option maxRecDepth 17000
set_option maxHeartbeats 4300000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev V := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev H := encPair V Es
private abbrev K := encPair B E
private abbrev Ks := encList K
private abbrev C := encCNF
private abbrev R := encList (encPair N B)
private abbrev I := encPair C Ks
private abbrev S := encPair I Ks
private abbrev O := encOption B
private abbrev OH := encOption H

theorem atom_of_poly : ComputableInPolyTime atomOf K N :=
  ((fst B E).ite ((atom_poly true).comp (snd B E)) ((atom_poly false).comp (snd B E))).of_enc_eq
    (fun p => by rcases p with ⟨kind,e⟩; cases kind <;> rfl)

theorem other_poly : ComputableInPolyTime other K K :=
  (bool_not.comp (fst B E)).prod (snd B E)

private theorem unit_poly : ComputableInPolyTime (fun t => ([(atomOf t,true)] : Clause Nat)) K R :=
  cons' (atom_of_poly.prod (const (encOut := B) true)) (const (encOut := R) [])

theorem units_poly : ComputableInPolyTime units Ks C := map unit_poly

theorem targets_poly : ComputableInPolyTime targets H Ks := by
  let ns := (CanonicalResidual.AutarkyProfile.dedup_poly N).comp (fst V Es)
  let es := StarHorn.pairs_poly.comp ns
  let p := id' (encIn := E)
  let same := (const (encOut := B) false).prod p
  let different := (const (encOut := B) true).prod p
  let two := cons' same (cons' different (const (encOut := Ks) []))
  exact (CanonicalResidual.AutarkyProfile.dedup_poly K).comp
    ((CanonicalResidual.NAE.listFlatMap_poly two).comp es)

private theorem setup_poly : ComputableInPolyTime setup H I := board_poly.prod targets_poly

theorem formula_poly : ComputableInPolyTime formula S C :=
  listAppend' (fst I Ks).fst' (units_poly.comp (snd I Ks))

private theorem negate_test_poly : ComputableInPolyTime (fun p : CNF Nat × Test => negateTest p.1 p.2)
    (encPair C K) C :=
  cons' (unit_poly.comp (other_poly.comp (snd C K))) (fst C K)

private theorem accepts_fact_poly :
    ComputableInPolyTime (fun p : (CNF Nat × List Test) × Test => acceptsFact p.1.1 p.1.2 p.2)
      (encPair I K) B := by
  let p := fst I K
  let test := snd I K
  let tried := negate_test_poly.comp (p.fst'.prod test)
  exact bool_or' (contains p.snd' test) (bool_not.comp (HornSAT.computableInPolyTime_solve.comp tried))

theorem advance_poly : ComputableInPolyTime (fun q : Input × List Test => advance q.1 q.2) S Ks := by
  let payload := encPair I Ks
  let ctx := fst I Ks
  let prior := snd I Ks
  let ready := HornSAT.computableInPolyTime_solve.comp (fst I Ks).fst'
  let q := fst payload K
  let t := snd payload K
  let gate := accepts_fact_poly.comp ((q.fst'.fst'.prod q.snd').prod t)
  let filtered := filterWithInput
    (test := fun (p : Input × List Test) (t : Test) => acceptsFact p.1.1 p.2 t) ctx.snd' gate
  let run := ready.ite filtered prior
  exact run.comp ((formula_poly.prod ctx.snd').prod prior)

private theorem fuel_poly : ComputableInPolyTime (fun p : Input => p.2.length+1) I U := by
  have count := (length_list K).comp (snd C Ks)
  exact unary_add' count (const (encOut := U) 1)

theorem learned_poly : ComputableInPolyTime learned I Ks := by
  exact ComputableInPolyTime.iterateWith (id' (encIn := I)) fuel_poly (const (encOut := Ks) [])
    advance_poly (snd C Ks).polyBounded_length
    (fun p n _ => length_encList_sublist K (rounds_sublist p n))

theorem finish_poly : ComputableInPolyTime finish H C :=
  formula_poly.comp ((id' (encIn := I)).prod learned_poly) |>.comp setup_poly

private theorem extra_edges_poly :
    ComputableInPolyTime (fun p : ColourGraph × List Nat => extraEdges p.1 p.2) (encPair H V) Es := by
  let q := encPair H V
  let names := (CanonicalResidual.AutarkyProfile.dedup_poly N).comp (fst H V).fst'
  let es := StarHorn.pairs_poly.comp names
  let state := fst q E
  let edge := snd q E
  let key := (atom_poly true).comp edge
  exact filterWithInput (test := fun (p : ColourGraph × List Nat) (e : Edge) => p.2.contains (atom true e.1 e.2))
    es (contains state.snd' key)

theorem transfer_poly : ComputableInPolyTime (fun p : ColourGraph × List Nat => transfer p.1 p.2)
    (encPair H V) H := by
  let q := encPair H V
  let p := fst q E
  let e := snd q E
  let first := representative_poly.comp (p.prod e.fst')
  let second := representative_poly.comp (p.prod e.snd')
  let names := mapWithInput (f := fun (p : ColourGraph × List Nat) v => representative p.1 p.2 v)
    (fst H V).fst' representative_poly
  let edges := listAppend' (fst H V).snd' extra_edges_poly
  let newEdges := mapWithInput (f := fun (p : ColourGraph × List Nat) (e : Edge) =>
    (representative p.1 p.2 e.1,representative p.1 p.2 e.2)) edges (first.prod second)
  exact ((CanonicalResidual.AutarkyProfile.dedup_poly N).comp names).prod newEdges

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
    ((solve_graph_poly cap).comp (snd C H))).of_enc_eq (fun f => by
      unfold solveCNF
      simp only [Function.comp_apply]
      cases readColourGraph (paritySource f) <;> rfl)

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe
