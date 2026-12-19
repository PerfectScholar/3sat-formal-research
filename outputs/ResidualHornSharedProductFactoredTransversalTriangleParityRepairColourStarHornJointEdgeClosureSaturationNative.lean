import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourStarHornJointEdgeClosureSaturation

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ColourApexFold (Edge)
open ColourApexFold.PairQuotient (normalize_poly pool_poly pool_sublist)

set_option maxRecDepth 18500
set_option maxHeartbeats 950000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev V := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev H := encPair V Es
private abbrev Ks := encList (encPair B E)
private abbrev Q := encPair H Es
private abbrev C := encCNF
private abbrev S := encOption H
private abbrev O := encOption B
private abbrev T := encPair B S

theorem reanchor_poly :
    ComputableInPolyTime (fun p : ColourGraph × ColourGraph => reanchor p.1 p.2) (encPair H H) H := by
  let stored := fst (encPair H H) N
  have keep := contains stored.snd'.fst' (snd (encPair H H) N)
  have names := filterWithInput
    (test := fun (p : ColourGraph × ColourGraph) (v : Nat) => p.2.1.contains v) (fst H H).fst' keep
  exact normalize_poly.comp (names.prod (snd H H).snd')

private theorem board_with_poly : ComputableInPolyTime boardWith Q C := by
  have unitsFrom : ComputableInPolyTime (fun es : List Edge => es.map (false,·)) Es Ks :=
    map ((const (encOut := B) false).prod (id' (encIn := E)))
  exact listAppend' (board_poly.comp (fst H Es)) (units_poly.comp (unitsFrom.comp (snd H Es)))

private theorem take_step_poly :
    ComputableInPolyTime (fun a : (ColourGraph × List Edge) × CNF Nat => takeStep a.1 a.2) (encPair Q C) S := by
  let p := fst Q C
  let b := snd Q C
  let g := p.fst'
  let least := HornSAT.computableInPolyTime_forced.comp b
  let reduced := transfer_poly.comp (g.prod least)
  let answer := (optionSome H).comp (reanchor_poly.comp (g.prod reduced))
  have empty : ComputableInPolyTime (fun a : (ColourGraph × List Edge) × CNF Nat => a.1.2.isEmpty)
      (encPair Q C) B := (beq p.snd' (const (encOut := Es) [])).of_enc_eq
        (fun a => by cases a.1.2 <;> rfl)
  let ready := HornSAT.computableInPolyTime_solve.comp b
  exact ready.ite (empty.ite ((optionSome H).comp g) answer) (const (encOut := S) none)

theorem step_poly : ComputableInPolyTime step H S := by
  have prepare : ComputableInPolyTime (fun g : ColourGraph => (g,selected g)) H Q :=
    (id' (encIn := H)).prod selected_poly
  exact take_step_poly.comp (((id' (encIn := Q)).prod board_with_poly).comp prepare)

theorem advance_poly : ComputableInPolyTime advance S S :=
  (optionElimWithInput (body := fun (_ : Option ColourGraph) g => step g)
    (id' (encIn := S)) (const (encOut := S) none) (step_poly.comp (snd S H))).of_enc_eq
    (fun st => by cases st <;> rfl)

private theorem origin_poly : ComputableInPolyTime origin H H :=
  ((CanonicalResidual.AutarkyProfile.dedup_poly N).comp (fst V Es)).prod (snd V Es)

theorem start_poly : ComputableInPolyTime start H S :=
  (optionSome H).comp (normalize_poly.comp origin_poly)

theorem fuel_poly : ComputableInPolyTime fuel H U :=
  unary_add' ((length_list N).comp origin_poly.fst') (const (encOut := U) 1)

private theorem encoded_bound {g : ColourGraph} {state : Option ColourGraph} (inside : Within g state) :
    (S state).length ≤ (S (some ((origin g).1,ColourApexFold.PairQuotient.pool (origin g).1))).length := by
  cases state with
  | none => simp [encOption_none,encOption_some]
  | some h =>
    obtain ⟨names,edges⟩ := inside h rfl
    have boundNames := length_encList_sublist N names
    have boundEdges := length_encList_sublist E (edges.trans (pool_sublist names))
    change (V h.1).length ≤ (V (origin g).1).length at boundNames
    change (Es h.2).length ≤ (Es (ColourApexFold.PairQuotient.pool (origin g).1)).length at boundEdges
    simp only [encOption_some,List.length_cons,length_encPair]
    omega

private theorem budget_poly : ComputableInPolyTime
    (fun g : ColourGraph => some ((origin g).1,ColourApexFold.PairQuotient.pool (origin g).1)) H S :=
  (optionSome H).comp (origin_poly.fst'.prod (pool_poly.comp origin_poly.fst'))

theorem run_poly : ComputableInPolyTime run H S := by
  have tick : ComputableInPolyTime (fun p : ColourGraph × Option ColourGraph => advance p.2) (encPair H S) S :=
    advance_poly.comp (snd H S)
  have repeated := iterateWith (step := fun (_ : ColourGraph) st => advance st) (id' (encIn := H))
    fuel_poly start_poly tick budget_poly.polyBounded_length (fun g i _ => encoded_bound (rounds_within g i))
  exact repeated.of_enc_eq (fun _ => rfl)

theorem cache_step_poly : ComputableInPolyTime cacheStep T T := by
  let next := advance_poly.comp (snd B S)
  let left := fst T S
  let right := snd T S
  have active := ((beq right left.snd').prod right).comp ((id' (encIn := T)).prod next)
  exact (fst B S).ite (id' (encIn := T)) active

theorem run_cached_poly : ComputableInPolyTime runCached H S := by
  let initial := (const (encOut := B) false).prod start_poly
  let bound := (const (encOut := B) true).prod budget_poly
  have tick : ComputableInPolyTime (fun p : ColourGraph × (Bool × Option ColourGraph) => cacheStep p.2)
      (encPair H T) T := cache_step_poly.comp (snd H T)
  have limited (g : ColourGraph) (n : Nat) : (T (cachedRounds g n)).length ≤
      (T (true,some ((origin g).1,ColourApexFold.PairQuotient.pool (origin g).1))).length := by
    rw [length_encPair,length_encPair,(cached_rounds_spec g n).1]
    have part := encoded_bound (rounds_within g n)
    simp only [encBool_apply,List.length_singleton]
    omega
  have repeated := iterateWith (step := fun (_ : ColourGraph) s => cacheStep s) (id' (encIn := H))
    fuel_poly initial tick bound.polyBounded_length (fun g n _ => limited g n)
  exact (snd B S).comp repeated

theorem solve_core_poly (cap : Nat) : ComputableInPolyTime (solveCore cap) H O :=
  optionElimWithInput (body := fun (_ : ColourGraph) g => Joint.solveGraph cap g)
    run_cached_poly (const (encOut := O) (some false)) ((Joint.solve_graph_poly cap).comp (snd H H))

theorem solve_graph_poly (cap : Nat) : ComputableInPolyTime (solveGraph cap) H O :=
  (optionElimWithInput (body := fun (_ : ColourGraph) t => some t) (solve_core_poly cap)
    (EdgeClosure.solve_graph_poly cap) ((optionSome B).comp (snd H B))).of_enc_eq
    (fun g => by unfold solveGraph; cases solveCore cap g <;> rfl)

theorem solve_cnf_poly (cap : Nat) : ComputableInPolyTime (solveCNF cap) C O :=
  (optionElimWithInput (body := fun (_ : CNF Nat) g => solveGraph cap g)
    (read_colour_graph_poly.comp parity_source_poly)
    (const (encOut := O) none) ((solve_graph_poly cap).comp (snd C H))).of_enc_eq
    (fun f => by unfold solveCNF; simp only [Function.comp_apply]; cases readColourGraph (paritySource f) <;> rfl)

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation
