import ResidualCyclicWindowRelativeBinarySeparatorRank

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.SeparatorRank

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open TwoTerminal (Names)
open AffineAbsorption (State)
open AffineRelativeBasis (solveRank_poly)
open AffineFrameConsequences (hull_poly)
open BinaryTorsoPath.Mixed (orElse_poly)
open BinaryTorsoPath.Articulation (regions_poly)
open BinaryTorsoPath.Articulation.Contraction (Entry removed packList_poly removed_poly boundaryRows_poly)
open BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents
  (scaffold_poly local_state_poly localState)

attribute [local irreducible] ComputableInPolyTime
set_option maxHeartbeats 1450000
set_option maxRecDepth 14000

private abbrev G := XORSAT.encoding
private abbrev E := AffineRows.encEqn
private abbrev F := encCNF
private abbrev S := encPair G F
private abbrev N := encNat
private abbrev Ns := encList N
private abbrev B := encBool
private abbrev O := encOption B
private abbrev Os := encPair O O
private abbrev D := encPair Ns (encPair B B)
private abbrev Ds := encList D
private abbrev Q := encPair S N
private abbrev P := encPair Q Ds
private abbrev A := BatchBinary.encLit
private abbrev R := BatchBinary.encRow

private theorem pinned_poly (b : Bool) : ComputableInPolyTime (pinned · b) Q S := by
  let s := fst S N
  let lit := (snd S N).prod (const (encOut := B) b)
  let row := cons' lit (const ([] : Clause Nat))
  exact s.fst'.prod (cons' row s.snd')

attribute [local irreducible] pinned AffineRelativeBasis.solveRank in
private theorem profile_poly (cap : Nat) : ComputableInPolyTime (profile cap) Q Os :=
  ((solveRank_poly cap).comp (pinned_poly false)).prod ((solveRank_poly cap).comp (pinned_poly true))

attribute [local irreducible] profile in
theorem selected_poly (cap : Nat) : ComputableInPolyTime (selected cap) Q Ds := by
  let r := fst Q Ns
  let ns := snd Q Ns
  let search := regions_poly.comp ((scaffold_poly.comp (fst S N)).prod (snd S N))
  let block := local_state_poly.comp (r.fst'.prod ns)
  let solve := (profile_poly cap).comp (block.prod r.snd')
  let output := packList_poly.comp (ns.prod solve)
  have pass := flatMapWithInput (f := fun (q : Query) ns =>
      (BinaryTorsoPath.Articulation.Contraction.pack ns (profile cap (localState q.1 ns,q.2))).toList) search output
  exact pass.of_enc_eq (fun q => by rw [selected,List.filterMap_eq_flatMap_toList]; rfl)

theorem restAffine_poly :
    ComputableInPolyTime (fun p : State × Names => restAffine p.1 p.2) (encPair S Ns) G := by
  let req := encPair S Ns
  let e := snd req E
  let labels := encAffineEquation_vars_polyTime N e
  let lookup := contains (fst (encPair req E) N).fst'.snd' (snd (encPair req E) N)
  let touches := anyWithInput (test := fun (p : (State × Names) × Eqn) (v : Nat) => p.1.2.contains v) labels lookup
  exact filterWithInput (test := fun (p : State × Names) (e : Eqn) => !(e.vars.any p.2.contains))
    (fst S Ns).fst' (bool_not.comp touches)

private theorem message_poly : ComputableInPolyTime (fun q : Nat × List Entry => message q.1 q.2)
    (encPair N Ds) F := by
  let values := (snd (encPair N Ds) D).snd'
  let zero := allWithInput (test := fun (_ : Nat × List Entry) e => e.2.1) (snd N Ds) values.fst'
  let one := allWithInput (test := fun (_ : Nat × List Entry) e => e.2.2) (snd N Ds) values.snd'
  exact boundaryRows_poly.comp ((fst N Ds).prod (zero.prod one))

attribute [local irreducible] message restAffine in
theorem replace_poly : ComputableInPolyTime replace P S := by
  let q := fst Q Ds
  let entries := snd Q Ds
  let exclude := removed_poly.comp entries
  let rest := restAffine_poly.comp (q.fst'.prod exclude)
  let untouched := TwoTerminal.outsideRows_poly.comp (q.fst'.snd'.prod exclude)
  let summaryRows := message_poly.comp (q.snd'.prod entries)
  exact rest.prod (listAppend' summaryRows untouched)

attribute [local irreducible] replace selected in
theorem contract_poly (cap : Nat) : ComputableInPolyTime (contract cap) Q S :=
  replace_poly.comp (id'.prod (selected_poly cap))

theorem candidates_poly : ComputableInPolyTime candidates S Ns :=
  (CNF.computableInPolyTime_distinctVars N).comp scaffold_poly

theorem budgetRows_poly : ComputableInPolyTime budgetRows S F := by
  let row (b : Bool) : ComputableInPolyTime (fun p : State × Nat => [(p.2,b)]) Q R :=
    cons' ((snd S N).prod (const b)) (const [])
  let pair := cons' (row false) (cons' (row true) (const []))
  exact cons' (const []) (flatMapWithInput (f := fun (_ : State) v => [[(v,false)],[(v,true)]]) candidates_poly pair)

theorem contract_growth {start cur : State} {v : Nat} (seen : v ∈ candidates start) (cap : Nat) :
    (S (contract cap (cur,v))).length ≤ (S cur).length + (F (budgetRows start)).length := by
  let ps := selected cap (cur,v)
  have aff : (G (restAffine cur (removed ps))).length ≤ (G cur.1).length :=
    length_encList_sublist E List.filter_sublist
  have summaryRows : (F (message v ps)).length ≤ (F (budgetRows start)).length :=
    length_encList_sublist R (message_sublist seen ps)
  have rest : (F (TwoTerminal.outsideRows cur.2 (removed ps))).length ≤ (F cur.2).length :=
    length_encList_sublist R List.filter_sublist
  let xs := message v ps
  let ys := TwoTerminal.outsideRows cur.2 (removed ps)
  have appended : (F (xs ++ ys)).length ≤ (F xs).length + (F ys).length := by
    change (encList R (xs ++ ys)).length ≤ (encList R xs).length + (encList R ys).length
    simp only [length_encList,List.map_append,List.sum_append]
    omega
  change (S (restAffine cur (removed ps),xs ++ ys)).length ≤ _
  rw [length_encPair,length_encPair]
  change 2 * (G (restAffine cur (removed ps))).length + 1 + (F (xs ++ ys)).length ≤
    2 * (G cur.1).length + 1 + (F cur.2).length + (F (budgetRows start)).length
  change (F xs).length ≤ _ at summaryRows
  change (F ys).length ≤ _ at rest
  omega

attribute [local irreducible] contract candidates in
theorem sweep_poly (cap : Nat) : ComputableInPolyTime (sweep cap) S S := by
  have step : ComputableInPolyTime (fun p : (Bool × State) × Nat => contract cap (p.1.2,p.2))
      (encPair (encPair B S) N) S :=
    (contract_poly cap).comp ((fst (encPair B S) N).snd'.prod (snd (encPair B S) N))
  exact foldlWith_of_bounded_growth (step := fun (_ : Bool) cur v => contract cap (cur,v))
    (const false) candidates_poly id' step budgetRows_poly.polyBounded_length
    (fun _ _ _ used => contract_growth used cap)

attribute [local irreducible] sweep ComponentRank.solveParts AffineFrameConsequences.hull in
theorem decideSwept_poly (cap : Nat) : ComputableInPolyTime (decideSwept cap) S O := by
  let work := (id' (encIn := S)).prod (hull_poly.comp (snd G F))
  exact ((ComponentRank.solveParts_poly cap).comp work).comp (sweep_poly cap)

attribute [local irreducible] ComponentRank.decideGiven decideSwept in
theorem decideGiven_poly (cap : Nat) :
    ComputableInPolyTime (fun p : State × XORSAT.System => decideGiven cap p.1 p.2) (encPair S G) O := by
  let state := fst S G
  let facts := snd S G
  have enriched : ComputableInPolyTime (fun p : State × XORSAT.System => ComponentRank.enriched p.1 p.2)
      (encPair S G) S := by
    change ComputableInPolyTime (fun p : State × XORSAT.System => (p.1.1 ++ p.2,p.1.2)) (encPair S G) S
    exact (listAppend' state.fst' facts).prod state.snd'
  exact orElse_poly (ComponentRank.decideGiven_poly cap) ((decideSwept_poly cap).comp enriched)

attribute [local irreducible] decideGiven AffineFrameConsequences.hull in
private theorem readClosed_poly (cap : Nat) : ComputableInPolyTime (readClosed cap) S O :=
  (decideGiven_poly cap).comp (id'.prod (hull_poly.comp (snd G F)))

attribute [local irreducible] readClosed FrameClosure.closedState in
theorem solveMixed_poly (cap : Nat) : ComputableInPolyTime (solveMixed cap) S O :=
  ((computableInPolyTime_all_length_le 2).comp (snd G F)).ite
    ((readClosed_poly cap).comp FrameClosure.closedState_poly) (const none)

#print axioms selected_poly
#print axioms replace_poly
#print axioms sweep_poly
#print axioms solveMixed_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.SeparatorRank
