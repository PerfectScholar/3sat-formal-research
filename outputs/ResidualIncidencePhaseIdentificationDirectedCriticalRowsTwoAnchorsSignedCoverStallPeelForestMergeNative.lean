import ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsSignedCoverStallPeelForestMergeEntry
import ResidualIncidencePhaseIdentificationDirectedCriticalRowsTwoAnchorsSignedCoverStallPeelForestNative

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.SharedForest.PhaseMerge

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest (Edge)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination (narrow narrow_poly)

set_option maxRecDepth 19500
set_option maxHeartbeats 2200000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev Ns := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev P := encPair L L
private abbrev OptP := encOption P
private abbrev T := encPair R OptP
private abbrev Ts := encList T
private abbrev H := encPair N B
private abbrev C := encPair N H
private abbrev D := encList C
private abbrev Shift := encPair (encPair N N) B
private abbrev Merge := encPair D Shift
private abbrev InStep := encPair D (encPair E B)

theorem merge_length (t : Table) (target source : Nat) (offset : Bool) (le : target ≤ source) :
    (D (merge t target source offset)).length ≤ (D t).length := by
  unfold merge
  apply length_encList_map_le C C
  intro cell _
  by_cases moves : cell.2.1 = source
  · have hle : target ≤ cell.2.1 := by rwa [moves]
    have hw := length_encNat_mono hle
    simp only [shift,ite_eq_left moves,C,H,N,length_encPair,encBool_apply,List.length_singleton]
    omega
  · rw [shift,ite_eq_right moves]

theorem step_length (t : Table) (e : Edge) (want : Bool) :
    (D (step t e want)).length ≤ (D t).length := by
  dsimp only [step]
  split
  · exact le_rfl
  · split
    · exact merge_length _ _ _ _ (by assumption)
    · exact merge_length _ _ _ _ (Nat.le_of_lt (Nat.lt_of_not_ge (by assumption)))

theorem read_poly :
    ComputableInPolyTime (fun p : Table × Nat => read p.1 p.2) (encPair D N) H := by
  let env := encPair D N
  let query := (fst env C).snd'
  let cell := snd env C
  let found := findSome_poly (offer := fun (p : Table × Nat) c => if p.2 == c.1 then some c.2 else none)
    (fst D N) ((beq query cell.fst').ite ((optionSome H).comp cell.snd') (const none))
  let fallback := (snd D N).prod (const (encOut := B) false)
  exact (optionGetDWithInput found fallback).of_enc_eq (fun p => by
    simp only [read,List.lookup_eq_findSome?])

private theorem initial_poly : ComputableInPolyTime initial Ns D :=
  map (id'.prod (id'.prod (const (encOut := B) false)))

private theorem endpoint_names_poly : ComputableInPolyTime endpointNames Es Ns := by
  let e := snd Es E
  let endpoints := cons' e.fst' (cons' e.snd' (const (encOut := Ns) []))
  exact flatMapWithInput (f := fun (_ : List Edge) d => ends d) id' endpoints

private theorem shift_poly :
    ComputableInPolyTime (fun p : ((Nat × Nat) × Bool) × Phase => shift p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair Shift H) H := by
  let cfg := fst Shift H
  let cur := snd Shift H
  let adjust := cfg.fst'.fst'.prod (bool_xor.comp (cur.snd'.prod cfg.snd'))
  exact ite_decide (decide_eq' cur.fst' cfg.fst'.snd') adjust cur

attribute [local irreducible] shift in
private theorem merge_poly :
    ComputableInPolyTime (fun p : Table × ((Nat × Nat) × Bool) => merge p.1 p.2.1.1 p.2.1.2 p.2.2)
      Merge D := by
  let p := fst Merge C
  let cell := snd Merge C
  let changeCell := cell.fst'.prod (shift_poly.comp (p.snd'.prod cell.snd'))
  exact mapWithInput (f := fun (p : Table × ((Nat × Nat) × Bool)) c =>
    (c.1,shift p.2.1.1 p.2.1.2 p.2.2 c.2)) (fst D Shift) changeCell

private theorem delta_poly :
    ComputableInPolyTime (fun p : (Phase × Phase) × Bool => delta p.1.1 p.1.2 p.2)
      (encPair (encPair H H) B) B := by
  let p := fst (encPair H H) B
  let pair := bool_xor.comp (p.fst'.snd'.prod p.snd'.snd')
  exact bool_xor.comp (pair.prod (snd (encPair H H) B))

attribute [local irreducible] read merge delta in
theorem step_poly :
    ComputableInPolyTime (fun p : Table × (Edge × Bool) => step p.1 p.2.1 p.2.2) InStep D := by
  let state := fst D (encPair E B)
  let payload := snd D (encPair E B)
  let u := read_poly.comp (state.prod payload.fst'.fst')
  let v := read_poly.comp (state.prod payload.fst'.snd')
  let forth := merge_poly.comp (state.prod ((u.fst'.prod v.fst').prod
    (delta_poly.comp ((u.prod v).prod payload.snd'))))
  let back := merge_poly.comp (state.prod ((v.fst'.prod u.fst').prod
    (delta_poly.comp ((v.prod u).prod payload.snd'))))
  exact ite_decide (decide_eq' u.fst' v.fst') state (ite_decide (binary_le' u.fst' v.fst') forth back)

private theorem parity_poly : ComputableInPolyTime parity P B :=
  bool_not.comp (bool_xor.comp ((fst L L).snd'.prod (snd L L).snd'))

attribute [local irreducible] findPair parity in
private theorem labels_poly :
    ComputableInPolyTime (fun p : List Entry × Edge => labels p.1 p.2) (encPair Ts E) B := by
  let run := optionElimWithInput (body := fun (_ : List Entry × Edge) p => parity p)
    SharedForest.find_pair_poly (const (encOut := B) false) (parity_poly.comp (snd (encPair Ts E) P))
  exact run.of_enc_eq (fun p => by
    rw [labels]
    cases findPair p.1 p.2 <;> rfl)

attribute [local irreducible] edges labels step in
theorem table_poly : ComputableInPolyTime table Ts D := by
  let par := fst Ts Es
  let supports := snd Ts Es
  have backwards : ComputableInPolyTime (List.reverse : List Edge → List Edge) Es Es := by fun_prop
  let start := initial_poly.comp (endpoint_names_poly.comp supports)
  let base := fst (encPair Ts D) E
  let next := snd (encPair Ts D) E
  let work := step_poly.comp (base.snd'.prod (next.prod (labels_poly.comp (base.fst'.prod next))))
  let folded := foldlWith_of_bounded_growth (step := fun (rs : List Entry) t e => step t e (labels rs e))
    par (backwards.comp supports) start work (.const 0) (fun rs t e _ => by
      simpa only [Nat.add_zero] using step_length t e (labels rs.1 e))
  exact (folded.comp (id'.prod SharedForest.edges_poly)).of_enc_eq (fun r => by
    rw [table,compile,List.foldr_eq_foldl_reverse]
    rfl)

attribute [local irreducible] read parity in
private theorem fits_poly :
    ComputableInPolyTime (fun p : Table × Pair => fits p.1 p.2) (encPair D P) B := by
  let tableIn := fst D P
  let p := snd D P
  let u := read_poly.comp (tableIn.prod p.fst'.fst')
  let v := read_poly.comp (tableIn.prod p.snd'.fst')
  let correct := beq (bool_xor.comp (u.snd'.prod v.snd')) (parity_poly.comp p)
  exact ite_decide (decide_eq' u.fst' v.fst') correct (const true)

attribute [local irreducible] fits in
private theorem accepts_poly :
    ComputableInPolyTime (fun p : Table × Option Pair => accepts p.1 p.2) (encPair D OptP) B :=
  optionElimWithInput (body := fun (p : Table × Option Pair) k => fits p.1 k)
    (snd D OptP) (const (encOut := B) false)
    (fits_poly.comp ((fst (encPair D OptP) P).fst'.prod (snd (encPair D OptP) P)))

attribute [local irreducible] accepts in
theorem flags_poly :
    ComputableInPolyTime (fun p : List Entry × Table => flags p.1 p.2) (encPair Ts D) F := by
  let query := encPair Ts D
  let t := (fst query T).snd'
  let code := (snd query T).snd'
  let test (p : List Entry × Table) (r : Entry) := !accepts p.2 r.2
  have check : ComputableInPolyTime (fun p : (List Entry × Table) × Entry => test p.1 p.2)
      (encPair query T) B := bool_not.comp (accepts_poly.comp (t.prod code))
  let keep := filterWithInput (test := test) (fst Ts D) check
  exact (map (fst R OptP)).comp keep

attribute [local irreducible] imprint table flags in
theorem fastBad_poly : ComputableInPolyTime fastBad F F :=
  (flags_poly.comp (id'.prod table_poly)).comp imprint_poly

attribute [local irreducible] fastBad qualified in
theorem areas_poly : ComputableInPolyTime areas F (encList Ns) := by
  let names := (CNF.computableInPolyTime_distinctVars N).comp (fst F F)
  let all := flatMapWithInput (f := fun (p : Rows × Rows) v => qualified p.1 p.2 v)
    names SharedForest.qualified_poly
  exact all.comp (id'.prod fastBad_poly)

attribute [local irreducible] areas in
theorem prepare_poly : ComputableInPolyTime prepare F F :=
  TwoTerminal.outsideRows_poly.comp (id'.prod ((flatten N).comp areas_poly))

attribute [local irreducible] prepare SignedCover.solve narrow in
theorem solve_poly : ComputableInPolyTime solve F (encOption B) := by
  let first := SignedCover.solve_poly.comp prepare_poly
  let more := optionElimWithInput (body := fun (_ : Rows) b => some b)
    first SignedCover.solve_poly ((optionSome B).comp (snd F B))
  exact (narrow_poly.ite more SignedCover.solve_poly).of_enc_eq (fun f => by
    unfold solve
    cases narrow f
    · rfl
    · cases h : SignedCover.solve (prepare f) <;> simp [h])

#print axioms merge_length
#print axioms step_length
#print axioms read_poly
#print axioms step_poly
#print axioms table_poly
#print axioms flags_poly
#print axioms fastBad_poly
#print axioms prepare_poly
#print axioms solve_poly

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.SharedForest.PhaseMerge
