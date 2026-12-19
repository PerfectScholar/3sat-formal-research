import ResidualJointParityTriplePeel

namespace CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents.TriplePeel

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin.AffineRows (Eqn encEqn)
open AffineAbsorption (State)
open AffineScopedShortening (labels)
open LeafPeel (names retire)
open TripleProfile (Ports)
open TwoTerminal (outsideRows_poly)
open TwoTerminal.SignedIncidence.Components (discover_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev G := XORSAT.encoding
private abbrev E := encEqn
private abbrev M := encPair G C
private abbrev N := encNat
private abbrev V := encList N
private abbrev Vs := encList V
private abbrev B := encBool
private abbrev O := encOption B
private abbrev F := encPair N N
private abbrev S := encPair N F
private abbrev Ss := encList S
private abbrev X := encPair M S
private abbrev Q := encPair X V
private abbrev P := encPair V M
private abbrev J := encOption P

set_option maxHeartbeats 1800000

private theorem scaffold_poly : ComputableInPolyTime scaffold M C := by
  let vars := encAffineEquation_vars_polyTime N (id' (encIn := E))
  have positive : ComputableInPolyTime (fun v : Nat => (v,true)) N L :=
    id'.prod (const (encOut := B) true)
  have row : ComputableInPolyTime rowSupport E R := (map positive).comp vars
  exact listAppend' (snd G C) ((map row).comp (fst G C))

theorem names_poly : ComputableInPolyTime names M V :=
  (CNF.computableInPolyTime_distinctVars N).comp scaffold_poly

private theorem labels_poly : ComputableInPolyTime labels S V := by
  let rest := snd N F
  exact cons' (fst N F) (cons' rest.fst' (cons' rest.snd' (const (encOut := V) [])))

theorem cut_poly :
    ComputableInPolyTime (fun q : State × Ports => cut q.1 q.2) X (encPair C V) := by
  let p := (fst X N).snd'
  let v := snd X N
  let excluded := contains (labels_poly.comp p) v
  have hidden := filterWithInput (test := fun (q : State × Ports) v => !(labels q.2).contains v)
    (names_poly.comp (fst M S)) (bool_not.comp excluded)
  exact (scaffold_poly.comp (fst M S)).prod hidden

private theorem joins_poly :
    ComputableInPolyTime (fun q : (State × Ports) × Scope => joins q.1.1 q.1.2 q.2) Q B := by
  let p := (fst X V).snd'
  let ns := snd X V
  let selected := local_state_poly.comp ((fst X V).fst'.prod ns)
  let reads := (CNF.computableInPolyTime_vars N).comp (scaffold_poly.comp selected)
  have check : ComputableInPolyTime (fun q : ((State × Ports) × Scope) × Nat =>
    ((scaffold (localState q.1.1.1 q.1.2)).vars).contains q.2) (encPair Q N) B :=
    contains (reads.comp (fst Q N)) (snd Q N)
  exact allWithInput (test := fun (q : (State × Ports) × Scope) v =>
    ((scaffold (localState q.1.1 q.2)).vars).contains v) (labels_poly.comp p) check

theorem sides_poly : ComputableInPolyTime (fun q : State × Ports => sides q.1 q.2) X Vs := by
  have branches : ComputableInPolyTime
      (fun q : State × Ports => (TwoTerminal.SignedIncidence.Components.discover (cut q.1 q.2)).filter
        (joins q.1 q.2)) X Vs :=
    filterWithInput (test := fun (q : State × Ports) ns => joins q.1 q.2 ns)
      (discover_poly.comp cut_poly) joins_poly
  have compare := unary_le' ((length_list N).comp (fst Q V).snd') ((length_list N).comp (snd Q V))
  exact mergeSortWithInput (r := fun (_ : State × Ports) (a b : Scope) => a.length ≤ b.length)
    branches compare (fun _ _ _ _ => Nat.le_trans) (fun _ a b => Nat.le_total a.length b.length)

theorem candidates_poly : ComputableInPolyTime candidates V Ss := by
  let A := encPair V N
  let u := fst A F
  let pair := snd A F
  have suffix := filterWithInput (test := fun (q : Scope × Nat) p => decide (q.2 < p.1))
    (PairPeel.CutReports.ordered_pairs_poly.comp (fst V N)) (binary_lt' u.snd' pair.fst')
  let add := u.snd'.prod pair
  have row := mapWithInput (f := fun (q : Scope × Nat) p => (q.2,p)) suffix add
  exact flatMapWithInput (f := fun (vs : Scope) a =>
    ((PairPeel.CutReports.orderedPairs vs).filter fun p => decide (a < p.1)).map (a,·)) id' row

private theorem offer_poly (k : Nat) :
    ComputableInPolyTime (fun q : (State × Ports) × Scope => offer k q.1.1 q.1.2 q.2) Q J := by
  let old := fst X V
  let ns := snd X V
  let region := local_state_poly.comp (old.fst'.prod ns)
  let summary := (TripleProfile.summarize_poly k).comp (region.prod old.snd')
  exact optionMapWithInput (f := fun (q : (State × Ports) × Scope) s => (q.2,s))
    summary (((fst Q M).snd').prod (snd Q M))

attribute [local irreducible] offer sides in
private theorem around_poly (k : Nat) : ComputableInPolyTime (fun q : State × Ports => around k q.1 q.2) X J := by
  let keys := encPair X Vs
  let choices := snd X Vs
  have check : ComputableInPolyTime (fun q : ((State × Ports) × List Scope) × Scope =>
      offer k q.1.1.1 q.1.1.2 q.2) (encPair keys V) J :=
    (offer_poly k).comp ((fst keys V).fst'.prod (snd keys V))
  have scan : ComputableInPolyTime (fun q : (State × Ports) × List Scope => q.2.findSome? (offer k q.1.1 q.1.2))
      keys J := findSome_poly (offer := fun (q : (State × Ports) × List Scope) ns => offer k q.1.1 q.1.2 ns) choices check
  let enough := unary_le' (const (encOut := encUnary) 2) ((length_list V).comp choices)
  exact ((enough.ite scan (const (encOut := J) none)).comp ((id' (encIn := X)).prod sides_poly)).of_enc_eq
    (fun q => by by_cases h : 2 ≤ (sides q.1 q.2).length <;> simp [around,Function.comp_apply,h])

theorem pick_poly (k : Nat) : ComputableInPolyTime (pick k) M J :=
  findSome_poly (offer := around k) (candidates_poly.comp names_poly) (around_poly k)

theorem retire_poly :
    ComputableInPolyTime (fun p : State × Scope => retire p.1 p.2) (encPair M V) M := by
  let D := encPair M V
  let state := fst M V
  let row := snd D E
  let context := fst (encPair D E) N
  let vars := encAffineEquation_vars_polyTime N row
  have touches : ComputableInPolyTime (fun p : (State × Scope) × Eqn => p.2.vars.any p.1.2.contains)
      (encPair D E) B := anyWithInput (test := fun (p : (State × Scope) × Eqn) v => p.1.2.contains v)
    vars (contains context.fst'.snd' (snd (encPair D E) N))
  have avoids : ComputableInPolyTime (fun p : (State × Scope) × Eqn => !(p.2.vars.any p.1.2.contains))
      (encPair D E) B := (bool_not.comp touches).of_enc_eq (fun _ => rfl)
  have aff : ComputableInPolyTime (fun p : State × Scope => p.1.1.filter (fun e => !(e.vars.any p.2.contains)))
      D G := filterWithInput (test := fun (p : State × Scope) e => !(e.vars.any p.2.contains)) state.fst' avoids
  let ordinary := outsideRows_poly.comp (state.snd'.prod (snd M V))
  exact aff.prod ordinary

theorem replace_poly : ComputableInPolyTime (fun q : State × Packet => replace q.1 q.2) (encPair M P) M := by
  let packet := snd M P
  let outside := retire_poly.comp ((fst M P).prod packet.fst')
  let added := packet.snd'
  exact (listAppend' outside.fst' added.fst').prod (listAppend' outside.snd' added.snd')

theorem step_poly (k : Nat) : ComputableInPolyTime (step k) M M := by
  let code := optionElimWithInput (body := replace) (pick_poly k) id' replace_poly
  exact code.of_enc_eq (fun _ => rfl)

theorem attempt_poly (k : Nat) : ComputableInPolyTime (attempt k) M O := by
  let decision := (PairPeel.attempt_poly k).comp replace_poly
  let run := optionElimWithInput (body := fun s p => PairPeel.attempt k (replace s p))
    (pick_poly k) (const (encOut := O) none) decision
  exact (run.comp BatchRepair.expose_poly).of_enc_eq
    (fun s => by cases found : pick k (BatchRepair.expose s) <;> simp [attempt,Function.comp_apply,found])

end CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents.TriplePeel

