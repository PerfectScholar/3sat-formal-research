import ResidualColourPaletteBoundaryGateWitnessBinaryFeedback

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay.PrivateBlockers.Joint.Refutation.Synchronized.Pinned.ConditionalBinary.Feedback

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open GuardImplicationTable (Oracle encOracle)
open CanonicalResidual.BinaryTorsoPath.Mixed (orElse_poly)

set_option maxRecDepth 7800
set_option maxHeartbeats 2550000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev E := encPair L L
private abbrev K := encList E
private abbrev O := encOracle
private abbrev H := encPair L O
private abbrev T := encList H
private abbrev G := encPair C O
private abbrev I := encPair G C
private abbrev Q := encPair I L
private abbrev S := encPair K B
private abbrev Result := encOption B

private theorem negate_poly : ComputableInPolyTime Std.Sat.Literal.negate L L :=
  (fst N B).prod (bool_not.comp (snd N B))

theorem catalogue_poly : ComputableInPolyTime catalogue C K := by
  let env := encPair R L
  let l := snd env L
  let next := (fst env L).snd'.prod l
  have row : ComputableInPolyTime (fun p : Clause Nat × Literal Nat => p.1.map (fun t => (p.2,t))) env K :=
    mapWithInput (f := fun (p : Clause Nat × Literal Nat) t => (p.2,t))
      (fst R L) next
  exact (flatMapWithInput (f := fun (ls : Clause Nat) x => ls.map (fun t => (x,t))) id' row).comp
    GuardImplicationTable.vertices_poly

theorem learnedRow_poly : ComputableInPolyTime learnedRow E R :=
  cons' (negate_poly.comp (fst L L)) (cons' (snd L L) (const ([] : Clause Nat)))

theorem learned_poly : ComputableInPolyTime learned (encPair C K) C := by
  let env := encPair C K
  let known := contains (fst env E).snd' (snd env E)
  let keep := filterWithInput (test := fun (p : CNF Nat × Pending) e => !p.2.contains e)
    (catalogue_poly.comp (fst C K)) (bool_not.comp known)
  exact (map learnedRow_poly).comp keep

theorem background_poly : ComputableInPolyTime background (encPair C K) C :=
  listAppend' (thinPart_poly.comp (fst C K)) learned_poly

theorem input_poly : ComputableInPolyTime input (encPair C K) I := by
  let compute := background_poly.prod (fst C K)
  let b := fst C C
  exact ((b.prod (GuardImplicationTable.build_poly.comp b)).prod (snd C C)).comp compute

theorem terminalTable_poly : ComputableInPolyTime terminalTable Q O :=
  overlay_poly.comp (id'.prod finalRows_poly)

theorem tables_poly : ComputableInPolyTime tables I T :=
  mapWithInput (f := fun (p : Input) x => (x,terminalTable (p,x)))
    (GuardImplicationTable.vertices_poly.comp (snd G C)) ((snd I L).prod terminalTable_poly)

theorem certified_poly : ComputableInPolyTime certified (encPair T E) B := by
  let env := encPair T E
  let row := snd env H
  let edge := (fst env H).snd'
  let same := beq row.fst' edge.fst'
  let t := edge.snd'
  let check := GuardImplicationTable.precedes_poly.comp (row.snd'.prod ((negate_poly.comp t).prod t))
  have accept : ComputableInPolyTime (fun p : (Tables × Edge) × (Literal Nat × Oracle) =>
      (p.2.1 == p.1.2.1) && GuardImplicationTable.precedes p.2.2
        (Std.Sat.Literal.negate p.1.2.2) p.1.2.2) (encPair env H) B :=
    bool_and' same check
  exact anyWithInput (test := fun (p : Tables × Edge) r =>
    (r.1 == p.2.1) && GuardImplicationTable.precedes r.2 (Std.Sat.Literal.negate p.2.2) p.2.2)
    (fst T E) accept

theorem step_poly : ComputableInPolyTime (fun p : CNF Nat × Pending => step p.1 p.2)
    (encPair C K) K := by
  let env := encPair T K
  let arg := (fst env E).fst'.prod (snd env E)
  let test := bool_not.comp (certified_poly.comp arg)
  let checked := filterWithInput (test := fun (p : Tables × Pending) e => !certified (p.1,e))
    (snd T K) test
  exact checked.comp ((tables_poly.comp input_poly).prod (snd C K))

theorem advance_poly : ComputableInPolyTime (fun q : CNF Nat × State => advance q.1 q.2)
    (encPair C S) S := by
  let old := snd C S
  let pending := old.fst'
  let next := step_poly.comp ((fst C S).prod pending)
  let pair := fst K K
  let newState := pair.prod (beq pair (snd K K))
  exact old.snd'.ite old (newState.comp (next.prod pending))

theorem fastClose_poly : ComputableInPolyTime fastClose C K := by
  let init := catalogue_poly.prod (const (encOut := B) false)
  let fuel := (length_list E).comp catalogue_poly
  have budget := ((PolyBounded.const 4).mul catalogue_poly.polyBounded_length).add (PolyBounded.const 3)
  have size (f : CNF Nat) (i : Nat) (_ : i ≤ (catalogue f).length) :
      (S ((advance f)^[i] (catalogue f,false))).length ≤ 4*(K (catalogue f)).length+3 := by
    let state := (advance f)^[i] (catalogue f,false)
    have small := length_encList_sublist E (iterate_sublist f (catalogue f) i)
    rw [← (advance_exact f (catalogue f) i).1] at small
    change (K state.1).length ≤ (K (catalogue f)).length at small
    change (S state).length ≤ _
    have bit : (B state.2).length = 1 := by cases state.2 <;> rfl
    rw [length_encPair,bit]
    omega
  have loop := iterateWith (step := advance) (id' (encIn := C)) fuel init advance_poly budget size
  exact (fst K B).comp loop

theorem snapshot_poly : ComputableInPolyTime snapshot C C :=
  background_poly.comp (id'.prod fastClose_poly)

theorem solve_poly : ComputableInPolyTime solve C Result := by
  let state := ((fst C C).prod (GuardImplicationTable.build_poly.comp (fst C C))).prod (snd C C)
  let decide := (fst G C).snd'.fst'.ite (const (some false)) solveInput_poly
  exact decide.comp (state.comp (snapshot_poly.prod id'))

theorem run_poly : ComputableInPolyTime run C Result :=
  orElse_poly ConditionalBinary.run_poly solve_poly

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay.PrivateBlockers.Joint.Refutation.Synchronized.Pinned.ConditionalBinary.Feedback
