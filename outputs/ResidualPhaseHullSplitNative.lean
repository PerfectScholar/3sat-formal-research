import ResidualPhaseHullSplitProjection

namespace CanonicalResidual.ProjectionWidth.HullSplit

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Unate (Phases)

private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev C := encCNF
private abbrev V := encList encNat
private abbrev P := encPair V C
private abbrev F := Unate.encPhases
private abbrev O := encOption encBool
private abbrev S := encList O
private abbrev Q := encPair C R
private abbrev A := encPair C encNat

set_option maxHeartbeats 1100000
attribute [local irreducible] TwoSAT.solve CNF.unitPropagate

theorem pieces_poly : ComputableInPolyTime pieces C (encList P) := by
  let zone := snd C V
  have children := zone.prod TwoTerminal.localRows_poly
  exact mapWithInput (f := fun f s => (s,TwoTerminal.localRows f s)) Component.zones_poly children

theorem branch_poly : ComputableInPolyTime (fun p : CNF Nat × Literal Nat => branch p.1 p.2)
    (encPair C L) O := by
  have pins := cons' (snd C L) (const ([] : Clause Nat))
  have pair := (fst C L).prod pins
  have child := HornHull.restrict_poly.comp pair
  have gate := (computableInPolyTime_all_length_le 2).comp child
  have found := (optionSome encBool).comp (TwoSAT.computableInPolyTime_solve.comp child)
  exact gate.ite found (HornHull.query_poly.comp pair)

private theorem joinBits_poly : ComputableInPolyTime
    (fun p : Option Bool × Option Bool => joinBits p.1 p.2) (encPair O O) O := by
  let a := fst O O
  let b := snd O O
  have yes := bool_or' (beq a (const (some true))) (beq b (const (some true)))
  have no := bool_and' (beq a (const (some false))) (beq b (const (some false)))
  exact yes.ite (const (some true)) (no.ite (const (some false)) (const none))

theorem trial_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => trial p.1 p.2) A O := by
  have one (b : Bool) := branch_poly.comp ((fst C encNat).prod ((snd C encNat).prod (const b)))
  exact joinBits_poly.comp ((one false).prod (one true))

private theorem firstDecision_poly : ComputableInPolyTime firstDecision S O := by
  have yes := contains (id' (encIn := S)) (const (some true))
  have no := contains (id' (encIn := S)) (const (some false))
  exact yes.ite (const (some true)) (no.ite (const (some false)) (const none))

theorem classify_poly : ComputableInPolyTime classify P O := by
  have root := HornHull.query_poly.comp ((snd V C).prod (const ([] : Clause Nat)))
  have each := trial_poly.comp ((fst P encNat).snd'.prod (snd P encNat))
  have all := mapWithInput (f := fun (p : Piece) v => trial p.2 v) (fst V C) each
  have next := firstDecision_poly.comp all
  have returnSome := (optionSome encBool).comp (snd P encBool)
  have full := optionElimWithInput (body := fun (_ : Piece) b => some b) root next returnSome
  exact full.of_enc_eq (fun p => by cases h : HornHull.query p.2 [] <;> simp [classify,h])

private theorem meet_poly : ComputableInPolyTime meet S O := by
  have no := contains (id' (encIn := S)) (const (some false))
  have yes := allWithInput (test := fun (_ : List (Option Bool)) z => z == some true) id'
    (beq (snd S O) (const (some true)))
  exact no.ite (const (some false)) (yes.ite (const (some true)) (const none))

theorem solve_poly : ComputableInPolyTime solve C O := by
  have empty := contains (id' (encIn := C)) (const ([] : Clause Nat))
  have parts := (map classify_poly).comp pieces_poly
  exact empty.ite (const (some false)) (meet_poly.comp parts)

theorem query_poly : ComputableInPolyTime (fun p : CNF Nat × Clause Nat => query p.1 p.2) Q O :=
  solve_poly.comp (HornHull.absorb_poly.comp (Probe.unit_poly.comp HornHull.restrict_poly))

attribute [local irreducible] query HornHull.pins HornHull.hull

private theorem results_poly :
    ComputableInPolyTime (fun p : Phases × CNF Nat => results p.1 p.2) (encPair F C) S := by
  let E := encPair F C
  have work : ComputableInPolyTime (fun p : (Phases × CNF Nat) × Clause Nat => query p.1.2 p.2)
      (encPair E R) O := query_poly.comp ((fst E R).snd'.prod (snd E R))
  exact mapWithInput (f := fun (p : Phases × CNF Nat) r => query p.2 r)
    (HornHull.pins_poly.comp (fst F C)) work

private theorem verdict_poly : ComputableInPolyTime HornHull.verdict S O := by
  have hole := contains (id' (encIn := S)) (const (some true))
  have all := allWithInput (test := fun (_ : List (Option Bool)) b => b == some false) id'
    (beq (snd S O) (const (some false)))
  exact hole.ite (const (some false)) (all.ite (const (some true)) (const none))

theorem recognize_poly : ComputableInPolyTime recognize F O := by
  have check := computableInPolyTime_all_length_le 2
  have gate := bool_and' (check.comp (fst C C)) (check.comp (snd C C))
  have run := results_poly.comp (id'.prod HornHull.hull_poly)
  exact gate.ite (verdict_poly.comp run) (const none)

theorem synthesize_poly : ComputableInPolyTime synthesize F (encOption C) :=
  (beq recognize_poly (const (some true))).ite ((optionSome C).comp HornHull.hull_poly) (const none)

theorem tryPivot_poly : ComputableInPolyTime tryPivot A (encOption C) := by
  have run := synthesize_poly.comp ((BoundedPivot.phase_poly false).prod (BoundedPivot.phase_poly true))
  have trim := (AutarkyProfile.dedup_poly R).comp (HornHull.absorb_poly.comp (snd A C))
  have cap := PrimeBasis.cap_poly.comp ((fst A C).prod trim)
  exact optionElimWithInput (body := fun p h => PrimeBasis.cap p ((HornHull.absorb h).dedup)) run (const none) cap

end CanonicalResidual.ProjectionWidth.HullSplit
