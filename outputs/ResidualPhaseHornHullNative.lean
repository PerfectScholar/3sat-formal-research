import ResidualPhaseHornHull

namespace CanonicalResidual.ProjectionWidth.HornHull

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Unate (Phases)
open PhaseJoin.Cofactor.HornBlock.Orientation (decideHorn_poly)

private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev F := Unate.encPhases
private abbrev Q := encPair C R
private abbrev O := encOption encBool
private abbrev S := encList O

set_option maxHeartbeats 1000000
attribute [local irreducible] TwoSAT.solve HornSAT.solve CNF.unitPropagate

theorem hull_poly : ComputableInPolyTime hull F C :=
  (filter Unate.consistent_poly).comp (Unate.emit_poly.comp Implicate.pair_poly)

theorem pins_poly : ComputableInPolyTime pins F C := by
  have ok : ComputableInPolyTime worthy R encBool :=
    bool_and' (unary_lt' (const 3) (length_list L)) Unate.consistent_poly
  exact (filter ok).comp ((map (AutarkyProfile.dedup_poly L)).comp CrossingProjection.resolve_poly)

private theorem flip_poly : ComputableInPolyTime Unate.flip L L :=
  (fst encNat encBool).prod (bool_not.comp (snd encNat encBool))

private theorem surviving_poly :
    ComputableInPolyTime (fun p : Clause Nat × Clause Nat => surviving p.1 p.2)
      (encPair R R) encBool := by
  let P := encPair R R
  exact bool_not.comp
    (anyWithInput (test := fun (p : Clause Nat × Clause Nat) l => p.1.contains (Unate.flip l))
      (snd R R) (contains (fst P L).fst' (flip_poly.comp (snd P L))))

private theorem erasePins_poly :
    ComputableInPolyTime (fun p : Clause Nat × Clause Nat => erasePins p.1 p.2)
      (encPair R R) R :=
  filterWithInput (snd R R) (bool_not.comp (contains (fst (encPair R R) L).fst' (snd (encPair R R) L)))

theorem restrict_poly : ComputableInPolyTime (fun p : CNF Nat × Clause Nat => restrict p.1 p.2) Q C := by
  let args := ((fst Q R).snd').prod (snd Q R)
  have kept := filterWithInput (test := fun (p : CNF Nat × Clause Nat) c => surviving p.2 c)
    (fst C R) (surviving_poly.comp args)
  exact mapWithInput (f := fun (p : CNF Nat × Clause Nat) c => erasePins p.2 c) kept (erasePins_poly.comp args)

private theorem isBinary_poly : ComputableInPolyTime isBinary R encBool :=
  unary_le' (length_list L) (const 2)

private theorem binaryPart_poly : ComputableInPolyTime binaryPart C C := filter isBinary_poly

theorem absorb_poly : ComputableInPolyTime absorb C C := by
  let E := encPair C C
  let r := snd E R
  let parent := (fst E R).snd'
  have row := cons' r (const ([] : CNF Nat))
  have implied := JointPivot.implies_poly.comp (parent.prod row)
  have step := filterWithInput (test := fun (p : CNF Nat × CNF Nat) r =>
      isBinary r || !JointPivot.implies (p.2,[r]))
    (fst C C) (bool_or' (isBinary_poly.comp r) (bool_not.comp implied))
  exact step.comp (id'.prod binaryPart_poly)

theorem query_poly : ComputableInPolyTime (fun p : CNF Nat × Clause Nat => query p.1 p.2) Q O := by
  have gate := TwoSAT.computableInPolyTime_solve.comp binaryPart_poly
  have decide := gate.ite (decideHorn_poly.comp absorb_poly) (const (some false))
  exact decide.comp (Probe.unit_poly.comp restrict_poly)

private theorem results_poly :
    ComputableInPolyTime (fun p : Phases × CNF Nat => results p.1 p.2) (encPair F C) S :=
  mapWithInput (f := fun (p : Phases × CNF Nat) r => query p.2 r)
    (pins_poly.comp (fst F C)) (query_poly.comp (((fst (encPair F C) R).snd').prod (snd (encPair F C) R)))

private theorem verdict_poly : ComputableInPolyTime verdict S O := by
  have positive := contains (id' (encIn := S)) (const (some true))
  have allNegative := allWithInput (test := fun (_ : List (Option Bool)) b => b == some false)
    id' (beq (snd S O) (const (some false)))
  exact positive.ite (const (some false)) (allNegative.ite (const (some true)) (const none))

theorem recognize_poly : ComputableInPolyTime recognize F O := by
  have one := computableInPolyTime_all_length_le 2
  have gate := bool_and' (one.comp (fst C C)) (one.comp (snd C C))
  exact gate.ite (verdict_poly.comp (results_poly.comp (id'.prod hull_poly))) (const none)

theorem synthesize_poly : ComputableInPolyTime synthesize F (encOption C) :=
  (beq recognize_poly (const (some true))).ite ((optionSome C).comp hull_poly) (const none)

end CanonicalResidual.ProjectionWidth.HornHull
