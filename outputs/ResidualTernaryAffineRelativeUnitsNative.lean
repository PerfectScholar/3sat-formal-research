import ResidualTernaryAffineRelativeUnits

/-! Native bit-time certification for one batch of affine-relative unit extraction. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits

open Cslib.Logic.PL Cslib.Complexity Cslib.BitString Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin.AffineRows (encEqn encSystem)
local notation "litPin" => PhaseJoin.AffineClauseLearning.pin

private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev C := BatchBinary.encRow
private abbrev F := encCNF
private abbrev E := encSystem

private theorem live_poly : ComputableInPolyTime
    (fun p : Equations × Literal Nat => live p.1 p.2) (encPair E L) B :=
  XORSAT.computableInPolyTime_solve.comp (cons' ((PhaseJoin.AffineClauseLearning.pin_poly).comp (snd E L)) (fst E L))

private theorem flip_poly : ComputableInPolyTime (fun l : Literal Nat => (l.1,!l.2)) L L := by
  exact (fst encNat B).prod (bool_not.comp (snd encNat B))

private theorem excludes_poly : ComputableInPolyTime
    (fun p : (Equations × Literal Nat) × Literal Nat => excludes p.1.1 p.1.2 p.2)
    (encPair (encPair E L) L) B :=
  bool_not.comp (XORSAT.computableInPolyTime_solve.comp
    (cons' ((PhaseJoin.AffineClauseLearning.pin_poly).comp (snd (encPair E L) L))
      (cons' ((PhaseJoin.AffineClauseLearning.pin_poly).comp (flip_poly.comp (fst (encPair E L) L).snd'))
        (fst (encPair E L) L).fst')))

set_option maxHeartbeats 1200000 in
theorem summarize_poly : ComputableInPolyTime
    (fun p : Equations × Clause Nat => summarize p.1 p.2) (encPair E C) E := by
  let input := encPair E C
  let data := fst input L
  let lit := snd input L
  let pick := findWithInput (test := fun (p : Equations × Clause Nat) l => live p.1 l) (snd E C)
    (live_poly.comp (data.fst'.prod lit))
  let checkData := fst (encPair input L) L
  let shaped := (checkData.fst'.fst'.prod checkData.snd').prod (snd (encPair input L) L)
  let check := allWithInput (test := fun (p : (Equations × Clause Nat) × Literal Nat) m =>
    excludes p.1.1 p.2 m) data.snd' (excludes_poly.comp shaped)
  let keep := cons' ((PhaseJoin.AffineClauseLearning.pin_poly).comp lit) (const (encOut := E) ([] : Equations))
  have result := optionElimWithInput (body := fun (p : Equations × Clause Nat) l =>
    if p.2.all (excludes p.1 l) then [litPin l] else []) pick
    (const (encOut := E) ([impossible] : Equations)) (check.ite keep (const []))
  apply result.of_enc_eq
  rintro ⟨g,r⟩
  cases found : r.find? (live g) <;> simp [summarize,found]

set_option maxHeartbeats 900000 in
theorem units_poly : ComputableInPolyTime
    (fun p : Equations × Form => units p.1 p.2) (encPair E F) E := by
  let input := encPair E F
  exact flatMapWithInput (f := fun (p : Equations × Form) r => summarize p.1 r) (snd E F)
    (summarize_poly.comp ((fst input C).fst'.prod (snd input C)))

theorem merged_poly : ComputableInPolyTime
    (fun p : Equations × Form => merged p.2 p.1) (encPair E F) B :=
  bool_not.comp (XORSAT.computableInPolyTime_solve.comp (listAppend' units_poly (fst E F)))

private abbrev W := encList B

private theorem wordParity_poly : ComputableInPolyTime wordParity W B := by
  unfold wordParity
  simp only [List.foldr_eq_foldl]
  apply foldl_of_bounded_growth (encA := B) (encL := W) (encB := B) (id' (encIn := W)) (const false)
    (show ComputableInPolyTime (fun p : Bool × Bool => p.1 ^^ p.2) (encPair B B) B from by fun_prop) (growth := 0)
  intro state word
  cases state <;> cases word <;> decide

set_option maxHeartbeats 1200000 in
theorem inspectMerged_poly :
    ComputableInPolyTime (fun p : Context × Eqn => inspectMerged p.1 p.2)
      (encPair (encPair E F) encEqn) B := by
  let Q := encPair E F
  let input := encPair Q encEqn
  let names := encAffineEquation_vars_polyTime encNat (snd Q encEqn)
  let bits := ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.choices_poly.comp ((length_list encNat).comp names)
  let ctx := fst input W
  let w := snd input W
  let rhs := encAffineEquation_rhs_polyTime encNat ctx.snd'
  let g := listAppend' (pins_poly.comp ((names.comp ctx).prod w)) ctx.fst'.fst'
  let hit := merged_poly.comp (g.prod ctx.fst'.snd')
  exact allWithInput (test := fun (p : Context × Eqn) w =>
    wordParity w == p.2.rhs || merged p.1.2 (pins p.2.vars w ++ p.1.1))
    bits (bool_or' (beq (wordParity_poly.comp w) rhs) hit)

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits
