import ResidualPairUniversalEraseClosure

namespace CanonicalResidual.PairUniversalErase

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 760000

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev N := encNat
private abbrev B := encBool
private abbrev P := encPair N N
private abbrev X := encPair C P

theorem safe_poly : ComputableInPolyTime safe X B := by
  let p := snd C P
  let distinct := bool_not.comp (beq p.fst' p.snd')
  let covered := JointPhaseCover.covers_poly.comp ((const (encOut := C) []).prod JointPivot.pool_poly)
  exact bool_and' distinct covered

theorem pairs_poly : ComputableInPolyTime pairs C (encList P) := by
  let names := CNF.computableInPolyTime_distinctVars N
  let inner := mapWithInput (f := fun (p : CNF Nat × Nat) v => (p.2,v)) (names.comp (fst C N))
    ((fst (encPair C N) N).snd'.prod (snd (encPair C N) N))
  exact flatMapWithInput (f := fun (f : CNF Nat) u => f.distinctVars.map (u, ·)) names inner

theorem pick_poly : ComputableInPolyTime pick C (encOption P) :=
  findWithInput (test := fun (f : CNF Nat) p => safe (f,p)) pairs_poly safe_poly

attribute [local irreducible] pick in
theorem step_poly : ComputableInPolyTime step C C :=
  optionElimWithInput (body := fun (f : CNF Nat) p => PairProjection.outsideRows (f,p)) pick_poly id' PairProjection.outsideRows_poly

theorem closure_poly : ComputableInPolyTime closure C C :=
  iterate (length_list R) id' step_poly PolyBounded.self
    (fun f i _ => length_encList_sublist R (rounds_sublist f i))

end CanonicalResidual.PairUniversalErase
