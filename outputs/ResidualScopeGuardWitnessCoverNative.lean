import ResidualScopeGuardWitnessCover
import ResidualPhaseChoicePathNative

/-! Account for candidate enumeration, compatibility scans, and both decision paths. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardWitnessCover

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open GuardComponents (Query)
open ProjectionWidth.BinaryAffine (Lit)
open ProjectionWidth.ChoiceLeaf (feasible)
open ProjectionWidth.ChoicePath (compatible)

private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev P := encPair C C
private abbrev K := encPair P R
private abbrev M := encPair K (encPair L L)
private abbrev Q := encPair C (encList encNat)
private abbrev O := encOption B

private theorem feasible_poly :
    ComputableInPolyTime (fun p : CNF Nat × Lit => feasible p.1 p.2) (encPair C L) B :=
  bool_not.comp (ProjectionWidth.BinaryAffine.blocked_poly.comp
    ((fst C L).prod (cons' (snd C L) (const []))))

theorem transfers_poly : ComputableInPolyTime
    (fun p : ((CNF Nat × CNF Nat) × Clause Nat) × (Lit × Lit) =>
      transfers p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2) M B := by
  let J := encPair M R
  let mv := (fst J L).fst'
  let table := mv.fst'.fst'.fst'
  let fresh := snd K (encPair L L) |>.snd'
  let otherLit := snd J L
  have edge {f} (read : ComputableInPolyTime f (encPair J L) L) :=
    ProjectionWidth.ChoicePath.compatible_poly.comp (table.prod (read.prod otherLit))
  have agree := allWithInput
    (test := fun (p : (((CNF Nat × CNF Nat) × Clause Nat) × (Lit × Lit)) × Clause Nat) t =>
      !compatible p.1.1.1.1 p.1.2.1 t || compatible p.1.1.1.1 p.1.2.2 t)
    (snd M R) (bool_or' (bool_not.comp (edge mv.snd'.fst')) (edge mv.snd'.snd'))
  have row := bool_or' (beq (snd M R) (fst M R).fst'.snd') agree
  have every := allWithInput
    (test := fun (p : ((CNF Nat × CNF Nat) × Clause Nat) × (Lit × Lit)) s =>
      s == p.1.2 || s.all (fun t => !compatible p.1.1.1 p.2.1 t || compatible p.1.1.1 p.2.2 t))
    (fst K (encPair L L)).fst'.snd' row
  exact bool_and' (feasible_poly.comp ((fst K (encPair L L)).fst'.fst'.prod fresh)) every

theorem covers_poly : ComputableInPolyTime
    (fun p : ((CNF Nat × CNF Nat) × Clause Nat) × Clause Nat => covers p.1.1.1 p.1.1.2 p.1.2 p.2)
    (encPair K R) B := by
  let X := encPair K R
  let Y := encPair X L
  let atFresh := fst Y L
  have transfer := transfers_poly.comp (atFresh.fst'.fst'.prod (atFresh.snd'.prod (snd Y L)))
  have one := anyWithInput
    (test := fun (p : (((CNF Nat × CNF Nat) × Clause Nat) × Clause Nat) × Lit) fresh =>
      transfers p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.2 fresh)
    (fst X L).snd' transfer
  have dead := bool_not.comp (feasible_poly.comp ((fst X L).fst'.fst'.fst'.prod (snd X L)))
  exact allWithInput
    (test := fun (p : ((CNF Nat × CNF Nat) × Clause Nat) × Clause Nat) old =>
      !feasible p.1.1.1 old || p.2.any (transfers p.1.1.1 p.1.1.2 p.1.2 old))
    (fst K R).snd' (bool_or' dead one)

theorem candidates_poly : ComputableInPolyTime candidates R C := by
  let X := encPair R L
  let a := (fst X L).snd'
  let b := snd X L
  let empty := const (encIn := encPair X L) (encOut := R) ([] : Clause Nat)
  have inner := mapWithInput
    (f := fun (p : Clause Nat × Lit) b => if p.2 == b then [p.2] else [p.2,b])
    (fst R L) ((beq a b).ite (cons' a empty) (cons' a (cons' b empty)))
  exact flatMapWithInput (f := fun (r : Clause Nat) a => r.map (fun b => if a == b then [a] else [a,b])) id' inner

theorem shorten_poly : ComputableInPolyTime
    (fun p : (CNF Nat × CNF Nat) × Clause Nat => shorten p.1.1 p.1.2 p.2) K R :=
  optionGetDWithInput (findWithInput (candidates_poly.comp (snd P R)) covers_poly) (snd P R)

theorem reduce_poly : ComputableInPolyTime reduce C C := by
  let table := ProjectionWidth.BinaryAffine.setup_poly.snd'
  let rows := ProjectionWidth.ChoicePath.remaining_poly
  have rewrite := mapWithInput
    (f := fun (p : CNF Nat × CNF Nat) r => shorten p.1 p.2 r) (snd C C) shorten_poly
  exact listAppend' ProjectionWidth.BinaryAffine.binaryCore_poly (rewrite.comp (table.prod rows))

theorem run_poly : ComputableInPolyTime run Q O := by
  have first := optionElimWithInput (body := fun (_ : Query) f => GuardFactor.finishSeparable (reduce f))
    GuardFactor.compile_poly (const (encOut := O) none)
    (GuardFactor.finishSeparable_poly.comp (reduce_poly.comp (snd Q C)))
  have stage : ComputableInPolyTime attempt Q O :=
    first.of_enc_eq (fun q => by cases h : GuardFactor.compile q <;> simp [attempt,h])
  have solve := optionElimWithInput (body := fun (_ : Query) b => some b) stage GuardFactor.run_poly
    ((optionSome B).comp (snd Q B))
  exact solve.of_enc_eq (fun q => by cases h : attempt q <;> simp [run,h])

end CanonicalResidual.PinSummary.ExteriorScope.GuardWitnessCover
