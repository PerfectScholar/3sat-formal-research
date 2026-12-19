import ResidualScopeGuardAnchorPolarity

/-! Compute the reference once, then reuse it for each anchor and for the ranked solver. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardAnchorPolarity

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open GuardAnchorChain (Lit)

private abbrev B := encBool
private abbrev N := encNat
private abbrev V := encList N
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev I := encPair C V
private abbrev T := encPair C (encPair L L)
private abbrev J := encPair C (encOption N)
private abbrev M := encPair J N

theorem comparable_poly : ComputableInPolyTime (fun p : CNF Nat × (Lit × Lit) => comparable p.1 p.2.1 p.2.2) T B := by
  let tail := snd C (encPair L L)
  let flip := (fst C (encPair L L)).prod (tail.snd'.prod tail.fst')
  exact bool_or' GuardAnchorOrder.precedes_poly (GuardAnchorOrder.precedes_poly.comp flip)

theorem fixed_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => fixed p.1 p.2) (encPair C N) B := by
  let name := snd C N
  let endpoints := (name.prod (const (encOut := B) true)).prod (name.prod (const (encOut := B) false))
  exact comparable_poly.comp ((fst C N).prod endpoints)

theorem reference_poly : ComputableInPolyTime reference I (encOption N) := by
  have read := (fst I N).fst'.prod (snd I N)
  exact findWithInput (test := fun (p : Input) v => !(fixed p.1 v)) (snd C V) (bool_not.comp (fixed_poly.comp read))

theorem sign_poly : ComputableInPolyTime (fun p : (CNF Nat × Option Nat) × Nat => sign p.1.1 p.1.2 p.2) M B := by
  let source := fst M N
  let a := (snd M N).prod (const (encOut := B) true)
  let b := source.snd'.prod (const (encOut := B) true)
  have query := comparable_poly.comp (source.fst'.fst'.prod (a.prod b))
  exact optionElimWithInput
    (body := fun (p : (CNF Nat × Option Nat) × Nat) u => comparable p.1.1 (u,true) (p.2,true))
    (fst J N).snd' (const true) query

theorem orient_poly : ComputableInPolyTime orient I R := by
  have move := (id' (encIn := M)).snd'.prod sign_poly
  exact mapWith (f := fun (p : (CNF Nat × Option Nat) × Nat) => (p.2,sign p.1.1 p.1.2 p.2))
    move ((fst C V).prod reference_poly) (snd C V)

theorem solve_poly : ComputableInPolyTime solve I (encOption B) := by
  have short : ComputableInPolyTime GuardFactor.short R B := unary_le' (length_list L) (const 2)
  have frame := (filter short).comp (fst C V)
  exact GuardAnchorOrder.solve_poly.comp ((fst C V).prod (orient_poly.comp (frame.prod (snd C V))))

theorem solveAll_poly : ComputableInPolyTime solveAll C (encOption B) :=
  solve_poly.comp (id'.prod (CNF.computableInPolyTime_distinctVars N))

end CanonicalResidual.PinSummary.ExteriorScope.GuardAnchorPolarity
