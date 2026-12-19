import ResidualSignedIncidence
import ResidualGuardDiscoveryNative

/-! Native deterministic bounds for sign variation, bounded reachability and crossing rows. -/
namespace CanonicalResidual.SignedIncidence

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev encLit := BatchBinary.encLit
private abbrev encRow := BatchBinary.encRow
private abbrev encNames := encList encNat
private abbrev encPairNames := encPair encNat encNat
private abbrev encCtx := encPair encCNF encPairNames
private abbrev encRegion := encPair encCNF encNames
private abbrev encQuery := encPair encCNF encNat
private abbrev Ctx := CNF Nat × (Nat × Nat)

theorem hasSign_poly :
    ComputableInPolyTime (fun p : Literal Nat × Clause Nat => CommonPivot.hasSign p.1.1 p.1.2 p.2)
      (encPair encLit encRow) encBool := by
  have h := PureSweep.contains_poly.comp ((snd encLit encRow).prod (fst encLit encRow))
  exact h.of_enc_eq fun p => congrArg encBool
    (Bool.eq_iff_iff.mpr ((CommonPivot.hasSign_iff ..).trans List.contains_iff_mem.symm))

private theorem seen_poly :
    ComputableInPolyTime (fun p : Ctx × Bool => seen p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair encCtx encBool) encBool := by
  let input := encPair encCtx encBool
  let q := fst input encRow
  let row := snd input encRow
  let endpoints := q.fst'.snd'
  have left := hasSign_poly.comp ((endpoints.fst'.prod q.snd').prod row)
  have right := UniformAutarky.touchesAt_poly.comp (endpoints.snd'.prod row)
  have source : ComputableInPolyTime (fun p : Ctx × Bool => p.1.1) input (encList encRow) :=
    (fst encCtx encBool).fst'
  exact anyWithInput (test := fun (p : Ctx × Bool) r =>
    CommonPivot.hasSign p.1.2.1 p.2 r && CommonPivot.touches p.1.2.2 r) source (bool_and' left right)

theorem edge_poly : ComputableInPolyTime (fun p : Ctx => edge p.1 p.2.1 p.2.2) encCtx encBool := by
  have left : ComputableInPolyTime (fun p : Ctx => both p.1 p.2.1 p.2.2) encCtx encBool :=
    bool_and' (seen_poly.comp (id'.prod (const false))) (seen_poly.comp (id'.prod (const true)))
  let pair := snd encCNF encPairNames
  have right := left.comp ((fst encCNF encPairNames).prod (pair.snd'.prod pair.fst'))
  exact bool_or.comp (left.prod right)

private theorem expand_poly :
    ComputableInPolyTime (fun p : CNF Nat × List Nat => expand p.1 p.2) encRegion encNames := by
  let input := encPair encRegion encNat
  let outer := fst encRegion encNat
  let w := snd encRegion encNat
  have already := UniformAutarky.member_poly.comp (outer.snd'.prod w)
  let captured := fst input encNat
  let v := snd input encNat
  have meet := edge_poly.comp (captured.fst'.fst'.prod (v.prod captured.snd'))
  have nearby := anyWithInput (test := fun (p : (CNF Nat × List Nat) × Nat) v => edge p.1.1 v p.2)
    outer.snd' meet
  exact filterWithInput (test := fun (p : CNF Nat × List Nat) w =>
    p.2.contains w || p.2.any (fun v => edge p.1 v w))
    ((CNF.computableInPolyTime_distinctVars encNat).comp (fst encCNF encNames))
    (bool_or.comp (already.prod nearby))

theorem region_poly :
    ComputableInPolyTime (fun p : CNF Nat × Nat => region p.1 p.2) encQuery encNames := by
  have seed : ComputableInPolyTime (fun p : CNF Nat × Nat => [p.2]) encQuery encNames :=
    cons' (snd encCNF encNat) (const [])
  have extend {fn : CNF Nat × Nat → List Nat} (h : ComputableInPolyTime fn encQuery encNames) :
      ComputableInPolyTime (fun p : CNF Nat × Nat => expand p.1 (fn p)) encQuery encNames :=
    expand_poly.comp ((fst encCNF encNat).prod h)
  exact extend (extend (extend (extend seed)))

attribute [local irreducible] region

theorem crossing_poly :
    ComputableInPolyTime (fun p : CNF Nat × Clause Nat => crossing p.1 p.2)
      (encPair encCNF encRow) encBool := by
  let input := encPair encCNF encRow
  let f := (fst input encLit).fst'
  let r := (fst input encLit).snd'
  let v := (snd input encLit).fst'
  have names := region_poly.comp (f.prod v)
  have fits : ComputableInPolyTime (fun p : (CNF Nat × Clause Nat) × Literal Nat =>
      GuardDiscovery.inside (region p.1.1 p.2.1) p.1.2) (encPair input encLit) encBool :=
    GuardDiscovery.inside_poly.comp (names.prod r)
  exact anyWithInput (test := fun (p : CNF Nat × Clause Nat) l =>
      !GuardDiscovery.inside (region p.1 l.1) p.2)
    (snd encCNF encRow) (bool_not.comp fits)

theorem crossRows_poly : ComputableInPolyTime crossRows encCNF encCNF := by
  change ComputableInPolyTime _ encCNF (encList encRow)
  exact filterWithInput id' crossing_poly

end CanonicalResidual.SignedIncidence

#print axioms CanonicalResidual.SignedIncidence.region_poly
#print axioms CanonicalResidual.SignedIncidence.crossRows_poly
