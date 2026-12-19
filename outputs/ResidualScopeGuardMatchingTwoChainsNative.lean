import ResidualScopeGuardMatchingTwoChains

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMatchingTwoChains

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open GuardAnchorChain (phase cuts)
open GuardMatchingQuotient (expand modelBit)

private abbrev B := encBool
private abbrev N := encNat
private abbrev V := encList N
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev U := encUnary
private abbrev AS := encList (encPair N L)
private abbrev I := encPair C V
private abbrev P := encPair I AS
private abbrev S := encPair R R
private abbrev T := encPair C S
private abbrev K := encPair T U
private abbrev J := encPair K U
private abbrev O := encOption B

private theorem frame_poly : ComputableInPolyTime GuardFactor.frame C C :=
  filter (unary_le' (length_list L) (const 2))

theorem pools_poly : ComputableInPolyTime pools C P := by
  let source := frame_poly.prod (CNF.computableInPolyTime_distinctVars N)
  have prep := GuardAnchorSelector.prepare_poly.comp source
  have table := (GuardMatchingQuotient.forbidden_poly.comp prep.snd')
  exact source.prod (GuardMatchingQuotient.aliases_poly.comp table)

private theorem sideBit_poly (b : Bool) : ComputableInPolyTime
    (fun p : GuardMatchingQuotient.Aliases × Nat => expand p.1 (fun _ => b) p.2) (encPair AS N) B := by
  let input := encPair AS N
  have out := optionElimWithInput (body := fun (_ : GuardMatchingQuotient.Aliases × Nat) (l : GuardAnchorChain.Lit) => l.eval (fun _ => b))
    GuardMatchingQuotient.lookup_poly (const true) (beq (const b) (snd input L).snd')
  exact out.of_enc_eq (fun p => by cases h : GuardMatchingQuotient.lookup p.1 p.2 <;> simp [expand,h])

theorem side_poly (b : Bool) : ComputableInPolyTime (side b) P R := by
  let src := fst I AS
  let p := fst P N
  have keep := (sideBit_poly b).comp (p.snd'.prod (snd P N))
  have names := filterWithInput (test := fun (p : Pool) v => expand p.2 (fun _ => b) v) src.snd' keep
  have ranked := GuardAnchorPolarity.orient_poly.comp (src.fst'.prod names)
  exact GuardAnchorOrder.order_poly.comp (src.fst'.prod ranked)

private theorem test_poly : ComputableInPolyTime (fun p : (Trial × Nat) × Nat => test p.1.1 p.1.2 p.2) J B := by
  let ctx := fst K U
  let f := ctx.fst'
  have left := GuardAnchorChain.phase_poly.comp (f.snd'.fst'.prod ctx.snd')
  have right := GuardAnchorChain.phase_poly.comp (f.snd'.snd'.prod (snd K U))
  have pins := listAppend' left right
  let input := encPair C R
  have read : ComputableInPolyTime (fun p : (CNF Nat × Clause Nat) × Nat => modelBit p.1.2 p.2)
      (encPair input N) B := contains (fst input N).snd' ((snd input N).prod (const true))
  have eval := CNF.computableInPolyTime_eval
    (σ := fun (p : CNF Nat × Clause Nat) v => modelBit p.2 v) (fst C R) read
  exact eval.comp (f.fst'.prod pins)

theorem scan_poly : ComputableInPolyTime scan T B := by
  have first := GuardAnchorChain.cuts_poly.comp (snd C S).fst'
  have second := GuardAnchorChain.cuts_poly.comp (fst T U).snd'.snd'
  have inner := anyWithInput (test := fun (p : Trial × Nat) j => test p.1 p.2 j) second test_poly
  exact anyWithInput (test := fun (p : Trial) i => (cuts p.2.2).any (test p i)) first inner

theorem check_poly : ComputableInPolyTime check T B := by
  let base := fst C S
  let cs := snd C S
  have left := JointPivot.implies_poly.comp (base.prod (GuardAnchorChain.links_poly.comp cs.fst'))
  have right := JointPivot.implies_poly.comp (base.prod (GuardAnchorChain.links_poly.comp cs.snd'))
  exact (bool_and' left right).comp ((frame_poly.comp base).prod cs)

theorem solve_poly : ComputableInPolyTime solve C O := by
  have finishPoly : ComputableInPolyTime finish T O :=
    check_poly.ite ((optionSome B).comp scan_poly) (const none)
  exact finishPoly.comp (id'.prod (((side_poly false).prod (side_poly true)).comp pools_poly))

end CanonicalResidual.PinSummary.ExteriorScope.GuardMatchingTwoChains
