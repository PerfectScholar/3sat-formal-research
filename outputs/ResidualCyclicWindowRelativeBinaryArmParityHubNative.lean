import ResidualCyclicWindowRelativeBinaryArmParityHub
import ResidualColourSignedPairProjectionNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.ParityHub

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open CanonicalResidual.PinSummary.ExteriorScope

set_option maxHeartbeats 3100000
set_option maxRecDepth 14000
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev N := encNat
private abbrev Ns := encList N
private abbrev B := encBool
private abbrev E := AffineRows.encEqn
private abbrev G := XORSAT.encoding
private abbrev F := encCNF
private abbrev S := encPair G F
private abbrev O := encOption B
private abbrev Panels := encList G

private theorem pin_poly : ComputableInPolyTime (fun p : Nat × Bool => pin p.1 p.2) (encPair N B) E := by
  unfold pin
  exact encAffineEquation_mk_polyTime N (cons' (fst N B) (const (encOut := Ns) [])) (snd N B)

attribute [local irreducible] kernel targetNames AffineRows.normalize in
theorem normalized_poly : ComputableInPolyTime (fun p : Nat × Rows => normalized p.1 p.2) (encPair U G) G := by
  let K := kernel_poly
  unfold normalized
  exact (AffineRows.normalize_poly.comp ((fst Ns G).prod K)).comp ((targetNames_poly.comp (fst U G)).prod (snd U G))

private theorem tailAt_poly : ComputableInPolyTime (fun p : Nat × AffineEquation Nat => tailAt p.1 p.2)
    (encPair N E) Ns := by
  let q := fst (encPair N E) N
  let v := snd (encPair N E) N
  let vars := encAffineEquation_vars_polyTime N (snd N E)
  unfold tailAt
  exact filterWithInput (test := fun (p : Nat × AffineEquation Nat) v => v != p.1)
    vars (bool_not.comp (beq v q.fst'))

private theorem avoids_poly : ComputableInPolyTime
    (fun q : List Nat × List Nat => q.1.all fun v => !q.2.contains v) (encPair Ns Ns) B := by
  let ctx := fst (encPair Ns Ns) N
  let atV := snd (encPair Ns Ns) N
  let missing : ComputableInPolyTime
      (fun p : (List Nat × List Nat) × Nat => !p.1.2.contains p.2)
      (encPair (encPair Ns Ns) N) B := bool_not.comp (contains ctx.snd' atV)
  exact allWithInput (test := fun q v => !q.2.contains v) (fst Ns Ns) missing

attribute [local irreducible] tailAt in
theorem separated_poly : ComputableInPolyTime (fun p : Nat × Rows => separated p.1 p.2)
    (encPair N G) B := by
  let ctx := encPair N G
  let input := fst (encPair ctx E) E
  let e := input.snd'
  let f := snd (encPair ctx E) E
  let p := input.fst'.fst'
  let te := tailAt_poly.comp (p.prod e)
  let tf := tailAt_poly.comp (p.prod f)
  let different := avoids_poly.comp (te.prod tf)
  have compare : ComputableInPolyTime
      (fun q : ((Nat × Rows) × AffineEquation Nat) × AffineEquation Nat =>
        if q.1.2 = q.2 then true else (tailAt q.1.1.1 q.1.2).all fun v => !(tailAt q.1.1.1 q.2).contains v)
      (encPair (encPair ctx E) E) B := by
    simpa only [decide_eq_true_eq,Function.comp_apply] using ((e.decide_eq' f).ite (const true) different)
  let inner := allWithInput (test := fun (q : (Nat × Rows) × AffineEquation Nat) f =>
      if q.2 = f then true else (tailAt q.1.1 q.2).all fun v => !(tailAt q.1.1 f).contains v)
    (fst ctx E).snd' compare
  unfold separated
  exact allWithInput (test := fun (q : Nat × Rows) e => q.2.all fun f =>
    if e = f then true else (tailAt q.1 e).all fun v => !(tailAt q.1 f).contains v) (snd N G) inner

private theorem rhsAt_poly :
    ComputableInPolyTime (fun p : (Nat × Bool) × AffineEquation Nat => rhsAt p.1.1 p.1.2 p.2)
      (encPair (encPair N B) E) B := by
  let ctx := fst (encPair N B) E
  let e := snd (encPair N B) E
  let used := contains (encAffineEquation_vars_polyTime N e) ctx.fst'
  let rhs := encAffineEquation_rhs_polyTime N e
  unfold rhsAt
  exact bool_xor.comp (rhs.prod (bool_and' used ctx.snd'))

private theorem ones_poly : ComputableInPolyTime ones Ns B :=
  ColourApexFold.SignedPairs.sum_bool_poly.comp (map (const (encOut := B) true))

private abbrev Key := encPair N (encPair N B)

attribute [local irreducible] tailAt rhsAt ones pin in
theorem badRow_poly : ComputableInPolyTime
    (fun p : (Nat × (Nat × Bool)) × AffineEquation Nat => badRow p.1.1 p.1.2.1 p.1.2.2 p.2)
    (encPair Key E) G := by
  let q := fst Key E
  let e := snd Key E
  let vs := tailAt_poly.comp (q.snd'.fst'.prod e)
  let rhs := rhsAt_poly.comp (q.snd'.prod e)
  let bad := bool_not.comp (bool_xor.comp (rhs.prod (ones_poly.comp vs)))
  let cause := encAffineEquation_mk_polyTime N vs bad
  let w := snd (encPair (encPair Key E) Ns) N
  let ctx := fst (encPair (encPair Key E) Ns) N
  let k := ctx.fst'.fst'.fst'
  let label := binary_sub' w k
  let pinned := pin_poly.comp (label.prod (const (encOut := B) true))
  let pins := mapWithInput (f := fun (p : ((Nat × (Nat × Bool)) × AffineEquation Nat) × List Nat) v =>
    pin (v-p.1.1.1) true) (snd (encPair Key E) Ns) pinned
  unfold badRow
  exact cons' cause (pins.comp (id'.prod vs))

attribute [local irreducible] pin badRow in
theorem failures_poly : ComputableInPolyTime
    (fun p : (Nat × (Nat × Bool)) × Rows => failures p.1.1 p.1.2.1 p.1.2.2 p.2) (encPair Key G) Panels := by
  let job := encPair Key G
  let q := fst Key G
  let root := pin_poly.comp (q.snd'.fst'.prod q.snd'.snd')
  let guard := pin_poly.comp ((binary_sub' q.snd'.fst' q.fst').prod (const (encOut := B) true))
  let first := cons' guard (cons' root (const (encOut := G) []))
  let input := fst job E
  let rest := mapWithInput (f := fun (p : (Nat × (Nat × Bool)) × Rows) e =>
    badRow p.1.1 p.1.2.1 p.1.2.2 e) (snd Key G)
    (badRow_poly.comp (input.fst'.prod (snd job E)))
  unfold failures
  exact cons' first rest

private theorem incompatible_poly :
    ComputableInPolyTime (fun p : Rows × (Rows × Rows) => incompatible p.1 p.2.1 p.2.2)
      (encPair G (encPair G G)) B := by
  let q := snd G (encPair G G)
  unfold incompatible
  exact bool_not.comp (XORSAT.computableInPolyTime_solve.comp
    (listAppend' (fst G (encPair G G)) (listAppend' q.fst' q.snd')))

private abbrev Cross := encPair G (encPair Panels Panels)

attribute [local irreducible] incompatible in
theorem noCross_poly :
    ComputableInPolyTime (fun p : Rows × (List Rows × List Rows) => noCross p.1 p.2.1 p.2.2) Cross B := by
  let outer := fst Cross G
  let ctx := fst (encPair Cross G) G
  let right := snd (encPair Cross G) G
  let test := incompatible_poly.comp (ctx.fst'.fst'.prod (ctx.snd'.prod right))
  let inner := allWithInput (test := fun (p : (Rows × (List Rows × List Rows)) × Rows) r =>
    incompatible p.1.1 p.2 r) outer.snd'.snd' test
  unfold noCross
  exact allWithInput (test := fun (p : Rows × (List Rows × List Rows)) q =>
    p.2.2.all (incompatible p.1 q)) (snd G (encPair Panels Panels)).fst' inner

private abbrev Job := encPair (encPair N N) (encPair G G)

attribute [local irreducible] separated noCross failures in
theorem safeAt_poly : ComputableInPolyTime
    (fun p : (Nat × Nat) × (Rows × Rows) => safeAt p.1.1 p.1.2 p.2.1 p.2.2) Job B := by
  let root := fst (encPair N N) (encPair G G)
  let r := snd (encPair N N) (encPair G G)
  let shape := separated_poly.comp (root.snd'.prod r.fst')
  let fail (b : Bool) := failures_poly.comp
    ((root.fst'.prod (root.snd'.prod (const (encOut := B) b))).prod r.fst')
  let free := noCross_poly.comp (r.snd'.prod ((fail false).prod (fail true)))
  unfold safeAt
  exact bool_and' shape free

attribute [local irreducible] targetNames normalized safeAt in
theorem admitted_poly : ComputableInPolyTime (fun p : Nat × Rows => admitted p.1 p.2) (encPair U G) B := by
  let input := encPair U G
  let base := encPair input G
  let source := fst input G
  let g := source.snd'
  let prov := fst base N
  let k := unary_to_binary.comp prov.fst'.fst'
  let i := snd base N
  let local_ := safeAt_poly.comp ((k.prod i).prod (prov.snd'.prod (g.comp prov)))
  let scan := anyWithInput (test := fun (p : (Nat × Rows) × Rows) v => safeAt p.1.1 v p.2 p.1.2)
    (targetNames_poly.comp source.fst') local_
  unfold admitted
  exact scan.comp (id'.prod normalized_poly)

attribute [local irreducible] board admitted XORSAT.solve in
theorem attempt_poly : ComputableInPolyTime attempt S O := by
  let f := snd G F
  let g := fst G F
  let k := (length_list BatchBinary.encRow).comp f
  let same := f.decide_eq' (board_poly.comp k)
  let checked := admitted_poly.comp (k.prod g)
  let answer := (optionSome B).comp (XORSAT.computableInPolyTime_solve.comp g)
  unfold attempt
  simpa only [decide_eq_true_eq,Function.comp_apply] using (same.ite (checked.ite' answer (const none)) (const none))

theorem solveMixed_poly (cap : Nat) : ComputableInPolyTime (solveMixed cap) S O :=
  BinaryTorsoPath.Mixed.orElse_poly attempt_poly (GuardRepair.solveMixed_poly cap)

theorem solveMixed_retains {cap : Nat} {s : State} {b : Bool} (old : GuardRepair.solveMixed cap s = some b) :
    solveMixed cap s = some b := by
  unfold solveMixed
  cases h : attempt s with
  | none => exact old
  | some c =>
    have eq := Bool.eq_iff_iff.mpr ((attempt_exact h).trans (GuardRepair.solveMixed_exact old).symm)
    exact congrArg some eq

def tryCNF (cap : Nat) (f : CNF Nat) : Option Bool := solveMixed cap (image f)

theorem tryCNF_exact {cap : Nat} {f : CNF Nat} {b : Bool} (out : tryCNF cap f = some b) :
    b = true ↔ f ∈ ThreeSAT :=
  (solveMixed_exact out).trans (image_exact f)

theorem tryCNF_poly (cap : Nat) : ComputableInPolyTime (tryCNF cap) F O :=
  (solveMixed_poly cap).comp image_poly

#print axioms normalized_poly
#print axioms separated_poly
#print axioms failures_poly
#print axioms noCross_poly
#print axioms admitted_poly
#print axioms solveMixed_poly
#print axioms solveMixed_retains
#print axioms tryCNF_exact
#print axioms tryCNF_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.ParityHub
