import ResidualCyclicWindowRelativeBinaryArmGuardRepair

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open AffineAbsorption (State)
open CanonicalResidual.PinSummary.ExteriorScope

set_option maxRecDepth 13500
set_option maxHeartbeats 2400000
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev N := encNat
private abbrev Ns := encList N
private abbrev B := encBool
private abbrev G := XORSAT.encoding
private abbrev E := AffineRows.encEqn
private abbrev F := encCNF
private abbrev S := encPair G F
private abbrev O := encOption B

private theorem pin_poly : ComputableInPolyTime (fun p : Nat × Bool => pin p.1 p.2)
    (encPair N B) E := by
  unfold pin
  exact encAffineEquation_mk_polyTime N (cons' (fst N B) (const (encOut := Ns) [])) (snd N B)

private theorem tie_poly : ComputableInPolyTime (fun p : Nat × Nat => tie p.1 p.2)
    (encPair N N) E := by
  unfold tie
  exact encAffineEquation_mk_polyTime N
    (cons' (fst N N) (cons' (snd N N) (const (encOut := Ns) []))) (const false)

theorem kernel_poly : ComputableInPolyTime (fun p : List Nat × Rows => kernel p.1 p.2) (encPair Ns G) G := by
  let ctx := encPair Ns G
  let vars := encAffineEquation_vars_polyTime N (snd ctx E)
  let input := fst (encPair ctx E) N
  let kept := filterWithInput (test := fun (q : (List Nat × Rows) × AffineEquation Nat) v =>
    q.1.1.contains v) vars (contains input.fst'.fst' (snd (encPair ctx E) N))
  let row := encAffineEquation_mk_polyTime N kept (const false)
  unfold kernel
  exact mapWithInput (f := fun (p : List Nat × Rows) e => (⟨e.vars.filter p.1.contains,false⟩ : AffineEquation Nat))
    (snd Ns G) row

private theorem frozen_poly : ComputableInPolyTime (fun p : Rows × Nat => frozen p.1 p.2) (encPair G N) B := by
  let zero := pin_poly.comp ((snd G N).prod (const (encOut := B) false))
  exact AffineWidthTwo.implies_poly.comp ((fst G N).prod zero)

private theorem linked_poly : ComputableInPolyTime (fun p : Rows × (Nat × Nat) => linked p.1 p.2.1 p.2.2)
    (encPair G (encPair N N)) B :=
  AffineWidthTwo.implies_poly.comp ((fst G (encPair N N)).prod (tie_poly.comp (snd G (encPair N N))))

attribute [local irreducible] frozen linked pin tie in
theorem envelope_poly : ComputableInPolyTime (fun p : List Nat × Rows => envelope p.1 p.2) (encPair Ns G) G := by
  let ctx := encPair Ns G
  let q := fst ctx N
  let v := snd ctx N
  let keep := frozen_poly.comp (q.snd'.prod v)
  let selected := filterWithInput (test := fun (p : List Nat × Rows) v => frozen p.2 v) (fst Ns G) keep
  let units := (map (pin_poly.comp ((id' (encIn := N)).prod (const (encOut := B) false)))).comp selected
  let inner := fst (encPair ctx N) N
  let w := snd (encPair ctx N) N
  let matchPair := linked_poly.comp (inner.fst'.snd'.prod (inner.snd'.prod w))
  let linkedNames := filterWithInput (test := fun (p : (List Nat × Rows) × Nat) w => linked p.1.2 p.2 w)
    q.fst' matchPair
  let invite := mapWithInput (f := fun (p : (List Nat × Rows) × Nat) w => tie p.2 w)
    linkedNames (tie_poly.comp (inner.snd'.prod w))
  let pairs := flatMapWithInput (f := fun (p : List Nat × Rows) v =>
    (p.1.filter (linked p.2 v)).map (tie v)) (fst Ns G) invite
  unfold envelope
  exact listAppend' units pairs

private theorem fixedSafe_poly : ComputableInPolyTime (fun p : Rows × (Nat × Nat) => fixedSafe p.1 p.2.1 p.2.2)
    (encPair G (encPair N N)) B := by
  let g := fst G (encPair N N)
  let cut := snd G (encPair N N)
  let p := pin_poly.comp (cut.snd'.prod (const (encOut := B) true))
  let u := pin_poly.comp ((binary_add' cut.fst' cut.snd').prod (const (encOut := B) true))
  unfold fixedSafe
  exact AffineWidthTwo.implies_poly.comp ((cons' p g).prod u)

private theorem pairSafe_poly :
    ComputableInPolyTime (fun p : Rows × (Nat × (Nat × Nat)) => pairSafe p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair G (encPair N (encPair N N))) B := by
  let enc := encPair N (encPair N N)
  let g := fst G enc
  let q := snd G enc
  let i := q.snd'.fst'
  let j := q.snd'.snd'
  let p := pin_poly.comp (i.prod (const (encOut := B) true))
  let r := pin_poly.comp (j.prod (const (encOut := B) true))
  let target := tie_poly.comp ((binary_add' q.fst' i).prod (binary_add' q.fst' j))
  unfold pairSafe
  exact AffineWidthTwo.implies_poly.comp ((cons' p (cons' r g)).prod target)

attribute [local irreducible] fixedSafe pairSafe in
private theorem ruleSafe_poly : ComputableInPolyTime
    (fun p : (Nat × Rows) × AffineEquation Nat => ruleSafe p.1.1 p.1.2 p.2)
    (encPair (encPair N G) E) B := by
  let ctx := encPair N G
  let q := fst ctx E
  let vars := encAffineEquation_vars_polyTime N (snd ctx E)
  let first := (headD (encA := N) (encL := Ns) 0).comp vars
  let second := listGetDWithInput vars (const (encOut := U) 1) 0
  let i := binary_sub' first q.fst'
  let j := binary_sub' second q.fst'
  let size := (length_list N).comp vars
  let one := size.decide_eq' (const (encOut := U) 1)
  let two := size.decide_eq' (const (encOut := U) 2)
  let unit := fixedSafe_poly.comp (q.snd'.prod (q.fst'.prod i))
  let pair := pairSafe_poly.comp (q.snd'.prod (q.fst'.prod (i.prod j)))
  unfold ruleSafe
  simpa only [decide_eq_true_eq,Function.comp_apply] using (one.ite unit (two.ite' pair (const false)))

attribute [local irreducible] ruleSafe in
private theorem checkRows_poly : ComputableInPolyTime (fun p : (Nat × Rows) × Rows => checkRows p.1.1 p.1.2 p.2)
    (encPair (encPair N G) G) B := by
  unfold checkRows
  exact allWithInput (test := fun (p : (Nat × Rows) × Rows) e => ruleSafe p.1.1 p.1.2 e)
    (snd (encPair N G) G) (ruleSafe_poly.comp ((fst (encPair (encPair N G) G) E).fst'.prod (snd (encPair (encPair N G) G) E)))

attribute [local irreducible] kernel envelope targetNames checkRows Implication.implies in
theorem admitted_poly : ComputableInPolyTime (fun p : Nat × Rows => admitted p.1 p.2) (encPair U G) B := by
  let source := encPair U G
  let names := targetNames_poly.comp (fst U G)
  let ctx := fst source Ns
  let ns := snd source Ns
  let affine := kernel_poly.comp (ns.prod ctx.snd')
  let cache := fst (encPair source Ns) G
  let directions := snd (encPair source Ns) G
  let allRules := envelope_poly.comp (cache.snd'.prod directions)
  let args := fst (encPair source G) G
  let rules := snd (encPair source G) G
  let enough := Implication.implies_poly.comp (rules.prod args.snd')
  let safeHere := checkRows_poly.comp (( (unary_to_binary.comp args.fst'.fst').prod args.fst'.snd').prod rules)
  let final := bool_and' enough safeHere
  let withKernel := (cache.fst'.prod directions).prod allRules
  unfold admitted
  exact ((final.comp withKernel).comp (id'.prod affine)).comp (id'.prod names)

attribute [local irreducible] board admitted XORSAT.solve in
theorem attempt_poly : ComputableInPolyTime attempt S O := by
  let f := snd G F
  let g := fst G F
  let k := (length_list BatchBinary.encRow).comp f
  let same := f.decide_eq' (board_poly.comp k)
  let test := admitted_poly.comp (k.prod g)
  let fast := (optionSome B).comp (XORSAT.computableInPolyTime_solve.comp g)
  unfold attempt
  simpa only [decide_eq_true_eq,Function.comp_apply] using (same.ite (test.ite' fast (const none)) (const none))

theorem solveMixed_poly (cap : Nat) : ComputableInPolyTime (solveMixed cap) S O :=
  BinaryTorsoPath.Mixed.orElse_poly attempt_poly (ArmImage.solveMixed_poly cap)

theorem solveMixed_retains {cap : Nat} {s : State} {b : Bool} (old : ArmImage.solveMixed cap s = some b) :
    solveMixed cap s = some b := by
  unfold solveMixed
  cases h : attempt s with
  | none => exact old
  | some c =>
    have eq := Bool.eq_iff_iff.mpr ((attempt_exact h).trans (ArmImage.solveMixed_exact old).symm)
    exact congrArg some eq

def tryCNF (cap : Nat) (f : CNF Nat) : Option Bool := solveMixed cap (image f)

theorem tryCNF_exact {cap : Nat} {f : CNF Nat} {b : Bool} (out : tryCNF cap f = some b) :
    b = true ↔ f ∈ ThreeSAT :=
  (solveMixed_exact out).trans (image_exact f)

theorem tryCNF_poly (cap : Nat) : ComputableInPolyTime (tryCNF cap) F O :=
  (solveMixed_poly cap).comp image_poly

#print axioms kernel_poly
#print axioms envelope_poly
#print axioms admitted_poly
#print axioms solveMixed_poly
#print axioms solveMixed_retains
#print axioms tryCNF_exact
#print axioms tryCNF_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair
