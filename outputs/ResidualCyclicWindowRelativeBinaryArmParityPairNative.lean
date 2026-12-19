import ResidualCyclicWindowRelativeBinaryArmParityPairRules
import ResidualColourSignedPairProjectionNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.ParityPair

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open ParityHub (normalized normalized_poly active ones Repair incompatible incompatible_exact tailAt)
open CanonicalResidual.PinSummary.ExteriorScope

set_option maxHeartbeats 3200000
set_option maxRecDepth 15000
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
private abbrev P := encPair N N
private abbrev W := encPair B B
private abbrev T := encPair W B
private abbrev R := encPair T G
private abbrev Rs := encList R
private abbrev Job := encPair N (encPair P G)

private theorem pin_poly : ComputableInPolyTime (fun p : Nat × Bool => pin p.1 p.2) (encPair N B) E := by
  unfold pin
  exact encAffineEquation_mk_polyTime N (cons' (fst N B) (const (encOut := Ns) [])) (snd N B)

private theorem sharedAt_poly : ComputableInPolyTime
    (fun p : Rows × Nat => sharedAt p.1 p.2) (encPair G N) B := by
  let data := encPair G N
  let ctx := fst data E
  let query := fst (encPair data E) E
  let candidate := snd (encPair data E) E
  let original := query.snd'
  let notEqual := bool_not.comp (original.decide_eq' candidate)
  let fVars := encAffineEquation_vars_polyTime N candidate
  let has := contains fVars query.fst'.snd'
  have test : ComputableInPolyTime
      (fun p : ((Rows × Nat) × AffineEquation Nat) × AffineEquation Nat =>
        decide (p.1.2 ≠ p.2) && p.2.vars.contains p.1.1.2)
      (encPair (encPair data E) E) B := by
    simpa only [_root_.decide_not,Function.comp_apply] using (bool_and' notEqual has)
  let scan := anyWithInput (test := fun (p : (Rows × Nat) × AffineEquation Nat) f =>
    decide (p.2 ≠ f) && f.vars.contains p.1.2) ctx.fst' test
  let itself := contains (encAffineEquation_vars_polyTime N (snd data E)) ctx.snd'
  unfold sharedAt
  exact anyWithInput (test := fun (p : Rows × Nat) e =>
    e.vars.contains p.2 && p.1.any fun f => decide (e ≠ f) && f.vars.contains p.2)
    (fst G N) (bool_and' itself scan)

attribute [local irreducible] sharedAt targetNames in
theorem sharedNames_poly : ComputableInPolyTime (fun p : Nat × Rows => sharedNames p.1 p.2)
    (encPair U G) Ns := by
  let ctx := fst (encPair U G) N
  let v := snd (encPair U G) N
  let repeats := sharedAt_poly.comp (ctx.snd'.prod v)
  unfold sharedNames
  exact filterWithInput (test := fun (p : Nat × Rows) v => sharedAt p.2 v)
    (targetNames_poly.comp (fst U G)) repeats

private def takeTwo : List Nat → Option Pair
  | [p,q] => some (p,q)
  | _ => none

private theorem takeTwo_poly : ComputableInPolyTime takeTwo Ns (encOption P) := by
  let size := length_list N
  let ok := size.decide_eq' (const (encOut := U) 2)
  let first := headD (encA := N) (encL := Ns) 0
  let second := listGetDWithInput (id' (encIn := Ns)) (const (encOut := U) 1) 0
  let mk := (optionSome P).comp (first.prod second)
  exact (ok.ite mk (const none)).of_enc_eq (fun xs => by
    rcases xs with _ | ⟨a,_ | ⟨b,_ | ⟨c,tail⟩⟩⟩
    · rfl
    · rfl
    · rfl
    · simp [takeTwo])

theorem choosePair_poly : ComputableInPolyTime (fun p : Nat × Rows => choosePair p.1 p.2)
    (encPair U G) (encOption P) :=
  takeTwo_poly.comp sharedNames_poly

private theorem tail_poly : ComputableInPolyTime (fun p : Pair × AffineEquation Nat => tail p.1 p.2)
    (encPair P E) Ns := by
  let q := fst (encPair P E) N
  let v := snd (encPair P E) N
  let vars := encAffineEquation_vars_polyTime N (snd P E)
  let offP := bool_not.comp (beq v q.fst'.fst')
  let offQ := bool_not.comp (beq v q.fst'.snd')
  let plan := filterWithInput (test := fun (p : Pair × AffineEquation Nat) v => v != p.1.1 && v != p.1.2)
    vars (bool_and' offP offQ)
  exact plan.of_enc_eq (fun p => by simp [tail,tailAt,List.filter_filter,Bool.and_comm])

private theorem sig_poly : ComputableInPolyTime (fun p : Pair × AffineEquation Nat => sig p.1 p.2)
    (encPair P E) W := by
  let q := fst P E
  let vs := encAffineEquation_vars_polyTime N (snd P E)
  unfold sig
  exact (contains vs q.fst').prod (contains vs q.snd')

private theorem ones_poly : ComputableInPolyTime ones Ns B :=
  ColourApexFold.SignedPairs.sum_bool_poly.comp (map (const (encOut := B) true))

private abbrev Cell := encPair N (encPair P (encPair E B))

attribute [local irreducible] sig tail ones pin in
theorem rowRule_poly : ComputableInPolyTime
    (fun p : Nat × (Pair × (AffineEquation Nat × Bool)) => rowRule p.1 p.2.1 p.2.2.1 p.2.2.2)
    Cell R := by
  let j := snd N (encPair P (encPair E B))
  let bit := j.snd'.snd'
  let pair := j.fst'.prod j.snd'.fst'
  let typ := (sig_poly.comp pair).prod bit
  let vs := tail_poly.comp pair
  let rhs := encAffineEquation_rhs_polyTime N j.snd'.fst'
  let constant := bool_xor.comp ((bool_xor.comp (bit.prod rhs)).prod (ones_poly.comp vs))
  let parity := encAffineEquation_mk_polyTime N vs constant
  let v := snd (encPair Cell Ns) N
  let base := fst (encPair Cell Ns) N
  let k := base.fst'.fst'
  let unit := pin_poly.comp ((binary_sub' v k).prod (const (encOut := B) true))
  let all := mapWithInput (f := fun (p : (Nat × (Pair × (AffineEquation Nat × Bool))) × List Nat) v =>
    pin (v-p.1.1) true) (snd Cell Ns) unit
  unfold rowRule
  exact typ.prod (cons' parity (all.comp (id'.prod vs)))

private abbrev Stamp := encPair (encPair N N) T

attribute [local irreducible] pin in
private theorem pivotRule_poly : ComputableInPolyTime
    (fun p : (Nat × Nat) × Ticket => pivotRule p.1.1 p.1.2 p.2.1 p.2.2) Stamp R := by
  let q := fst (encPair N N) T
  let b := snd (encPair N N) T
  let leading := pin_poly.comp ((binary_sub' q.snd' q.fst').prod (const (encOut := B) true))
  let required := pin_poly.comp (q.snd'.prod (bool_not.comp b.snd'))
  unfold pivotRule
  exact b.prod (cons' leading (cons' required (const (encOut := G) [])))

attribute [local irreducible] rowRule pivotRule in
theorem rules_poly : ComputableInPolyTime (fun p : Nat × (Pair × Rows) => rules p.1 p.2.1 p.2.2) Job Rs := by
  let n := fst N (encPair P G)
  let data := snd N (encPair P G)
  let memo (v : Nat × (Pair × Rows) → Nat) (hv : ComputableInPolyTime v Job N) (s : Bits) (b : Bool) :=
    pivotRule_poly.comp ((n.prod hv).prod (const (encOut := T) (s,b)))
  let left := data.fst'.fst'
  let right := data.fst'.snd'
  let q := fst Job E
  let e := snd Job E
  let branch (b : Bool) := rowRule_poly.comp (q.fst'.prod (q.snd'.fst'.prod (e.prod (const (encOut := B) b))))
  let pair := cons' (branch false) (cons' (branch true) (const (encOut := Rs) []))
  let body := flatMapWithInput (f := fun (p : Nat × (Pair × Rows)) e =>
    [rowRule p.1 p.2.1 e false,rowRule p.1 p.2.1 e true]) data.snd' pair
  unfold rules
  exact cons' (memo _ left (true,false) false) (cons' (memo _ left (true,false) true)
    (cons' (memo _ right (false,true) false) (cons' (memo _ right (false,true) true) body)))

private theorem incompatible_poly :
    ComputableInPolyTime (fun p : Rows × (Rows × Rows) => incompatible p.1 p.2.1 p.2.2)
      (encPair G (encPair G G)) B := by
  let q := snd G (encPair G G)
  unfold incompatible
  exact bool_not.comp (XORSAT.computableInPolyTime_solve.comp
    (listAppend' (fst G (encPair G G)) (listAppend' q.fst' q.snd')))

private theorem badOne_poly : ComputableInPolyTime badOne T B := ComputableInPolyTime.of_finite _
private theorem badTwo_poly : ComputableInPolyTime (fun p : Ticket × Ticket => badTwo p.1 p.2)
    (encPair T T) B := ComputableInPolyTime.of_finite _
private theorem badThree_poly : ComputableInPolyTime (fun p : Ticket × (Ticket × Ticket) =>
    badThree p.1 p.2.1 p.2.2) (encPair T (encPair T T)) B := ComputableInPolyTime.of_finite _

attribute [local irreducible] incompatible badOne badTwo badThree in
theorem checked_poly : ComputableInPolyTime (fun p : Rows × Bank => checked p.1 p.2) (encPair G Rs) B := by
  let J := encPair G Rs
  let A := encPair J R
  let C := encPair A R
  let px := fst J R
  let x1 := snd J R
  let py := fst A R
  let y2 := snd A R
  let pz := fst C R
  let z3 := snd C R
  let x3 := pz.fst'.snd'
  let y3 := pz.snd'
  let type3 := x3.fst'.prod (y3.fst'.prod z3.fst')
  let b3 := badThree_poly.comp type3
  let g3 := pz.fst'.fst'.fst'
  let secondThird := listAppend' y3.snd' z3.snd'
  let c3 := incompatible_poly.comp (g3.prod (x3.snd'.prod secondThird))
  let test3 : ComputableInPolyTime
      (fun p : (((Rows × Bank) × Rule) × Rule) × Rule =>
        !badThree p.1.1.2.1 p.1.2.1 p.2.1 || incompatible p.1.1.1.1 p.1.1.2.2 (p.1.2.2 ++ p.2.2))
      (encPair C R) B := bool_or' (bool_not.comp b3) c3
  let scan3 := allWithInput
    (test := fun (p : ((Rows × Bank) × Rule) × Rule) z =>
      !badThree p.1.2.1 p.2.1 z.1 || incompatible p.1.1.1 p.1.2.2 (p.2.2 ++ z.2))
    py.fst'.snd' test3
  let x2 := py.snd'
  let test2 : ComputableInPolyTime
      (fun p : ((Rows × Bank) × Rule) × Rule =>
        !badTwo p.1.2.1 p.2.1 || incompatible p.1.1.1 p.1.2.2 p.2.2) C B :=
    bool_or' (bool_not.comp (badTwo_poly.comp (x2.fst'.prod y2.fst')))
      (incompatible_poly.comp (py.fst'.fst'.prod (x2.snd'.prod y2.snd')))
  let scan2 := allWithInput
    (test := fun (p : (Rows × Bank) × Rule) y =>
      (!badTwo p.2.1 y.1 || incompatible p.1.1 p.2.2 y.2) &&
      p.1.2.all fun z => !badThree p.2.1 y.1 z.1 || incompatible p.1.1 p.2.2 (y.2 ++ z.2))
    px.snd' (bool_and' test2 scan3)
  let test1 := bool_or' (bool_not.comp (badOne_poly.comp x1.fst'))
    (incompatible_poly.comp (px.fst'.prod (x1.snd'.prod (const (encOut := G) []))))
  unfold checked
  exact allWithInput (snd G Rs) (bool_and' test1 scan2)

attribute [local irreducible] normalized choosePair rules checked in
theorem admitted_poly : ComputableInPolyTime (fun p : Nat × Rows => admitted p.1 p.2) (encPair U G) B := by
  let input := encPair U G
  let ctx := encPair input G
  let g := fst input G
  let K := snd input G
  let pinChoice := choosePair_poly.comp (g.fst'.prod K)
  let job := fst ctx P
  let ready := (unary_to_binary.comp job.fst'.fst').prod ((snd ctx P).prod job.snd')
  let decide_ := checked_poly.comp (job.fst'.snd'.prod (rules_poly.comp ready))
  let search := optionElimWithInput
    (body := fun (p : (Nat × Rows) × Rows) labels => checked p.1.2 (rules p.1.1 labels p.2))
    pinChoice (const (encOut := B) false) decide_
  unfold admitted
  exact search.comp (id'.prod normalized_poly)

attribute [local irreducible] board admitted XORSAT.solve in
theorem attempt_poly : ComputableInPolyTime attempt S O := by
  let f := snd G F
  let g := fst G F
  let k := (length_list BatchBinary.encRow).comp f
  let shape := f.decide_eq' (board_poly.comp k)
  let here := admitted_poly.comp (k.prod g)
  let verdict := (optionSome B).comp (XORSAT.computableInPolyTime_solve.comp g)
  unfold attempt
  simpa only [decide_eq_true_eq,Function.comp_apply] using (shape.ite (here.ite' verdict (const none)) (const none))

theorem solveMixed_poly (cap : Nat) : ComputableInPolyTime (solveMixed cap) S O :=
  BinaryTorsoPath.Mixed.orElse_poly attempt_poly (ParityHub.solveMixed_poly cap)

theorem solveMixed_retains {cap : Nat} {s : State} {b : Bool} (old : ParityHub.solveMixed cap s = some b) :
    solveMixed cap s = some b := by
  unfold solveMixed
  cases h : attempt s with
  | none => exact old
  | some c =>
    have eq := Bool.eq_iff_iff.mpr ((attempt_exact h).trans (ParityHub.solveMixed_exact old).symm)
    exact congrArg some eq

def tryCNF (cap : Nat) (f : CNF Nat) : Option Bool := solveMixed cap (image f)

theorem tryCNF_exact {cap : Nat} {f : CNF Nat} {b : Bool} (out : tryCNF cap f = some b) :
    b = true ↔ f ∈ ThreeSAT := (solveMixed_exact out).trans (image_exact f)

theorem tryCNF_poly (cap : Nat) : ComputableInPolyTime (tryCNF cap) F O :=
  (solveMixed_poly cap).comp image_poly

#print axioms choosePair_poly
#print axioms rules_poly
#print axioms checked_poly
#print axioms admitted_poly
#print axioms solveMixed_poly
#print axioms solveMixed_retains
#print axioms tryCNF_exact
#print axioms tryCNF_poly

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.ParityPair
