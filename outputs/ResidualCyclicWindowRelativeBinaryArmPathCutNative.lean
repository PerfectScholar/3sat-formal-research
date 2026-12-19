
import ResidualCyclicWindowRelativeBinaryArmPathCut

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.UniformPath.PathCut

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open AffineAbsorption (State)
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
private abbrev I := encPair U U
private abbrev Dir := encPair U B
private abbrev Cut := encPair U Dir
private abbrev Scan := encPair U G

private theorem wire_poly : ComputableInPolyTime
    (fun p : Nat × (Nat × Nat) => wire p.1 p.2.1 p.2.2) (encPair N (encPair N N)) E := by
  let k := fst N (encPair N N)
  let q := snd N (encPair N N)
  let leftEnd := binary_add' k q.fst'
  let rightEnd := binary_add' k (binary_add' q.fst' (const (encOut := N) 1))
  let aux := binary_add' k q.snd'
  unfold wire
  exact encAffineEquation_mk_polyTime N (cons' leftEnd (cons' rightEnd (cons' aux (const (encOut := Ns) []))))
    (const true)

private theorem differ_poly : ComputableInPolyTime
    (fun p : Nat × Nat => differ p.1 p.2) (encPair N N) E := by
  let k := fst N N
  let m := snd N N
  let last := binary_add' k (binary_add' m (const (encOut := N) 1))
  unfold differ
  exact encAffineEquation_mk_polyTime N (cons' k (cons' last (const (encOut := Ns) []))) (const true)

private theorem pin_false_poly : ComputableInPolyTime (fun v : Nat => pin v false) N E := by
  unfold pin
  exact encAffineEquation_mk_polyTime N (cons' id' (const (encOut := Ns) [])) (const false)

private theorem slot_poly (j : Nat) :
    ComputableInPolyTime (fun p : Nat × Nat => slot p.1 p.2 j) I N := by
  let a := unary_to_binary.comp (start_poly.comp (fst U U))
  let b := unary_to_binary.comp (snd U U)
  unfold slot
  exact binary_add' (binary_add' a (binary_mul' (const (encOut := N) 3) b)) (const j)

attribute [local irreducible] slot in
private theorem linkGuards_poly : ComputableInPolyTime
    (fun p : Nat × Nat => linkGuards p.1 p.2) I Ns := by
  let m := fst U U
  let i := snd U U
  let empty := const (encIn := I) (encOut := Ns) ([] : List Nat)
  let yes := cons' (slot_poly 0) (cons' (slot_poly 1) (cons' (slot_poly 2) empty))
  let no := cons' ((slot_poly 0).comp (m.prod m)) empty
  unfold linkGuards pad
  simpa only [Function.comp_apply, decide_eq_true_eq] using ((unary_lt' i m).ite yes no)

attribute [local irreducible] wire differ size linkGuards in
theorem wires_poly : ComputableInPolyTime wires U G := by
  let k := unary_to_binary.comp size_poly
  let ends := differ_poly.comp (k.prod unary_to_binary)
  let links := range.comp (unary_add' (id' (encIn := U)) (const 1))
  let inLink := fst I N
  let name := snd I N
  let one := wire_poly.comp ((k.comp inLink.fst').prod ((unary_to_binary.comp inLink.snd').prod name))
  let each := mapWithInput (f := fun (p : Nat × Nat) v => wire (size p.1) p.2 v) linkGuards_poly one
  let all := flatMapWithInput (f := fun (m : Nat) i => (linkGuards m i).map (wire (size m) i)) links each
  unfold wires
  exact cons' ends all

attribute [local irreducible] targetNames size in
theorem outsideRow_poly : ComputableInPolyTime
    (fun p : Nat × AffineEquation Nat => outsideRow p.1 p.2) (encPair U E) B := by
  let q := encPair U E
  let p := fst q N
  let v := snd q N
  let vars := encAffineEquation_vars_polyTime N (snd U E)
  let names := targetNames_poly.comp (size_poly.comp p.fst')
  unfold outsideRow
  exact allWithInput (test := fun (p : Nat × AffineEquation Nat) v =>
    !(targetNames (size p.1)).contains v) vars (bool_not.comp (contains names v))

attribute [local irreducible] outsideRow in
theorem exterior_poly : ComputableInPolyTime (fun p : Nat × Rows => exterior p.1 p.2) Scan G := by
  let p := fst Scan E
  let e := snd Scan E
  unfold exterior
  exact filterWithInput (test := fun (p : Nat × Rows) e => outsideRow p.1 e)
    (snd U G) (outsideRow_poly.comp (p.fst'.prod e))

private theorem hasRow_poly : ComputableInPolyTime
    (fun p : Rows × AffineEquation Nat => hasRow p.1 p.2) (encPair G E) B := by
  let p := fst (encPair G E) E
  let q := snd (encPair G E) E
  unfold hasRow
  exact anyWithInput (test := fun (p : Rows × AffineEquation Nat) r => decide (p.2 = r))
    (fst G E) (p.snd'.decide_eq' q)

attribute [local irreducible] wires outsideRow hasRow in
theorem recognized_poly : ComputableInPolyTime (fun p : Nat × Rows => recognized p.1 p.2) Scan B := by
  let pre := encPair Scan G
  let p := fst Scan G
  let known := snd Scan G
  let arg := fst pre E
  let e := snd pre E
  let present := hasRow_poly.comp (arg.fst'.snd'.prod e)
  let required := allWithInput (test := fun (p : (Nat × Rows) × Rows) e => hasRow p.1.2 e) known present
  let affine := outsideRow_poly.comp (arg.fst'.fst'.prod e)
  let expected := hasRow_poly.comp (arg.snd'.prod e)
  let allowed := allWithInput (test := fun (p : (Nat × Rows) × Rows) e =>
    outsideRow p.1.1 e || hasRow p.2 e) p.snd' (bool_or' affine expected)
  unfold recognized
  exact (bool_and' required allowed).comp (id'.prod (wires_poly.comp (fst U G)))

attribute [local irreducible] start in
private theorem side_poly : ComputableInPolyTime
    (fun p : Nat × (Nat × Bool) => side p.1 p.2.1 p.2.2) Cut Ns := by
  let m := fst U Dir
  let arg := fst Cut U
  let v := snd Cut U
  let i := arg.snd'.fst'
  let r := arg.snd'.snd'
  let left := bool_not.comp (unary_lt' i v)
  let right := unary_lt' i v
  have keep : ComputableInPolyTime
      (fun p : (Nat × (Nat × Bool)) × Nat => if p.1.2.2 then decide (p.1.2.1 < p.2)
        else decide (p.2 ≤ p.1.2.1)) (encPair Cut U) B := by
    exact (r.ite right left).of_enc_eq (fun p => by
      cases p.1.2.2 <;> simp [Function.comp_apply, ← _root_.decide_not])
  let scan := filterWithInput (test := fun (p : Nat × (Nat × Bool)) v =>
    if p.2.2 then decide (p.2.1 < v) else decide (v ≤ p.2.1)) (range.comp (start_poly.comp m)) keep
  have result := (map unary_to_binary).comp scan
  exact result.of_enc_eq (fun p => by simp [side])

attribute [local irreducible] linkGuards side pin in
theorem cutPins_poly : ComputableInPolyTime
    (fun p : Nat × (Nat × Bool) => cutPins p.1 p.2.1 p.2.2) Cut G := by
  let earlier := linkGuards_poly.comp ((fst U Dir).prod (snd U Dir).fst')
  unfold cutPins
  exact (map pin_false_poly).comp (listAppend' earlier side_poly)

private theorem candidates_poly : ComputableInPolyTime candidates U (encList Dir) := by
  let a := id' (encIn := U)
  let no := a.prod (const (encOut := B) false)
  let yes := a.prod (const (encOut := B) true)
  let pairs := cons' no (cons' yes (const (encOut := encList Dir) []))
  unfold candidates
  exact flatMapWithInput (f := fun (_ : Nat) i => [(i, false), (i, true)])
    (range.comp (unary_add' a (const 1))) (pairs.comp (snd U U))

attribute [local irreducible] exterior candidates cutPins XORSAT.solve in
theorem tryCuts_poly : ComputableInPolyTime (fun p : Nat × Rows => tryCuts p.1 p.2) Scan B := by
  let p := fst Scan Dir
  let i := snd Scan Dir
  let rows := cutPins_poly.comp (p.fst'.prod i)
  let query := XORSAT.computableInPolyTime_solve.comp (listAppend' p.snd' rows)
  let scan := anyWithInput (test := fun (p : Nat × Rows) (i,right) =>
    XORSAT.solve (p.2 ++ cutPins p.1 i right)) (candidates_poly.comp (fst U G)) query
  unfold tryCuts
  exact scan.comp ((fst U G).prod exterior_poly)

private theorem header_poly : ComputableInPolyTime header S U := by
  let n := (length_list BatchBinary.encRow).comp (snd G F)
  unfold header
  exact unary_div' (unary_sub' n (const 3)) (const 4)

attribute [local irreducible] header board size recognized tryCuts in
theorem attempt_poly : ComputableInPolyTime attempt S O := by
  let f := snd G F
  let g := fst G F
  let shape := f.decide_eq' (board_poly.comp (size_poly.comp header_poly))
  let inputs := header_poly.prod g
  let test := recognized_poly.comp inputs
  let answer := (optionSome B).comp (tryCuts_poly.comp inputs)
  unfold attempt
  simpa only [decide_eq_true_eq, Function.comp_apply] using ((bool_and' shape test).ite answer (const none))

theorem solveMixed_poly (cap : Nat) : ComputableInPolyTime (solveMixed cap) S O :=
  BinaryTorsoPath.Mixed.orElse_poly attempt_poly (ParityPair.solveMixed_poly cap)

theorem solveMixed_retains {cap : Nat} {s : State} {b : Bool}
    (old : ParityPair.solveMixed cap s = some b) : solveMixed cap s = some b := by
  unfold solveMixed
  cases h : attempt s with
  | none => exact old
  | some c =>
    have eq := Bool.eq_iff_iff.mpr ((attempt_exact h).trans (ParityPair.solveMixed_exact old).symm)
    exact congrArg some eq

#print axioms wires_poly
#print axioms outsideRow_poly
#print axioms exterior_poly
#print axioms recognized_poly
#print axioms cutPins_poly
#print axioms tryCuts_poly
#print axioms attempt_poly
#print axioms solveMixed_poly
#print axioms solveMixed_retains

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.UniformPath.PathCut
