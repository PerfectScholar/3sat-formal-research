import ResidualConditionalHornPairedLadderFuse
import ResidualConditionalHornFactoredFeedbackNative

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.PairedLadder.Fuse

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BinaryTorsoPath.Mixed (orElse_poly)

set_option maxRecDepth 19500
set_option maxHeartbeats 3300000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev U := encUnary
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev O := encOption B
private abbrev Q := encPair C (encPair R R)

private theorem name_poly (i : Nat) : ComputableInPolyTime (fun r => name r i) R N :=
  (listGetDWithInput (id' (encIn := R)) (const (encOut := U) i) ((0,false) : Lit)).fst'

attribute [local irreducible] name in
private theorem emit_poly : ComputableInPolyTime (fun p : Rows × Row × Row => emit p.1 p.2.1 p.2.2) Q C := by
  let f := (fst C (encPair R R))
  let u := (snd C (encPair R R)).fst'
  let v := (snd C (encPair R R)).snd'
  let s := (name_poly 0).comp u
  let t := (name_poly 2).comp u
  let x := (name_poly 1).comp u
  let y := (name_poly 1).comp v
  let lit {g : Rows × Row × Row → Nat} (value : ComputableInPolyTime g Q N) (b : Bool) :=
    value.prod (const (encOut := B) b)
  let guards {g : Rows × Row × Row → Nat} (z : ComputableInPolyTime g Q N) :=
    cons' (lit s false) (cons' (lit z false) (cons' (lit t true) (const [])))
  let cover := cons' (lit x true) (cons' (lit y true) (const []))
  let short := cons' (lit s false) (cons' (lit t true) (const []))
  let yes := cons' short (const [])
  exact ((bool_and' (bool_and' (beq u (guards x)) (beq v (guards y))) (contains f cover)).ite
    yes (const [])).of_enc_eq (fun p => by
      simp only [emit,demand,guarded,bridge,encCNF,Function.comp_apply]
      rfl)

attribute [local irreducible] emit in
theorem narrow_poly : ComputableInPolyTime narrowBoard C C := by
  let input := encPair C R
  let data := fst input R
  let request := data.fst'.prod (data.snd'.prod (snd input R))
  have middle : ComputableInPolyTime (fun p : Rows × Row => p.1.flatMap (fun v => emit p.1 p.2 v)) input C :=
    flatMapWithInput (f := fun (p : Rows × Row) v => emit p.1 p.2 v) (fst C R) (emit_poly.comp request)
  let extra := flatMapWithInput (f := fun (f : Rows) u => f.flatMap (fun v => emit f u v)) id' middle
  let short := filter (unary_le' (length_list L) (const 2))
  exact listAppend' short extra

attribute [local irreducible] narrowBoard in
theorem refute_poly : ComputableInPolyTime refute C O :=
  (TwoSAT.computableInPolyTime_solve.comp narrow_poly).ite (const none) (const (some false))

def solve (f : Rows) : Option Bool :=
  (refute f).orElse (fun _ => Factored.solve f)

theorem solve_exact {f : Rows} {b : Bool} (hit : solve f = some b) : b = true ↔ f ∈ ThreeSAT := by
  cases checked : refute f with
  | none => exact Factored.solve_exact (by simpa [solve,checked] using hit)
  | some c =>
    have cFalse : c = false := by
      unfold refute at checked
      split at checked
      · contradiction
      · exact (Option.some.inj checked).symm
    subst c
    have result : b = false := (Option.some.inj (by simpa [solve,checked] using hit)).symm
    subst b
    exact iff_of_false Bool.false_ne_true (fun member => refute_sound checked member.2)

attribute [local irreducible] refute Factored.solve in
theorem solve_poly : ComputableInPolyTime solve C O :=
  orElse_poly refute_poly Factored.solve_poly

theorem solves_family (n : Nat) : solve (raw n) = some false := by
  simp [solve,refutes_family]

#print axioms narrow_poly
#print axioms refute_poly
#print axioms solve_exact
#print axioms solve_poly
#print axioms solves_family

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.PairedLadder.Fuse
