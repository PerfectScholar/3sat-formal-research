import ResidualNAEQuadraticEnergyNative
import ResidualNAEQuadraticReduction

namespace CanonicalResidual.NAE.QuadraticStar

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1500000

private abbrev N := encNat
private abbrev U := encUnary
private abbrev I := encIntBin
private abbrev E := encRat
private abbrev B := encBool
private abbrev C := encCNF
private abbrev Ws := encList encCoupling
private abbrev S := encPair N I
private abbrev Ss := encList S
private abbrev D := encPair S S
private abbrev F := encPair D D

private def listQuad : Quadratic ↪ List ℚ where
  toFun q := [q.constant,q.xy,q.xz,q.xw,q.yz,q.yw,q.zw]
  inj' := by
    intro a b same
    cases a
    cases b
    simp only [List.cons.injEq, and_true] at same
    rcases same with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    rfl

abbrev encQuadratic : Quadratic ↪ List Bool := listQuad.trans (encList E)
abbrev encPatch := encPair F encQuadratic
abbrev encReduction := encPair Ws encPatch

private theorem touches_poly : ComputableInPolyTime (fun p : Nat × Coupling => touches p.1 p.2)
    (encPair N encCoupling) B := by
  let v := fst N encCoupling
  let e := snd N encCoupling
  let x := e.fst'.fst'
  let y := e.fst'.snd'
  exact bool_and' (bool_not.comp (beq x y)) (bool_or' (beq x v) (beq y v))

private theorem other_poly : ComputableInPolyTime (fun p : Nat × Coupling => other p.1 p.2)
    (encPair N encCoupling) N := by
  let v := fst N encCoupling
  let e := snd N encCoupling
  exact (beq e.fst'.fst' v).ite e.fst'.snd' e.fst'.fst'

private theorem spokes_poly : ComputableInPolyTime (fun p : Nat × List Coupling => spokes p.1 p.2)
    (encPair N Ws) Ss := by
  let J := encPair N Ws
  let z := fst J encCoupling
  let e := snd J encCoupling
  let input := z.fst'.prod e
  let incident := filterWithInput (test := fun (p : Nat × List Coupling) e => touches p.1 e)
    (snd N Ws) (touches_poly.comp input)
  have terms := mapWithInput (f := fun (p : Nat × List Coupling) (e : Coupling) => (other p.1 e,e.2))
    incident ((other_poly.comp input).prod e.snd')
  exact terms

theorem kept_poly : ComputableInPolyTime (fun p : Nat × List Coupling => kept p.1 p.2)
    (encPair N Ws) Ws := by
  let J := encPair N Ws
  let input := (fst J encCoupling).fst'.prod (snd J encCoupling)
  exact filterWithInput (test := fun (p : Nat × List Coupling) e => !(touches p.1 e))
    (snd N Ws) (bool_not.comp (touches_poly.comp input))

private theorem abs_poly : ComputableInPolyTime (fun q : ℚ => |q|) E E := by
  apply ((rat_lt' id' (const 0)).ite_decide rat_neg id').of_enc_eq
  intro x
  by_cases neg : x < 0
  · simp [neg,abs_of_neg neg]
  · simp [neg,abs_of_nonneg (le_of_not_gt neg)]

private theorem atFour_poly : ComputableInPolyTime atFour Ss F := by
  let read (k : Nat) := listGetDWithInput (id' (encIn := Ss)) (const (encOut := U) k) ((0,0) : Spoke)
  exact ((read 0).prod (read 1)).prod ((read 2).prod (read 3))

private theorem suitable_poly : ComputableInPolyTime suitable F B := by
  let x := rat_intCast.comp (fst D D).fst'.snd'
  let y := rat_intCast.comp (fst D D).snd'.snd'
  let z := rat_intCast.comp (snd D D).fst'.snd'
  let w := rat_intCast.comp (snd D D).snd'.snd'
  let bound := rat_add' (rat_add' (abs_poly.comp y) (abs_poly.comp z)) (abs_poly.comp w)
  exact rat_le' bound (abs_poly.comp x)

private theorem smallPatch_poly : ComputableInPolyTime smallPatch F encPatch := by
  let a := rat_intCast.comp (fst D D).fst'.snd'
  let b := rat_intCast.comp (fst D D).snd'.snd'
  let c := rat_intCast.comp (snd D D).fst'.snd'
  let r := abs_poly.comp (rat_add' (rat_add' a b) c)
  let s := abs_poly.comp (rat_sub' (rat_add' a b) c)
  let t := abs_poly.comp (rat_add' (rat_sub' a b) c)
  let u := abs_poly.comp (rat_sub' (rat_sub' a b) c)
  let q0 := rat_div' (rat_add' (rat_add' (rat_add' r s) t) u) (const 4)
  let q1 := rat_div' (rat_sub' (rat_sub' (rat_add' r s) t) u) (const 4)
  let q2 := rat_div' (rat_sub' (rat_add' (rat_sub' r s) t) u) (const 4)
  let q4 := rat_div' (rat_add' (rat_sub' (rat_sub' r s) t) u) (const 4)
  let row := cons' q0 (cons' q1 (cons' q2 (cons' (const 0) (cons' q4 (const [0,0])))))
  have coeff : ComputableInPolyTime (fun q : Four => (smallPatch q).2) F encQuadratic :=
    row.of_enc_eq (fun _ => rfl)
  exact id'.prod coeff

private theorem largePatch_poly : ComputableInPolyTime largePatch F encPatch := by
  let a := rat_intCast.comp (fst D D).fst'.snd'
  let b := rat_intCast.comp (fst D D).snd'.snd'
  let c := rat_intCast.comp (snd D D).fst'.snd'
  let d := rat_intCast.comp (snd D D).snd'.snd'
  let pos := cons' a (cons' b (cons' c (cons' d (const [0,0,0]))))
  let neg := cons' (rat_neg.comp a) (cons' (rat_neg.comp b) (cons' (rat_neg.comp c)
    (cons' (rat_neg.comp d) (const [0,0,0]))))
  have packed : ComputableInPolyTime (fun q : Four => if (q.1.1.2 : ℚ) < 0 then
      [-(q.1.1.2 : ℚ),-(q.1.2.2 : ℚ),-(q.2.1.2 : ℚ),-(q.2.2.2 : ℚ),0,0,0]
    else [(q.1.1.2 : ℚ),(q.1.2.2 : ℚ),(q.2.1.2 : ℚ),(q.2.2.2 : ℚ),0,0,0]) F (encList E) :=
    (rat_lt' a (const 0)).ite_decide neg pos
  have coeff : ComputableInPolyTime (fun q : Four => (largePatch q).2) F encQuadratic := by
    apply packed.of_enc_eq
    intro q
    apply congrArg (encList E)
    by_cases h : (q.1.1.2 : ℚ) < 0 <;> (simp [largePatch,dominantShape,listQuad,h]; rfl)
  exact id'.prod coeff

private theorem orders_poly : ComputableInPolyTime orders F (encList F) := by
  let p := (fst D D).fst'
  let r := (fst D D).snd'
  let s := (snd D D).fst'
  let t := (snd D D).snd'
  let second := (r.prod p).prod (s.prod t)
  let third := (s.prod r).prod (p.prod t)
  let fourth := (t.prod r).prod (s.prod p)
  exact cons' id' (cons' second (cons' third (cons' fourth (const []))))

private theorem locate_poly : ComputableInPolyTime locate Ss (encOption encPatch) := by
  let len := length_list S
  have short : ComputableInPolyTime (fun es : List Spoke => decide (es.length ≤ 3)) Ss B :=
    unary_le.comp (len.prod (const 3))
  have four : ComputableInPolyTime (fun es : List Spoke => decide (es.length = 4)) Ss B :=
    decide_eq' len (const 4)
  have sizes : ComputableInPolyTime (fun es : List Spoke => orders (atFour es)) Ss (encList F) :=
    orders_poly.comp atFour_poly
  have test : ComputableInPolyTime (fun p : List Spoke × Four => suitable p.2) (encPair Ss F) B :=
    suitable_poly.comp (snd Ss F)
  have find := findWithInput (test := fun (_ : List Spoke) (r : Four) => suitable r) sizes test
  have cb : ComputableInPolyTime (fun p : List Spoke × Four => largePatch p.2) (encPair Ss F) encPatch :=
    largePatch_poly.comp (snd Ss F)
  have found := optionMapWithInput (f := fun (_ : List Spoke) (r : Four) => largePatch r) find cb
  let small := (optionSome encPatch).comp (smallPatch_poly.comp atFour_poly)
  exact short.ite_decide small (four.ite_decide found (const none))

theorem reduce_poly : ComputableInPolyTime (fun p : Nat × List Coupling => reduce p.1 p.2)
    (encPair N Ws) (encOption encReduction) := by
  let J := encPair N Ws
  let query := locate_poly.comp spokes_poly
  have code := optionMapWithInput (f := fun (p : Nat × List Coupling) (q : Patch) => (kept p.1 p.2,q))
    query ((kept_poly.comp (fst J encPatch)).prod (snd J encPatch))
  exact code

theorem rawStep_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => rawStep p.1 p.2)
    (encPair C N) (encOption (encPair I encReduction)) := by
  let J := encPair C N
  let q := fst J encEnergy
  let e := snd J encEnergy
  let attempt := reduce_poly.comp (q.snd'.prod e.snd')
  let K := encPair J encEnergy
  have addFloor := optionMapWithInput (f := fun (q : (CNF Nat × Nat) × Energy) (r : Reduction) => (q.2.1,r))
    attempt (((fst K encReduction).snd'.fst').prod (snd K encReduction))
  have stages := optionElimWithInput (body := fun (p : CNF Nat × Nat) (e : Energy) =>
    (reduce p.2 e.2).map (fun r => (e.1,r))) (compile_poly.comp (fst C N)) (const none) addFloor
  apply stages.of_enc_eq
  intro p
  cases h : compile p.1 with
  | none => simp [rawStep,h]
  | some e =>
    simp [rawStep,h]
    cases reduce p.2 e.2 <;> rfl

#print axioms reduce_poly
#print axioms rawStep_poly

end CanonicalResidual.NAE.QuadraticStar
