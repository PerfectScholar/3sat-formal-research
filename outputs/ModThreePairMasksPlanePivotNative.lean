import ModThreePairMasksPlanePivotLift
import ModThreePairMasksParallelPivotNative

namespace CanonicalResidual.ModThreeDense.PairMasks.PlanePivot

open Cslib.Logic.PL Turing.MultiTapeTM Cslib.Complexity ComputableInPolyTime
open Peel (owners erase)

private abbrev E := encElem
private abbrev W := encWord
private abbrev U := encUnary
private abbrev B := encBool
private abbrev P := encPair E E
private abbrev R := encPair P E
private abbrev Rs := encList R
private abbrev Vs := encPair W W
private abbrev S := encSystem
private abbrev Q := encPair U S
private abbrev J := encPair U Vs
private abbrev A := encPair J S

set_option maxHeartbeats 2600000
set_option maxRecDepth 18500
attribute [local irreducible] ComputableInPolyTime

private theorem passes_poly :
    ComputableInPolyTime (fun p : (List Rule × Point) × Bool => passes p.1.1 p.1.2 p.2)
      (encPair (encPair Rs P) B) B := by
  let I := encPair (encPair Rs P) B
  let x := fst I R
  let r := snd I R
  have test : ComputableInPolyTime (fun p : (Point × Bool) × Rule =>
      reading p.2 p.1.1 + bit p.1.2 != p.2.2) (encPair (encPair P B) R) B := .of_finite _
  exact allWithInput (test := fun (p : (List Rule × Point) × Bool) r =>
    reading r p.1.2 + bit p.2 != r.2)
    ((fst (encPair Rs P) B).fst') (test.comp ((x.fst'.snd'.prod x.snd').prod r))

private theorem admitted_poly :
    ComputableInPolyTime (fun p : List Rule × Point => admitted p.1 p.2) (encPair Rs P) B :=
  bool_or' (passes_poly.comp (id'.prod (const false))) (passes_poly.comp (id'.prod (const true)))

private theorem admissible_lines_poly :
    ComputableInPolyTime (fun rs : List Rule => safeLines (admitted rs)) Rs Rs := by
  have off (p : Point) : ComputableInPolyTime
      (fun t : List Rule × Rule => !on t.2 p || !admitted t.1 p) (encPair Rs R) B := by
    have outside : ComputableInPolyTime (fun r : Rule => !on r p) R B := .of_finite _
    exact bool_or' (outside.comp (snd Rs R))
      (bool_not.comp (admitted_poly.comp ((fst Rs R).prod (const p))))
  exact filterWithInput (test := fun (rs : List Rule) r => whollyForbidden (admitted rs) r)
    (const lines) (allConst points (fun p _ => off p))

private theorem line_coverage_poly :
    ComputableInPolyTime (fun p : List Rule × List Rule => covered (admitted p.1) p.2)
      (encPair Rs Rs) B := by
  let I := encPair Rs Rs
  refine allConst points (test := fun (p : List Rule × List Rule) t =>
    admitted p.1 t || p.2.any (on · t)) (fun t _ => ?_)
  let models := admitted_poly.comp ((fst Rs Rs).prod (const t))
  have onLine : ComputableInPolyTime (fun l : Rule => on l t) R B := .of_finite _
  let covered := anyWithInput (test := fun (_ : List Rule × List Rule) l => on l t)
    (snd Rs Rs) (onLine.comp (snd I R))
  exact bool_or' models covered

theorem project_poly : ComputableInPolyTime project Rs (encOption Rs) := by
  have empty : ComputableInPolyTime (fun rs : List Rule => points.all (fun p => !admitted rs p)) Rs B :=
    allConst points (fun p _ => bool_not.comp (admitted_poly.comp (id'.prod (const p))))
  let checked := line_coverage_poly.ite ((optionSome Rs).comp (snd Rs Rs)) (const none)
  exact empty.ite (const (some [((0,0),0)])) (checked.comp (id'.prod admissible_lines_poly))

private theorem tail_poly :
    ComputableInPolyTime (fun p : Nat × Row => tail p.1 p.2) (encPair U encRow) W :=
  listSetWithInput E ParallelPivot.scaled_poly (fst U encRow) (const 0)

private theorem combination_poly :
    ComputableInPolyTime (fun p : Basis × Point => combination p.1 p.2) (encPair Vs P) W := by
  let I := encPair Vs P
  let q := fst Vs P
  let entries := (zip E E).comp (q.fst'.prod q.snd')
  have op : ComputableInPolyTime (fun p : Point × (F × F) => p.1.1*p.2.1 + p.1.2*p.2.2)
      (encPair P (encPair E E)) E := .of_finite _
  let run := mapWithInput (f := fun (p : Basis × Point) z => p.2.1*z.1 + p.2.2*z.2)
    entries (op.comp ((fst I (encPair E E)).snd'.prod (snd I (encPair E E))))
  exact run.of_enc_eq (fun p => by
    simp only [combination,Function.comp_apply,List.map_zip_eq_zipWith]
    rfl)

private theorem pole_poly :
    ComputableInPolyTime (fun p : Nat × Row => ParallelPivot.pole p.1 p.2) (encPair U encRow) E := by
  let c := listGetDWithInput (rowCoeffs_poly.comp (snd U encRow)) (fst U encRow) 0
  have op : ComputableInPolyTime (fun p : F × F => p.1*(p.2+2)) (encPair E E) E := .of_finite _
  exact op.comp (c.prod (rowRhs_poly.comp (snd U encRow)))

private theorem labels_poly :
    ComputableInPolyTime (fun p : (Nat × Basis) × Row => labels p.1.1 p.1.2 p.2)
      (encPair J encRow) (encOption R) := by
  let args := encPair J encRow
  let pre := fst args P
  let v := fst J encRow
  let input := v.fst'.prod (snd J encRow)
  let desired := tail_poly.comp input
  let raw := combination_poly.comp (pre.fst'.snd'.prod (snd args P))
  let search := findWithInput (test := fun (p : (Nat × Basis) × Row) v => combination p.1.2 v == tail p.1.1 p.2)
    (const points) (beq raw (desired.comp pre))
  exact optionMapWithInput search ((snd args P).prod ((pole_poly.comp input).comp (fst args P)))

private theorem pack_poly :
    ComputableInPolyTime (fun p : (Nat × Basis) × System => pack p.1.1 p.1.2 p.2) A (encOption Rs) := by
  let opt := encOption R
  let opts := encList opt
  let data := mapWithInput (f := fun (p : (Nat × Basis) × System) r => labels p.1.1 p.1.2 r)
    (snd J S) (labels_poly.comp ((fst A encRow).fst'.prod (snd A encRow)))
  let test := allWithInput (test := fun (_ : List (Option Rule)) o => o.isSome) id' (optionIsSome (snd opts opt))
  let one := optionElimWithInput (body := fun (_ : List (Option Rule) × Option Rule) l => [l])
    (snd opts opt) (const []) (cons' (snd (encPair opts opt) R) (const []))
  let table := flatMapWithInput (f := fun (_ : List (Option Rule)) o => o.elim [] (fun l => [l])) id' one
  have agrees (ls : List (Option Rule)) :
      ls.flatMap (fun o => o.elim [] (fun l => [l])) = ls.filterMap id := by
    induction ls with
    | nil => rfl
    | cons l ls ih => cases l <;> simp [ih]
  exact ((test.ite ((optionSome Rs).comp table) (const none)).comp data).of_enc_eq
    (fun p => by simp [pack,agrees])

private theorem emit_poly :
    ComputableInPolyTime (fun p : Basis × Rule => emitRow p.1 p.2) (encPair Vs R) encRow := by
  let rule := snd Vs R
  have shift : ComputableInPolyTime (fun k : F => k - 2) E E := .of_finite _
  exact rowMk_poly.comp ((combination_poly.comp ((fst Vs R).prod rule.fst')).prod (shift.comp rule.snd'))

theorem lift_poly : ComputableInPolyTime (fun p : (Nat × Basis) × System => lift p.1.1 p.1.2 p.2)
    A (encOption S) := by
  let I := encPair A Rs
  let J' := encPair I Rs
  let expanded := mapWithInput
    (f := fun (p : (((Nat × Basis) × System) × List Rule) × List Rule) r => emitRow p.1.1.1.2 r)
    (snd I Rs) (emit_poly.comp ((fst J' R).fst'.fst'.fst'.snd'.prod (snd J' R)))
  let projected := optionMapWithInput
    (f := fun (p : ((Nat × Basis) × System) × List Rule) ls => ls.map (emitRow p.1.1.2))
    (project_poly.comp (snd A Rs)) expanded
  let run := optionElimWithInput (body := fun (p : (Nat × Basis) × System) ls =>
    (project ls).map (List.map (emitRow p.1.2))) pack_poly (const none) projected
  exact run.of_enc_eq (fun p => by cases e : pack p.1.1 p.1.2 p.2 <;> simp [lift,e])

private theorem multiples_poly :
    ComputableInPolyTime (fun p : List F × List F => multiples p.1 p.2) Vs B := by
  refine anyConst residues (test := fun (p : List F × List F) t => p.1.map (fun x => t*x) == p.2)
    (fun t _ => ?_)
  have mul : ComputableInPolyTime (fun x : F => t*x) E E := .of_finite _
  exact beq ((map mul).comp (fst W W)) (snd W W)

theorem basis_poly : ComputableInPolyTime (fun p : Nat × System => basis p.1 p.2) Q (encOption Vs) := by
  let Ws := encList W
  let C := encPair Ws W
  let tails := mapWithInput (f := fun (p : Nat × System) r => tail p.1 r)
    (snd U S) (tail_poly.comp ((fst Q encRow).fst'.prod (snd Q encRow)))
  have live : ComputableInPolyTime (fun v : List F => v.any (· != 0)) W B := by
    have t : ComputableInPolyTime (fun x : F => x != 0) E B := .of_finite _
    exact anyWithInput (test := fun (_ : List F) x => x != 0) id' (t.comp (snd W E))
  let first := findWithInput (test := fun (_ : List (List F)) v => v.any (· != 0))
    id' (live.comp (snd Ws W))
  let secondCheck := bool_not.comp (multiples_poly.comp ((fst C W).snd'.prod (snd C W)))
  let second := findWithInput (test := fun (p : List (List F) × List F) v => !multiples p.2 v)
    (fst Ws W) secondCheck
  let pair := optionMapWithInput (f := fun (p : List (List F) × List F) v => (p.2,v))
    second ((fst C W).snd'.prod (snd C W))
  let selected := optionElimWithInput (body := fun (vs : List (List F)) u =>
    (vs.find? (fun v => !multiples u v)).map (fun v => (u,v))) first (const none) pair
  exact (selected.comp tails).of_enc_eq (fun p => by
    unfold basis
    dsimp only [Function.comp_apply]
    cases h : (p.2.map (tail p.1)).find? (fun v => v.any (· != 0)) <;> simp_all)

theorem plan_poly : ComputableInPolyTime (fun p : System × Nat => plan p.1 p.2)
    (encPair S U) (encOption S) := by
  let K := encPair S U
  let C := encPair K Vs
  let outside := Peel.erase_poly
  let incident := Peel.owners_poly
  let j := (fst K Vs).snd'
  let q := snd K Vs
  let reduced := lift_poly.comp ((j.prod q).prod (incident.comp (fst K Vs)))
  let combined := listAppend' (outside.comp ((fst C S).fst')) (snd C S)
  let option := optionMapWithInput
    (f := fun (p : (System × Nat) × Basis) out => ParallelPivot.replace p.1.1 p.1.2 out)
    reduced combined
  let leading := basis_poly.comp ((snd S U).prod incident)
  let run := optionElimWithInput (body := fun (p : System × Nat) q =>
    (lift p.2 q (owners p.1 p.2)).map (ParallelPivot.replace p.1 p.2))
    leading (const none) option
  exact run.of_enc_eq (fun p => by cases h : basis p.2 (owners p.1 p.2) <;> simp [plan,h])

theorem choose_poly : ComputableInPolyTime (fun p : Nat × System => choose p.1 p.2) Q (encOption U) := by
  let run := plan_poly.comp ((fst Q U).snd'.prod (snd Q U))
  exact findWithInput (test := fun (p : Nat × System) j => (plan p.2 j).isSome)
    (unary_range' (fst U S)) (optionIsSome run)

theorem step_poly : ComputableInPolyTime (fun p : Nat × System => step p.1 p.2) Q S := by
  let run := plan_poly.comp ((fst Q U).snd'.prod (snd Q U))
  let result := optionElimWithInput (body := fun (p : Nat × System) j => (plan p.2 j).getD p.2)
    choose_poly (snd U S) (optionGetDWithInput run (fst Q U).snd')
  exact result.of_enc_eq (fun p => by
    cases e : choose p.1 p.2 <;> simp [step,e])

end CanonicalResidual.ModThreeDense.PairMasks.PlanePivot
