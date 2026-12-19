import ResidualNonGrowingPivotTwoShared

namespace CanonicalResidual.NonGrowingPivot.Overlap.TwoShared

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 1900000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev P := encPair L L
private abbrev T := encPair P P
private abbrev J := encPair P T
private abbrev S := encPair J B
private abbrev A := encPair C J
private abbrev W := encPair C S
private abbrev H := encPair C N
private abbrev O := encOption S
private abbrev Is := encList U
private abbrev G := encPair H R
private abbrev D := encPair G Is

private theorem opposite_poly : ComputableInPolyTime (PropagationRepair.opposite (V := Nat)) L L :=
  (fst N B).prod (bool_not.comp (snd N B))

private theorem mirrored_poly : ComputableInPolyTime
    (fun p : Lit × (Lit × Lit) => mirrored p.1 p.2.1 p.2.2) (encPair L P) C := by
  let first := fst L P
  let next := snd L P
  let row := cons' first (cons' next.fst' (cons' next.snd' (const [])))
  exact cons' row (cons' ((map opposite_poly).comp row) (const []))

private theorem arm_poly : ComputableInPolyTime (fun p : Pair × Pair => arm p.1 p.2) T C := by
  let u := (fst P P).fst'
  let v := (fst P P).snd'
  let x := (snd P P).fst'
  let y := (snd P P).snd'
  have a := mirrored_poly.comp (u.prod (v.prod x))
  have b := mirrored_poly.comp (u.prod (v.prod y))
  have c := mirrored_poly.comp (u.prod (x.prod y))
  have d := mirrored_poly.comp (v.prod (x.prod y))
  exact listAppend' a (listAppend' (listAppend' b c) d)

private theorem bank_poly : ComputableInPolyTime bank J C := by
  let h := fst P T
  let p := snd P T
  exact listAppend' (arm_poly.comp (h.prod p.fst')) (arm_poly.comp (h.prod p.snd'))

private theorem equality_poly : ComputableInPolyTime equality J C := by
  let p := snd P T
  exact arm_poly.comp
    (p.fst'.prod ((opposite_poly.comp p.snd'.fst').prod (opposite_poly.comp p.snd'.snd')))

private theorem side_poly : ComputableInPolyTime side J C :=
  mirrored_poly.comp ((fst P T).snd'.prod (snd P T).fst')

private theorem summary_poly : ComputableInPolyTime summary S C := by
  let z := equality_poly.comp (fst J B)
  exact (snd J B).ite z (listAppend' (side_poly.comp (fst J B)) z)

private theorem interior_poly : ComputableInPolyTime interior S (encList N) := by
  let h := (fst J B).fst'
  let u := h.fst'.fst'
  let v := h.snd'.fst'
  exact (snd J B).ite (cons' u (cons' v (const []))) (cons' u (const []))

private theorem ports_poly : ComputableInPolyTime ports J R := by
  let q := snd P T
  exact cons' q.fst'.fst' (cons' q.fst'.snd' (cons' q.snd'.fst' (cons' q.snd'.snd' (const []))))

private theorem layout_poly : ComputableInPolyTime layout J B := by
  let h := fst P T
  let input := fst J L
  let l := (snd J L).fst'
  let differsU := bool_not.comp (beq l input.fst'.fst'.fst')
  let differsV := bool_not.comp (beq l input.fst'.snd'.fst')
  have clear := allWithInput (test := fun (q : Job) (l : Lit) =>
    l.1 != q.1.1.1 && l.1 != q.1.2.1) ports_poly (bool_and' differsU differsV)
  exact bool_and' (bool_not.comp (beq h.fst'.fst' h.snd'.fst')) clear

private theorem ready_poly : ComputableInPolyTime ready A B :=
  bool_and' (layout_poly.comp (snd C J))
    (covered_poly.comp ((fst C J).prod (bank_poly.comp (snd C J))))

private theorem claimed_poly : ComputableInPolyTime (fun p : Job × Clause Nat => claimed p.1 p.2)
    (encPair J R) B := by
  let row := cons' (snd J R) (const [])
  have test := covered_poly.comp ((bank_poly.comp (fst J R)).prod row)
  exact test.of_enc_eq (fun p => by simp [covered,claimed,Function.comp_apply])

private theorem kept_poly : ComputableInPolyTime (fun p : CNF Nat × Job => kept p.1 p.2) A C :=
  filterWithInput (fst C J) (bool_not.comp
    (claimed_poly.comp ((fst A R).snd'.prod (snd A R))))

private theorem privateCheck_poly : ComputableInPolyTime
    (fun p : CNF Nat × Choice => privateCheck p.1 p.2) W B := by
  let a := fst C S
  let c := snd C S
  let remaining := kept_poly.comp (a.prod c.fst')
  let i := interior_poly.comp ((fst W R).snd')
  let hit := anyWithInput (test := fun (p : (CNF Nat × Choice) × Clause Nat) (l : Lit) =>
    (interior p.1.2).contains l.1) (snd W R)
    (contains (i.comp (fst (encPair W R) L)) (snd (encPair W R) L).fst')
  exact allWithInput (test := fun (p : CNF Nat × Choice) r => !TwoTerminal.touches (interior p.2) r)
    remaining (bool_not.comp hit)

private theorem benefit_poly : ComputableInPolyTime (fun p : CNF Nat × Choice => benefit p.1 p.2) W B :=
  unary_lt' (unary_add' ((length_list R).comp (kept_poly.comp ((fst C S).prod (snd C S).fst')))
      ((length_list R).comp (summary_poly.comp (snd C S)))) ((length_list R).comp (fst C S))

private theorem acceptable_poly : ComputableInPolyTime (fun p : CNF Nat × Choice => acceptable p.1 p.2) W B :=
  bool_and' privateCheck_poly benefit_poly

private theorem offer_poly : ComputableInPolyTime offer A O := by
  let source := fst C J
  let q := snd C J
  let both := q.prod (const (encOut := B) true)
  let one := q.prod (const (encOut := B) false)
  let okBoth := acceptable_poly.comp (source.prod both)
  let okOne := acceptable_poly.comp (source.prod one)
  exact ready_poly.ite
    (okBoth.ite ((optionSome S).comp both) (okOne.ite ((optionSome S).comp one) (const none)))
    (const none)

private theorem rootRows_poly : ComputableInPolyTime rootRows H C :=
  filterWithInput (fst C N)
    (PureSweep.contains_poly.comp ((snd H R).prod ((fst H R).snd'.prod (const true))))

private theorem signature_poly : ComputableInPolyTime signature H R := by
  let notRoot := bool_not.comp (beq (snd (encPair C N) L).fst' (fst H L).snd')
  have flattenRows := (flatten L).comp rootRows_poly
  exact (AutarkyProfile.dedup_poly L).comp (filterWithInput flattenRows notRoot)

private theorem orderLiterals_poly : ComputableInPolyTime
    (fun p : List Lit × List Nat => orderLiterals p.1 p.2) (encPair R Is) R := by
  let element := (headD (encA := L) (encL := R) (0,false)).comp
    (listDropWithInput (fst R U) (snd R U))
  exact mapWithInput (snd R Is) (element.comp ((fst (encPair R Is) U).fst'.prod (snd (encPair R Is) U)))

private theorem form_poly : ComputableInPolyTime (fun p : Nat × List Lit => form p.1 p.2)
    (encPair N R) J := by
  let lit (k : Nat) := (headD (encA := L) (encL := R) (0,false)).comp
    (listDropWithInput (snd N R) (const (encOut := U) k))
  let root := (fst N R).prod (const (encOut := B) true)
  let left := (lit 1).prod (lit 2)
  let right := (lit 3).prod (lit 4)
  exact (root.prod (lit 0)).prod (left.prod right)

private theorem attempt_poly : ComputableInPolyTime attempt D O := by
  let ctx := fst G Is
  let rearrange := orderLiterals_poly.comp (ctx.snd'.prod (snd G Is))
  exact offer_poly.comp (ctx.fst'.fst'.prod (form_poly.comp (ctx.fst'.snd'.prod rearrange)))

private theorem chooseRoot_poly : ComputableInPolyTime chooseRoot H O := by
  have test : ComputableInPolyTime (fun p : RootInput × List Lit => p.2.length == 5) G B :=
    beq ((length_list L).comp (snd H R)) (const (encOut := U) 5)
  have trials := findSome_poly (offer := fun (p : RootInput × List Lit) pi => attempt (p,pi))
    (const (encIn := G) (encOut := encList Is) orders) attempt_poly
  exact (test.ite trials (const none)).comp (id'.prod signature_poly)

theorem pick_poly : ComputableInPolyTime pick C O :=
  findSome_poly (offer := fun (f : CNF Nat) n => chooseRoot (f,n))
    (CNF.computableInPolyTime_distinctVars N) chooseRoot_poly

theorem applyChoice_poly : ComputableInPolyTime (fun p : CNF Nat × Choice => applyChoice p.1 p.2) W C :=
  listAppend' (kept_poly.comp ((fst C S).prod (snd C S).fst')) (summary_poly.comp (snd C S))

theorem step_poly : ComputableInPolyTime step C C :=
  optionElimWithInput (body := applyChoice) pick_poly id' applyChoice_poly

def prepare (f : CNF Nat) : CNF Nat :=
  Overlap.saturate (step (normalize f))

attribute [local irreducible] Overlap.saturate normalize step in
theorem prepare_sat (f : CNF Nat) : (prepare f).Satisfiable ↔ f.Satisfiable :=
  (Overlap.saturate_sat _).trans ((step_sat _).trans (normalize_sat f))

attribute [local irreducible] Overlap.saturate normalize step in
theorem prepare_poly : ComputableInPolyTime prepare C C :=
  Overlap.saturate_poly.comp (step_poly.comp normalize_poly)

end CanonicalResidual.NonGrowingPivot.Overlap.TwoShared
