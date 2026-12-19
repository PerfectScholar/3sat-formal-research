import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareFeedbackClosure

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Feedback

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Gram (Vector Weight)
open Direction (encVector)
set_option maxHeartbeats 2500000
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev N := encNat
private abbrev B := encBool
private abbrev I := encIntBin
private abbrev V := encVector
private abbrev Vs := encList V
private abbrev W := encPair N I
private abbrev Ns := encList N
private abbrev C := encPair Ns (encList (encList encRat))
private abbrev P := encPair N N
private abbrev Ps := encList P
private abbrev L := encPair N (encPair N B)
private abbrev O := encOption L
private abbrev R := encOption Vs
private abbrev H := encPair Ns C
private abbrev X := encPair C P

attribute [local irreducible] pairKey same opposite in
theorem read_link_poly : ComputableInPolyTime (fun p : Context×(Nat×Nat)=>readLink p.1 p.2.1 p.2.2) X (encOption B) := by
  let ctx := fst C P
  let key := pair_poly.comp (snd C P)
  let i := idxOfWithInput ctx.fst' key
  let j := idxOfWithInput ctx.fst' (const (encOut:=N) anchor)
  let data := ctx.snd'.prod (i.prod j)
  let eq := same_poly.comp data
  let opp := opposite_poly.comp data
  exact eq.ite (const (some false)) (opp.ite (const (some true)) (const none))

theorem candidates_poly : ComputableInPolyTime candidates Ns Ps := by
  let ctx := fst Ns N
  let x := snd Ns N
  let row := mapWithInput (f:=fun (p : List Nat×Nat) y=>(p.2,y)) ctx
    ((fst (encPair Ns N) N).snd'.prod (snd (encPair Ns N) N))
  exact flatMapWithInput (encB:=P) (f:=fun (ns : List Nat) x=>ns.map fun y=>(x,y)) id' row

attribute [local irreducible] candidates readLink in
theorem choose_link_poly : ComputableInPolyTime (fun p : List Nat×Context=>chooseLink p.1 p.2) H O := by
  let ctx := fst H P
  let p := snd H P
  let report := read_link_poly.comp (ctx.snd'.prod p)
  let test := bool_and' (bool_not.comp (beq p.fst' p.snd')) (optionIsSome report)
  let chosen := findWithInput (test:=fun (c : List Nat×Context) (p : Nat×Nat)=>p.1 != p.2 && (readLink c.2 p.1 p.2).isSome)
    (candidates_poly.comp (fst Ns C)) test
  let key := (fst (encPair H P) B).snd'
  let bit := snd (encPair H P) B
  let answer := optionMapWithInput (f:=fun (c : (List Nat×Context)×(Nat×Nat)) flip=>(c.2.1,c.2.2,flip))
    report (key.fst'.prod (key.snd'.prod bit))
  apply (optionElimWithInput (body:=fun (c : List Nat×Context) p=>
    (readLink c.2 p.1 p.2).map fun flip=>(p.1,p.2,flip)) chosen (const (encOut:=O) none) answer).of_enc_eq
  intro c
  cases h : (candidates c.1).find? (fun p=>p.1 != p.2 && (readLink c.2 p.1 p.2).isSome) <;> simp [chooseLink,h]

theorem rename_poly : ComputableInPolyTime (fun p : Link×Weight=>rename p.1 p.2) (encPair L W) W := by
  let link := fst L W
  let w := snd L W
  let sign := link.snd'.snd'.ite (intBin_neg.comp w.snd') w.snd'
  let moved := link.snd'.fst'.prod sign
  exact ((beq w.fst' link.fst').ite moved w).of_enc_eq (fun p=>by simp [rename])

attribute [local irreducible] rename canonical in
theorem merge_row_poly : ComputableInPolyTime (fun p : Link×Vector=>mergeRow p.1 p.2) (encPair L V) V := by
  let link := (fst (encPair L V) W).fst'
  let w := snd (encPair L V) W
  let rewritten := mapWithInput (f:=fun (p : Link×Vector) w=>rename p.1 w) (snd L V)
    (rename_poly.comp (link.prod w))
  exact canonical_poly.comp rewritten

attribute [local irreducible] mergeRow in
theorem merge_system_poly : ComputableInPolyTime (fun p : Link×System=>mergeSystem p.1 p.2) (encPair L Vs) Vs :=
  mapWithInput (f:=fun (p : Link×System) v=>mergeRow p.1 v) (snd L Vs)
    (merge_row_poly.comp ((fst (encPair L Vs) V).fst'.prod (snd (encPair L Vs) V)))

attribute [local irreducible] Kernel.prepare liftSystem bad chooseLink mergeSystem in
theorem step_poly : ComputableInPolyTime step Vs R := by
  let stage := (id' (encIn:=Vs)).prod (Kernel.prepare_poly.comp lift_poly)
  let ctx := snd Vs C
  let reject := bad_poly.comp (ctx.snd'.prod ((length_list N).comp ctx.fst'))
  let choice := choose_link_poly.comp ((names_poly.comp (fst Vs C)).prod ctx)
  let fallback := (optionSome Vs).comp (fst Vs C)
  let link := snd (encPair Vs C) L
  let source := (fst (encPair Vs C) L).fst'
  let accept := (optionSome Vs).comp (merge_system_poly.comp (link.prod source))
  let branch := optionElimWithInput (body:=fun (p : System×Context) link=>some (mergeSystem link p.1)) choice fallback accept
  apply ((reject.ite (const (encOut:=R) none) branch).comp stage).of_enc_eq
  intro vs
  cases h : chooseLink (names vs) (Kernel.prepare (liftSystem vs)) <;> simp [step,h]

attribute [local irreducible] step in
theorem tick_poly : ComputableInPolyTime tick R R := by
  apply (optionElimWithInput (body:=fun (_ : Option System) vs=>step vs)
    (id' (encIn:=R)) (const (encOut:=R) none)
    (step_poly.comp (snd R Vs))).of_enc_eq
  intro s
  cases s <;> rfl

#print axioms read_link_poly
#print axioms choose_link_poly
#print axioms merge_system_poly
#print axioms step_poly
#print axioms tick_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Feedback

