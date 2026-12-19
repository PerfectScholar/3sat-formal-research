import ResidualHornSharedProductFactoredTransversalTriangleOverlapPeel
import ResidualHornSharedProductFactoredTransversalTriangleCoverageNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.OverlapPeel

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Equations encEqn encSystem)
open AffineClauseVolume (Query encQuery deny_poly weight_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxRecDepth 19000
set_option maxHeartbeats 2000000
attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev G := encSystem
private abbrev R := BatchBinary.encRow
private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev D := encPair G R
private abbrev P := encPair D C
private abbrev Base := (Equations × Row) × CNF Nat
private abbrev Boards := encList G
private abbrev J := encPair R U
private abbrev S := encPair C N
private abbrev S? := encOption S
private abbrev O := encOption N

theorem entails_denial_poly :
    ComputableInPolyTime (fun p : Equations × Row => entailsDenial p.1 p.2) D B := by
  let ctx := fst D encEqn
  exact allWithInput (test := fun (p : Equations × Row) e => AffineWidthTwo.implies (p.1,e))
    (deny_poly.comp (snd G R)) (AffineWidthTwo.implies_poly.comp (ctx.fst'.prod (snd D encEqn)))

theorem overlap_boards_poly :
    ComputableInPolyTime (fun p : Base => overlapBoards p.1.1 p.1.2 p.2) P Boards := by
  let data := (fst P R).fst'
  let d := snd P R
  let together := deny_poly.comp (listAppend' data.snd' d)
  let board := listAppend' together data.fst'
  exact mapWithInput (f := fun (p : Base) r => AffineClauseVolume.deny (p.1.2 ++ r) ++ p.1.1)
    (snd D C) board

private theorem covers_all_poly :
    ComputableInPolyTime (fun p : List Equations × Row => coversAll p.1 p.2) (encPair Boards R) B := by
  let ctx := encPair Boards R
  exact allWithInput (test := fun (p : List Equations × Row) board => entailsDenial board p.2)
    (fst Boards R) (entails_denial_poly.comp ((snd ctx G).prod (fst ctx G).snd'))

attribute [local irreducible] overlapBoards coversAll in
theorem find_parent_poly :
    ComputableInPolyTime (fun p : Base => findParent p.1.1 p.1.2 p.2) P (encOption R) := by
  let input := encPair C Boards
  let query := (snd D C).prod overlap_boards_poly
  let test := covers_all_poly.comp ((fst input R).snd'.prod (snd input R))
  let next := findWithInput (test := fun (p : CNF Nat × List Equations) r => coversAll p.2 r)
    (fst C Boards) test
  exact (next.comp query).of_enc_eq (fun _ => by rw [findParent]; rfl)

attribute [local irreducible] findParent in
theorem charge_poly :
    ComputableInPolyTime (fun p : Base => charge p.1.1 p.1.2 p.2) P O := by
  let mass := (weight_poly 6).comp (fst D C)
  let left := (fst P R).fst'
  let together := listAppend' left.snd' (snd P R)
  let both := (weight_poly 6).comp (left.fst'.prod together)
  let delta := binary_sub' (mass.comp (fst P R)) both
  let empty := (listIsEmpty' R).comp (snd D C)
  exact empty.ite ((optionSome N).comp mass)
    (optionMapWithInput (f := fun (p : Base) r =>
      AffineClauseVolume.weight 6 p.1.1 p.1.2 - AffineClauseVolume.weight 6 p.1.1 (p.1.2 ++ r)) find_parent_poly delta)

private theorem offer_with_poly {pay : Charge}
    (payTime : ComputableInPolyTime (fun p : Base => pay p.1.1 p.1.2 p.2) P O) :
    ComputableInPolyTime (fun p : Query × (Row × Nat) => offerWith pay p.1.1 p.1.2 p.2)
      (encPair encQuery J) S? := by
  let q := fst encQuery J
  let r := snd encQuery J
  let front := listTakeWithInput q.snd' r.snd'
  let tail := listDropWithInput q.snd' (unary_succ.comp r.snd')
  let erase := (listAppend' front tail).of_enc_eq (g := fun p : Query × (Row × Nat) =>
    p.1.2.eraseIdx p.2.2) (fun _ => by rw [List.eraseIdx_eq_take_drop_succ]; rfl)
  let prepare := (q.fst'.prod r.fst').prod erase
  let found := optionMapWithInput (f := fun (p : Base) v => (p.2,v)) payTime
    ((fst P N).snd'.prod (snd P N))
  exact found.comp prepare

theorem choose_with_poly {pay : Charge}
    (payTime : ComputableInPolyTime (fun p : Base => pay p.1.1 p.1.2 p.2) P O) :
    ComputableInPolyTime (fun p : Query => chooseWith pay p.1 p.2) encQuery S? :=
  findSome_poly (offer := fun (p : Query) r => offerWith pay p.1 p.2 r)
    ((zipIdx R).comp (snd G C)) (offer_with_poly payTime)

theorem choose_poly :
    ComputableInPolyTime (fun p : Query => choose p.1 p.2) encQuery S? :=
  choose_with_poly charge_poly

private abbrev Step := encPair G S?
private abbrev Ready := encPair Step S

attribute [local irreducible] chooseWith in
theorem tick_with_poly {pay : Charge}
    (payTime : ComputableInPolyTime (fun p : Base => pay p.1.1 p.1.2 p.2) P O) :
    ComputableInPolyTime (fun p : Equations × Option State => tickWith pay p.1 p.2) Step S? := by
  let latest := snd Step S
  let data := (fst Step S).fst'.prod latest.fst'
  let chosen := (choose_with_poly payTime).comp data
  let finished := (listIsEmpty' R).comp latest.fst'
  let addend := snd Ready S
  let paid := (fst Ready S).snd'.snd'
  let advance := optionMapWithInput (f := fun (p : (Equations × Option State) × State) q =>
    (q.1,p.2.2+q.2)) chosen (addend.fst'.prod (binary_add' paid addend.snd'))
  let branch := finished.ite ((optionSome S).comp latest) advance
  exact (optionElimWithInput (body := fun (p : Equations × Option State) q =>
      if q.1.isEmpty then some q else (chooseWith pay p.1 q.1).map fun z => (z.1,q.2+z.2))
    (snd G S?) (const none) branch).of_enc_eq (fun p => by cases p.2 <;> rfl)

theorem tick_poly :
    ComputableInPolyTime (fun p : Equations × Option State => tick p.1 p.2) Step S? :=
  tick_with_poly charge_poly

private theorem tick_growth {pay : Charge} {cap : Nat} (maxCost : BoundedCharge cap pay)
    (F : Equations) (s : Option State) :
    (S? (tickWith pay F s)).length ≤ (S? s).length + ((encNat cap).length+1) := by
  cases s with
  | none => simp [tickWith]
  | some p =>
    by_cases nil_ : p.1 = []
    · simp [tickWith,nil_]
    · cases h : chooseWith pay F p.1 with
      | none => simp [tickWith,nil_,h,encOption_none,encOption_some]
      | some q =>
        have rows : (C q.1).length ≤ (C p.1).length := length_encList_sublist R (choose_with_sublist h).1
        obtain ⟨_,_,_,_,paid⟩ := choose_with_hit h
        have price := length_encNat_mono (maxCost paid)
        have add := length_encNat_add_le_add p.2 q.2
        simp only [tickWith,Option.bind_some,List.isEmpty_iff,nil_,ite_false,h,Option.map_some,
          S?,encOption_some,List.length_cons,S,N,length_encPair]
        omega

private abbrev Acc := encPair encQuery S?

attribute [local irreducible] tickWith in
theorem total_with_poly {pay : Charge} {cap : Nat} (maxCost : BoundedCharge cap pay)
    (payTime : ComputableInPolyTime (fun p : Base => pay p.1.1 p.1.2 p.2) P O) :
    ComputableInPolyTime (totalWith pay) encQuery O := by
  let init := (optionSome S).comp ((snd G C).prod (const (encOut := N) 0))
  have step : ComputableInPolyTime (fun p : (Query × Option State) × Row => tickWith pay p.1.1.1 p.1.2)
      (encPair Acc R) S? := by
    let p := fst Acc R
    exact (tick_with_poly payTime).comp (p.fst'.fst'.prod p.snd')
  have loop : ComputableInPolyTime (fun q : Query =>
      q.2.foldl (fun st _ => tickWith pay q.1 st) (some (q.2,0))) encQuery S? :=
    foldlWithInput_of_bounded_growth (encA := R) (encL := encList R) (encB := S?)
      (list := fun q : Query => q.2) (step := fun q st _ => tickWith pay q.1 st)
      (growth := fun _ => (encNat cap).length+1) init ⟨snd G C,step,inferInstance,inferInstance⟩
      ⟨PolyBounded.const _,fun q st _ _ => tick_growth maxCost q.1 st⟩
  let p := snd encQuery S
  let empty := (listIsEmpty' R).comp p.fst'
  let finish := empty.ite ((optionSome N).comp p.snd') (const none)
  exact (optionElimWithInput (body := fun (_ : Query) p => if p.1.isEmpty then some p.2 else none)
    loop (const none) finish).of_enc_eq (fun q => by
      unfold totalWith
      cases q.2.foldl (fun st _ => tickWith pay q.1 st) (some (q.2,0)) <;> rfl)

theorem total_poly : ComputableInPolyTime total encQuery O :=
  total_with_poly charge_weight_le charge_poly

attribute [local irreducible] XORSAT.solve AffineClauseVolume.fits totalWith in
theorem solve_poly : ComputableInPolyTime solve encQuery (encOption B) := by
  let live := XORSAT.computableInPolyTime_solve.comp (fst G C)
  let decode := binary_lt' (snd encQuery N) (const 64)
  let verdict := optionMapWithInput (f := fun (_ : Query) w => decide (w < 64)) total_poly decode
  let gated := AffineClauseVolume.fits_poly.ite verdict (const none)
  exact live.ite gated (const (some false))

attribute [local irreducible] solve Coverage.solveCNF in
theorem solve_cnf_poly : ComputableInPolyTime solveCNF C (encOption B) :=
  (BinaryTorsoPath.Mixed.orElse_poly (solve_poly.comp ((const (encOut := G) []).prod id'))
    Coverage.solve_cnf_poly).of_enc_eq (fun _ => by rw [solveCNF]; rfl)

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.OverlapPeel
