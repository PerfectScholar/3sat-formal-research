import ResidualNAEQuadraticSignedBalancePrivateSpectrumJointReach

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.JointReach

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1800000
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev N := encNat
private abbrev I := encIntBin
private abbrev Is := encList I
private abbrev B := encBool
abbrev encPoint := encPair I I
abbrev encColumn := encPair N encPoint
abbrev encColumns := encList encColumn
abbrev encPoints := encList encPoint
private abbrev P := encPoint
private abbrev Ps := encPoints
private abbrev C := encColumn
private abbrev Cs := encColumns
private abbrev Step := encPair (encPair Ps Ps) C

theorem plus_poly : ComputableInPolyTime (fun q : Point×Point=>plus q.1 q.2) (encPair P P) P := by
  let a := fst P P
  let b := snd P P
  exact (intBin_add' a.fst' b.fst').prod (intBin_add' a.snd' b.snd')

theorem minus_poly : ComputableInPolyTime (fun q : Point×Point=>minus q.1 q.2) (encPair P P) P := by
  let a := fst P P
  let b := snd P P
  exact (intBin_sub' a.fst' b.fst').prod (intBin_sub' a.snd' b.snd')

theorem box_poly : ComputableInPolyTime box U Ps := by
  let Q := encPair Is I
  let row := mapWithInput (f:=fun (q : List Int×Int) y=>(q.2,y)) (fst Is I) ((fst Q I).snd'.prod (snd Q I))
  let cross := flatMapWithInput (f:=fun (xs : List Int) x=>xs.map fun y=>(x,y)) (id' (encIn:=Is)) row
  exact cross.comp TallyProject.box_poly

theorem step_poly : ComputableInPolyTime (fun q : (List Point×List Point)×Column=>step q.1.1 q.1.2 q.2) Step Ps := by
  let ctx := fst Step P
  let domain := (fst (encPair Ps Ps) C).fst'
  let old := ctx.fst'.snd'
  let c := ctx.snd'.snd'
  let z := snd Step P
  let a := contains old (minus_poly.comp (z.prod c))
  let b := contains old (plus_poly.comp (z.prod c))
  exact filterWithInput (test:=fun (q : (List Point×List Point)×Column) z=>accepted q.1.2 q.2.2 z)
    domain (bool_or' a b)

theorem reach_poly : ComputableInPolyTime (fun q : Nat×Columns=>reach q.1 q.2) (encPair U Cs) Ps := by
  let S := encPair U Cs
  let domain := box_poly.comp (fst U Cs)
  let scan := (listReverse C).comp (snd U Cs)
  let inv (p : Nat×Columns) (_ : Columns) (acc : List Point) := acc=[(0,0)] ∨ acc.Sublist (box p.1)
  exact (foldlWith_spec (step:=step) domain scan (const (encIn:=S) (encOut:=Ps) [(0,0)]) step_poly inv
    (fun _=>Or.inl rfl) (fun _ _ _ _ _ _=>Or.inr List.filter_sublist)
    (size:=fun p=>(Ps [(0,0)]).length+(Ps (box p.1)).length)
    ((PolyBounded.const _).add domain.polyBounded_length)
    (by intro p _ acc _ h; rcases h with same|sub
        · rw [same]; exact Nat.le_add_right ..
        · exact (length_encList_sublist P sub).trans (Nat.le_add_left ..))).1

#print axioms box_poly
#print axioms step_poly
#print axioms reach_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.JointReach
