import ResidualLinearPacketSyndromeWedgePairFusion
import ResidualLinearPacketSyndromeWedgeClosureNative

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.PairFusion

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1900000
set_option maxRecDepth 11000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev E := encPair N N
private abbrev W := encPair N E
private abbrev Ws := encList W
private abbrev Q := encPair encBoard Ws
private abbrev I := encPair N B
private abbrev R := encPair I (encPair I I)
private abbrev Rs := encList R
private abbrev C := encPair W (encPair B B)
private abbrev Cs := encList C
private abbrev P := encPair E B
private abbrev O := encOption P

private theorem order12_poly : ComputableInPolyTime order12 R R := by
  let x := fst I (encPair I I)
  let y := (snd I (encPair I I)).fst'
  let z := (snd I (encPair I I)).snd'
  apply ((binary_le' x.fst' y.fst').ite id' (y.prod (x.prod z))).of_enc_eq
  intro r
  simp only [order12,swap12,decide_eq_true_eq]

private theorem order23_poly : ComputableInPolyTime order23 R R := by
  let x := fst I (encPair I I)
  let y := (snd I (encPair I I)).fst'
  let z := (snd I (encPair I I)).snd'
  apply ((binary_le' y.fst' z.fst').ite id' (x.prod (z.prod y))).of_enc_eq
  intro r
  simp only [order23,swap23,decide_eq_true_eq]

theorem normalize_poly : ComputableInPolyTime normalize R C := by
  let x := fst I (encPair I I)
  let y := (snd I (encPair I I)).fst'
  let z := (snd I (encPair I I)).snd'
  let w := x.fst'.prod (y.fst'.prod z.fst')
  let first := bool_xor.comp (x.snd'.prod y.snd')
  let second := bool_xor.comp (x.snd'.prod z.snd')
  exact (w.prod (first.prod second)).comp (order12_poly.comp (order23_poly.comp order12_poly))

theorem fuse_poly : ComputableInPolyTime (fun p : Tag × Tag => fuse p.1 p.2) (encPair C C) O := by
  let a := fst C C
  let b := snd C C
  let w := a.fst'
  let u := a.snd'
  let v := b.snd'
  let accepted := bool_and' (beq a.fst' b.fst') (bool_not.comp (beq u v))
  let first := (w.fst'.prod w.snd'.fst').prod (bool_not.comp u.fst')
  let second := (w.fst'.prod w.snd'.snd').prod (bool_not.comp u.snd')
  let last := (w.snd'.fst'.prod w.snd'.snd').prod (bool_not.comp (bool_xor.comp u))
  let pin := (beq u.fst' v.fst').ite first ((beq u.snd' v.snd').ite second last)
  exact accepted.ite ((optionSome P).comp pin) (const none)

private theorem oneScan_poly :
    ComputableInPolyTime (fun p : Tag × List Tag => oneScan p.1 p.2) (encPair C Cs) encBoard := by
  let env := encPair C Cs
  let choice := fuse_poly.comp ((fst env C).fst'.prod (snd env C))
  let output := optionElimWithInput (body := fun (_ : (Tag × List Tag) × Tag) p => [p])
    choice (const []) (cons' (snd (encPair env C) P) (const ([] : Board)))
  exact flatMapWithInput (f := fun (q : Tag × List Tag) b => (fuse q.1 b).toList)
    (snd C Cs) (output.of_enc_eq (fun q => by
      simp only [Function.comp_apply]
      cases fuse q.1.1 q.2 <;> rfl))

theorem pairs_poly : ComputableInPolyTime pairs Cs encBoard := by
  exact flatMapWithInput (f := fun (ts : List Tag) a => oneScan a ts) (id' (encIn := Cs))
    (oneScan_poly.comp ((snd Cs C).prod (fst Cs C)))

theorem learn_poly : ComputableInPolyTime learn Q encBoard :=
  (AutarkyProfile.dedup_poly P).comp (pairs_poly.comp
    ((AutarkyProfile.dedup_poly C).comp ((map normalize_poly).comp signatures_poly)))

private theorem add_poly : ComputableInPolyTime add Q Q :=
  (listAppend' (fst encBoard Ws) learn_poly).prod (snd encBoard Ws)

theorem prepare_poly : ComputableInPolyTime prepare Q Q :=
  Feedback.close_poly.comp (add_poly.comp Feedback.close_poly)

theorem solve_poly : ComputableInPolyTime solve Q (encOption B) :=
  attempt_poly.comp prepare_poly

attribute [local irreducible] solve menusFor in
theorem solveCNF_poly : ComputableInPolyTime solveCNF (encPair encCNF encBoard) (encOption B) := by
  unfold solveCNF Feedback.fromCNF
  let rows := (map fromMenu_poly).comp (menusFor_poly.comp (fst encCNF encBoard))
  exact solve_poly.comp ((snd encCNF encBoard).prod rows)

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.PairFusion
