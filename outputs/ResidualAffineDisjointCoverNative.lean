import ResidualAffineDisjointCover
import ResidualAffineClauseLearningNative

namespace CanonicalResidual.PhaseJoin.AffineClauseVolume

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Equations encEqn encSystem)
open AffineClauseLearning (pin_poly)

abbrev encQuery := encPair encSystem encCNF
private abbrev encRow := BatchBinary.encRow
private abbrev encLit := BatchBinary.encLit
private abbrev encIndexed := encPair encRow encUnary

private theorem opposite_poly : ComputableInPolyTime opposite encLit encLit :=
  (fst encNat encBool).prod (bool_not.comp (snd encNat encBool))

theorem weight_poly (k : Nat) : ComputableInPolyTime (fun p : Equations × Clause Nat => weight k p.1 p.2)
    (encPair encSystem encRow) encNat := by
  let arg := encPair encSystem encRow
  let f := fst encSystem encRow
  let c := snd encSystem encRow
  let base := XORSAT.computableInPolyTime_solve.comp f
  induction k with
  | zero => exact base.ite (const 1) (const 0)
  | succ k ih =>
    let l := (headD (encA := encLit) (encL := encRow) (0,false)).comp c
    have tail := listDropWithInput c (const 1)
    have small := (decide_eq' ((length_list encLit).comp c) (const 0))
    have whenEmpty := base.ite (const (encOut := encNat) (2^(k+1))) (const 0)
    have whenLive := XORSAT.computableInPolyTime_solve.comp (cons' (pin_poly.comp l) f)
    have next := ih.comp ((cons' ((pin_poly.comp opposite_poly).comp l) f).prod tail)
    have choose := whenLive.ite next (binary_mul' (const 2) next)
    exact (small.ite whenEmpty choose).of_enc_eq (fun ⟨F,C⟩ => by cases C <;> rfl)

theorem deny_poly : ComputableInPolyTime deny encRow encSystem := map (pin_poly.comp opposite_poly)

theorem compatible_poly : ComputableInPolyTime compatibleDenials
    (encPair encSystem (encPair encRow encRow)) encBool := by
  let rows := snd encSystem (encPair encRow encRow)
  have union := listAppend' (listAppend' (deny_poly.comp rows.fst') (deny_poly.comp rows.snd'))
    (fst encSystem (encPair encRow encRow))
  exact XORSAT.computableInPolyTime_solve.comp union

private theorem againstTail_poly : ComputableInPolyTime againstTail (encPair encQuery encIndexed) encBool := by
  let arg := encPair encQuery encIndexed
  let p := fst encQuery encIndexed
  let i := snd encQuery encIndexed
  let ctx := fst arg encRow
  have tail := listDropWithInput p.snd' (unary_add' i.snd' (const 1))
  have query := ctx.fst'.fst'.prod (ctx.snd'.fst'.prod (snd arg encRow))
  exact allWithInput (test := fun (p : Query × (Clause Nat × Nat)) d => !compatibleDenials (p.1.1,(p.2.1,d)))
    tail (bool_not.comp (compatible_poly.comp query))

theorem partitioned_poly : ComputableInPolyTime partitioned encQuery encBool := by
  unfold partitioned
  exact allWithInput (test := fun (q : Query) i => againstTail (q,i))
    ((zipIdx encRow).comp (snd encSystem encCNF)) againstTail_poly

private theorem totalWeight_poly : ComputableInPolyTime totalWeight encQuery encNat := by
  let p := fst encQuery encRow
  have weights := mapWithInput (f := fun (q : Query) c => weight 3 q.1 c)
    (snd encSystem encCNF) ((weight_poly 3).comp (p.fst'.prod (snd encQuery encRow)))
  exact binary_sum.comp weights

theorem fits_poly : ComputableInPolyTime fits encQuery encBool := by
  unfold fits
  exact allWithInput (test := fun (_ : Query) c => decide (c.length ≤ 3)) (snd encSystem encCNF)
    (unary_le' ((length_list encLit).comp (snd encQuery encRow)) (const 3))

attribute [local irreducible] XORSAT.solve fits partitioned totalWeight

theorem solve_poly : ComputableInPolyTime solve encQuery (encOption encBool) := by
  have live := XORSAT.computableInPolyTime_solve.comp (fst encSystem encCNF)
  have cover := (optionSome encBool).comp (binary_lt' totalWeight_poly (const 8))
  have branch := (bool_and' fits_poly partitioned_poly).ite cover (const none)
  exact (live.ite branch (const (some false))).of_enc_eq (fun _ => rfl)

end CanonicalResidual.PhaseJoin.AffineClauseVolume

#print axioms CanonicalResidual.PhaseJoin.AffineClauseVolume.solve_poly
