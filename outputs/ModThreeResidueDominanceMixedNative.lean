import ModThreeResidueDominanceMixed

namespace CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.BooleanHull.Products.Board.Dominance.Mixed

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ModThreeDense
open ModThreeDense (F)
open ModThreeDense.MixedMasks (encProblem)

set_option maxHeartbeats 9500000
set_option maxRecDepth 23500
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev N := encNat
private abbrev E := encElem
private abbrev V := encSum N (encPair B (encPair N N))
private abbrev VS := encList V
private abbrev T := encPair V E
private abbrev R := encPair (encList T) E
private abbrev RS := encList R
private abbrev L := encPair V B
private abbrev C := encList L
private abbrev CN := encList C
private abbrev L' := encPair N B
private abbrev C' := encList L'
private abbrev CN' := encList C'
private abbrev I := Dominance.encInput

private theorem labels_poly : ComputableInPolyTime labels I VS := by
  have affine : ComputableInPolyTime (fun q : Dominance.Input => q.1.flatMap fun r => r.1.map Prod.fst)
      I VS :=
    flatMapWithInput (f := fun (_ : Dominance.Input) r => r.1.map Prod.fst)
      (fst RS CN) ((map (fst V E)).comp (snd I R).fst')
  have raw : ComputableInPolyTime (fun q : Dominance.Input => q.2.flatMap (List.map Prod.fst)) I VS :=
    flatMapWithInput (f := fun (_ : Dominance.Input) (r : Clause Name) => r.map Prod.fst)
      (snd RS CN) ((map (fst V B)).comp (snd I C))
  have binary : ComputableInPolyTime (fun q : Dominance.Input => q.2.vars) I VS :=
    raw.of_enc_eq (fun q => by rw [CNF.vars,List.map_flatten,List.flatMap_def])
  exact (CanonicalResidual.AutarkyProfile.dedup_poly V).comp (listAppend' affine binary)

private theorem coefficient_poly :
    ComputableInPolyTime (fun p : Dominance.Equation × Name => coefficient p.1 p.2) (encPair R V) E := by
  let q := encPair R V
  let item := snd q T
  let key := (fst q T).snd'
  let write := (beq item.fst' key).ite item.snd' (const 0)
  have terms := mapWithInput
    (f := fun (p : Dominance.Equation × Name) t => if t.1 == p.2 then t.2 else 0)
    (fst R V).fst' write
  exact Contract.sum_poly.comp terms

private theorem row_poly :
    ComputableInPolyTime (fun p : List Name × Dominance.Equation => dense p.1 p.2)
      (encPair VS R) encRow := by
  let j := fst (encPair VS R) V
  let v := snd (encPair VS R) V
  have coeffs := mapWithInput (f := fun (p : List Name × Dominance.Equation) v => coefficient p.2 v)
    (fst VS R) (coefficient_poly.comp (j.snd'.prod v))
  exact encRow_mk_polyTime coeffs (snd VS R).snd'

private theorem idx_agrees (vs : List Name) (v : Name) :
    @List.idxOf Name instBEqOfDecidableEq v vs = vs.idxOf v := by
  induction vs with
  | nil => rfl
  | cons w ws ih => simp only [List.idxOf_cons,beq_iff_eq,ih]

private theorem relabel_clause_poly :
    ComputableInPolyTime (fun p : List Name × Clause Name => p.2.relabel p.1.idxOf)
      (encPair VS C) C' := by
  let q := fst (encPair VS C) L
  let l := snd (encPair VS C) L
  let ix := unary_to_binary.comp (idxOfWithInput q.fst' l.fst')
  have index : ComputableInPolyTime (fun p : (List Name × Clause Name) × Literal Name =>
      p.1.1.idxOf p.2.1) (encPair (encPair VS C) L) N :=
    ix.of_enc_eq (fun p => by simp only [Function.comp_apply,idx_agrees])
  have once : ComputableInPolyTime (fun p : (List Name × Clause Name) × Literal Name =>
      (p.1.1.idxOf p.2.1,p.2.2)) (encPair (encPair VS C) L) L' :=
    index.prod l.snd'
  exact mapWithInput (f := fun (p : List Name × Clause Name) (l : Literal Name) => (p.1.idxOf l.1,l.2))
    (snd VS C) once

theorem problem_poly : ComputableInPolyTime problem I encProblem := by
  let initial := encPair I VS
  let input := fst I VS
  let vs := snd I VS
  let srcR := fst initial R
  let srcC := fst initial C
  have eqns := mapWithInput (f := fun (p : Dominance.Input × List Name) r => dense p.2 r)
    input.fst' (row_poly.comp (srcR.snd'.prod (snd initial R)))
  have side := mapWithInput (f := fun (p : Dominance.Input × List Name) (c : Clause Name) => c.relabel p.2.idxOf)
    input.snd' (relabel_clause_poly.comp (srcC.snd'.prod (snd initial C)))
  exact ((encInput_mk_polyTime ((length_list V).comp vs) eqns).prod side).comp
    ((id' (encIn := I)).prod labels_poly)

theorem solve_poly : ComputableInPolyTime solve I (encOption B) :=
  ModThreeDense.MixedMasks.solve_poly.comp problem_poly

theorem solve_cells_poly :
    ComputableInPolyTime (fun cs : List Glue.Cell => solve (Dominance.compile cs))
      (encList Glue.encCell) (encOption B) :=
  solve_poly.comp Dominance.compile_poly

end CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.BooleanHull.Products.Board.Dominance.Mixed
