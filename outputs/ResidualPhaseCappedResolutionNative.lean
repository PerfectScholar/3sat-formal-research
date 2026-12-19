import ResidualPhaseCappedResolution

namespace CanonicalResidual.PhaseJoin.Neighbourhood.Cap

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Sparse (Query encQuery leftNames resource resolve)

private abbrev encArg := encPair encUnary encSplit

theorem admissible_poly : ComputableInPolyTime (fun q : Nat × Query => admissible q.1 q.2)
    (encPair encUnary encQuery) encBool := by
  let p := snd encUnary encQuery
  have free := bool_not.comp (contains (Sparse.rightNames_poly.comp p.fst') p.snd')
  have candidate := Budget.resource_poly.comp (Sparse.resolve_poly.comp p)
  exact bool_and' free (unary_le' candidate (fst encUnary encQuery))

attribute [local irreducible] admissible Sparse.leftNames

theorem pick_poly : ComputableInPolyTime (fun q : Nat × Split => pick q.1 q.2) encArg (encOption encNat) := by
  let ctx := fst encArg encNat
  have sizes : ComputableInPolyTime (fun q : Nat × Split => leftNames q.2) encArg (encList encNat) :=
    Sparse.leftNames_poly.comp' (snd encUnary encSplit)
  have input : ComputableInPolyTime (fun q : (Nat × Split) × Nat => (q.1.1,(q.1.2,q.2)))
      (encPair encArg encNat) (encPair encUnary encQuery) :=
    ctx.fst'.prod (ctx.snd'.prod (snd encArg encNat))
  have test : ComputableInPolyTime (fun q : (Nat × Split) × Nat => admissible q.1.1 (q.1.2,q.2))
      (encPair encArg encNat) encBool := admissible_poly.comp' input
  change ComputableInPolyTime (fun q : Nat × Split => (leftNames q.2).find? (fun v => admissible q.1 (q.2,v)))
    encArg (encOption encNat)
  exact findWithInput (encIn := encArg) (encA := encNat)
    (list := fun q : Nat × Split => leftNames q.2)
    (test := fun (q : Nat × Split) v => admissible q.1 (q.2,v)) sizes test

attribute [local irreducible] pick

set_option maxHeartbeats 900000 in
theorem reduce_poly : ComputableInPolyTime (fun q : Nat × Split => reduce q.1 q.2) encArg encSplit := by
  let current := snd encUnary encSplit
  have applyPick := Sparse.resolve_poly.comp ((fst encArg encNat).snd'.prod (snd encArg encNat))
  exact optionElimWithInput (body := fun (q : Nat × Split) v => resolve (q.2,v)) pick_poly current applyPick

theorem allowance_poly : ComputableInPolyTime allowance encSplit encUnary :=
  unary_add' Budget.resource_poly (encoding_length encSplit)

attribute [local irreducible] reduce

set_option maxHeartbeats 1600000 in
theorem saturate_poly : ComputableInPolyTime (fun q : Nat × Split => saturate q.1 q.2) encArg encSplit := by
  let initial := snd encUnary encSplit
  let limit := fst encUnary encSplit
  let fuel := (length_list encNat).comp (Sparse.leftNames_poly.comp initial)
  let inv (q : Nat × Split) (_ : Nat) (now : Split) : Prop := resource now ≤ q.1 + resource q.2
  have size : PolyBounded (fun q : Nat × Split => (encArg q).length) (fun q => q.1 + resource q.2) := by
    have sum := (unary_add' limit (Budget.resource_poly.comp initial)).polyBounded_length
    simpa only [encUnary_apply,List.length_replicate,Function.comp_apply] using sum
  have start (q : Nat × Split) : inv q 0 q.2 := Nat.le_add_left ..
  have keep (q : Nat × Split) (i : Nat) (now : Split) (_ : i < (leftNames q.2).length)
      (h : inv q i now) : inv q (i+1) (reduce q.1 now) := by
    cases found : pick q.1 now with
    | none => simpa only [reduce,found,Option.elim_none] using h
    | some v =>
      have fits := (admissible_iff.mp (pick_spec found).2).2
      simp only [inv,reduce,found,Option.elim_some]
      exact fits.trans (Nat.le_add_right ..)
  have bytes (q : Nat × Split) (i : Nat) (now : Split) (_ : i ≤ (leftNames q.2).length)
      (h : inv q i now) : (encSplit now).length ≤ q.1 + resource q.2 := (Nat.le_add_right ..).trans h
  unfold saturate
  exact (iterateWith_spec (step := reduce) limit fuel initial reduce_poly inv start keep size bytes).1

attribute [local irreducible] saturate allowance Budget.prepare prepare

theorem prepare_poly : ComputableInPolyTime prepare encSplit encSplit := by
  have input : ComputableInPolyTime (fun s : Split => (allowance s,Budget.prepare s)) encSplit encArg :=
    allowance_poly.prod Budget.prepare_poly
  have machine : ComputableInPolyTime (fun s => saturate (allowance s) (Budget.prepare s)) encSplit encSplit :=
    ComputableInPolyTime.comp' (f := fun q : Nat × Split => saturate q.1 q.2)
      (g := fun s : Split => (allowance s,Budget.prepare s)) saturate_poly input
  exact machine.of_enc_eq (fun s => by rw [prepare])

end CanonicalResidual.PhaseJoin.Neighbourhood.Cap

#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.Cap.admissible_poly
#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.Cap.prepare_poly
