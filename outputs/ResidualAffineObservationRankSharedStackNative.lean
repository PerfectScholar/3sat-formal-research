import ResidualAffineObservationRankSharedStackBound

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Stack

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineClauseVolume (Query)

set_option maxHeartbeats 2000000
set_option maxRecDepth 15000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev U := encUnary
private abbrev Q := encQuery
private abbrev D := encList Q
private abbrev V := encVerdict
private abbrev R := encList V
private abbrev M := encMenus
private abbrev P := encPair (encList encNat) M
private abbrev F := encPair U Q
private abbrev T := encTask
private abbrev L := encList T
private abbrev S := encState
private abbrev J := encPair S M
private abbrev I := encPair S F
private abbrev A := encPair Q V

private def returnAnswer (p : State × Option Bool) : State :=
  (p.1.1.tail,p.2::p.1.2)

private theorem returnAnswer_poly : ComputableInPolyTime returnAnswer (encPair S V) S := by
  let s := fst S V
  exact ((listTail T).comp s.fst').prod (cons' (snd S V) s.snd')

private def finish (p : State × Menus) : State :=
  let qs := keys p.2
  let received := (p.1.2.take qs.length).reverse
  (p.1.1.tail,collectRows (qs.zip received) p.2 :: p.1.2.drop qs.length)

attribute [local irreducible] keys collectRows in
private theorem finish_poly : ComputableInPolyTime finish J S := by
  let todo := (listTail T).comp (fst S M).fst'
  let done := (fst S M).snd'
  let ms := snd S M
  let qs := keys_poly.comp ms
  let count := (length_list Q).comp qs
  let received := (listReverse V).comp (listTakeWithInput done count)
  have rows := (ComputableInPolyTime.zip Q V).comp (qs.prod received)
  let answer := collectRows_poly.comp (rows.prod ms)
  let keep := listDropWithInput done count
  exact todo.prod (cons' answer keep)

private def dispatch (p : (State × (Nat × Query)) × Plan) : State :=
  let s := p.1.1
  let fuel := p.1.2.1 - 1
  let ms := p.2.2
  ((keys ms).map (fun q => .inl (fuel,q)) ++ (.inr ms::s.1.tail),s.2)

attribute [local irreducible] keys in
private theorem dispatch_poly : ComputableInPolyTime dispatch (encPair I P) S := by
  let ctx := encPair I P
  let inp := fst I P
  let s := inp.fst'
  let ms := (snd I P).snd'
  let qs := keys_poly.comp ms
  let fuel := unary_sub' inp.snd'.fst' (const 1)
  have args := (fuel.comp (fst ctx Q)).prod (snd ctx Q)
  have visits := mapWithInput (f := fun (p : (State × (Nat × Query)) × Plan) q =>
      (Sum.inl (p.1.2.1-1,q) : Task)) qs ((sumInl F M).comp args)
  let joined := (sumInr F M).comp ms
  let tail := (listTail T).comp s.fst'
  exact (listAppend' visits (cons' joined tail)).prod s.snd'

private def onRefusal (k : Nat) (p : State × (Nat × Query)) : State :=
  (choose k p.2.2).elim (returnAnswer (p.1,none)) (fun plan => dispatch (p,plan))

attribute [local irreducible] choose dispatch returnAnswer in
private theorem onRefusal_poly (k : Nat) : ComputableInPolyTime (onRefusal k) I S :=
  optionElimWithInput (body := fun (p : State × (Nat × Query)) plan => dispatch (p,plan))
    ((choose_poly k).comp (snd S F).snd')
    (returnAnswer_poly.comp ((fst S F).prod (const none))) dispatch_poly

private def visit (k cap : Nat) (p : State × (Nat × Query)) : State :=
  let ans := Conditioned.solve k cap p.2.2
  if p.2.1 = 0 then returnAnswer (p.1,ans) else
    ans.elim (onRefusal k p) (fun b => returnAnswer (p.1,some b))

attribute [local irreducible] Conditioned.solve onRefusal returnAnswer in
private theorem visit_poly (k cap : Nat) : ComputableInPolyTime (visit k cap) I S := by
  let s := fst S F
  let fuel := (snd S F).fst'
  let ans := (Conditioned.solve_poly k cap).comp (snd S F).snd'
  let stop := returnAnswer_poly.comp (s.prod ans)
  let gave := (optionSome B).comp (snd I B)
  let state := (fst I B).fst'
  have again := optionElimWithInput (body := fun (p : State × (Nat × Query)) b =>
    returnAnswer (p.1,some b)) ans (onRefusal_poly k) (returnAnswer_poly.comp (state.prod gave))
  exact ((decide_eq' fuel (const (encOut := U) 0)).ite stop again).of_enc_eq (fun _ => by
    simp only [visit,Function.comp_apply,decide_eq_true_eq])

attribute [local irreducible] visit finish in
private theorem handle_poly (k cap : Nat) : ComputableInPolyTime
    (fun p : State × Task => p.2.elim (fun j => visit k cap (p.1,j)) (fun ms => finish (p.1,ms)))
      (encPair S T) S := by
  let inp := encPair S T
  let v := (visit_poly k cap).comp ((fst inp F).fst'.prod (snd inp F))
  let j := finish_poly.comp ((fst inp M).fst'.prod (snd inp M))
  exact sumElimWithInput (left := fun (p : State × Task) job => visit k cap (p.1,job))
    (right := fun p ms => finish (p.1,ms)) (snd S T) v j

attribute [local irreducible] choose Conditioned.solve collectRows keys in
theorem tick_poly (k cap : Nat) : ComputableInPolyTime (tick k cap) S S := by
  have first := listHead?WithInput (fst L R)
  apply (optionElimWithInput (body := fun (s : State) task =>
    task.elim (fun job => visit k cap (s,job)) (fun ms => finish (s,ms))) first id' (handle_poly k cap)).of_enc_eq
  intro s
  obtain ⟨tasks,replies⟩ := s
  cases tasks with
  | nil => rfl
  | cons t rest =>
    cases t with
    | inr ms => rfl
    | inl job =>
      obtain ⟨fuel,q⟩ := job
      cases fuel with
      | zero => rfl
      | succ fuel =>
        cases base : Conditioned.solve k cap q with
        | some b => simp [tick,visit,returnAnswer,base]
        | none => cases selected : choose k q <;>
            simp [tick,visit,onRefusal,returnAnswer,dispatch,base,selected]

end CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Stack