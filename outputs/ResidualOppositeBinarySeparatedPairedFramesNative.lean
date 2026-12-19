import ResidualOppositeBinarySeparatedPairedFrames
import ResidualOppositeBinarySeparatedRoundNative

namespace CanonicalResidual.OppositeBinaryBalance.Separated

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin.AffineDenialFusion (Query encQuery)
open Feedback (Target Pending catalogue catalogue_poly queryWith queryWith_poly)

set_option maxRecDepth 8500
set_option maxHeartbeats 2600000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev C := encCNF
private abbrev G := XORSAT.encoding
private abbrev Q := encQuery
private abbrev T := encPair (encPair N N) B
private abbrev K := encList T
private abbrev O := encOption K
private abbrev P := encPair Q Q
private abbrev Answer := encOption P

theorem advanceExterior_poly :
    ComputableInPolyTime (fun p : Query × Option Pending => advanceExterior p.1 p.2) (encPair Q O) O := by
  let accept := (optionSome K).comp outerRetain_poly
  let gate := (exteriorOpen_poly.comp (fst Q K)).ite accept (const none)
  let prepared := (queryWith_poly.prod (snd Q K))
  let step := gate.comp prepared
  let body := step.comp ((fst (encPair Q O) K).fst'.prod (snd (encPair Q O) K))
  apply (optionElimWithInput (body := fun (p : Query × Option Pending) pool =>
    advanceExterior p.1 (some pool)) (snd Q O) (const none) body).of_enc_eq
  rintro ⟨q, state⟩
  cases state <;> rfl

theorem completeExterior_poly : ComputableInPolyTime completeExterior Q O := by
  let cat := catalogue_poly.comp (snd G C)
  let init := (optionSome K).comp cat
  let fuel := unary_add' ((length_list T).comp cat) (const 1)
  have budget := cat.polyBounded_length.add (PolyBounded.const 1)
  have bounded (q : Query) (i : Nat) (_ : i ≤ (catalogue q.2).length + 1) :
      (O ((advanceExterior q)^[i] (some (catalogue q.2)))).length ≤ (K (catalogue q.2)).length + 1 := by
    cases stop : (advanceExterior q)^[i] (some (catalogue q.2)) with
    | none => simp [encOption_none]
    | some p =>
        have included := Feedback.iterate_sublist q (catalogue q.2) i
        rw [exterior_iterate_exact i stop] at included
        have bound := length_encList_sublist T included
        rw [encOption_some,List.length_cons]
        exact Nat.add_le_add_right bound 1
  exact iterateWith (step := advanceExterior) (id' (encIn := Q)) fuel init advanceExterior_poly budget bounded

private theorem phaseBase_poly (b : Bool) :
    ComputableInPolyTime (phaseBase b) Q Q :=
  (listAppend' (const (encOut := G) (localShell b).1) (fst G C)).prod
    (listAppend' (const (encOut := C) (localShell b).2) (snd G C))

theorem rebuildSnapshot_poly (b : Bool) :
    ComputableInPolyTime (rebuildSnapshot b) (encPair Q K) Q := by
  let base := (phaseBase_poly b).comp (fst Q K)
  let cat := catalogue_poly.comp base.snd'
  let wait := rebuildRound_poly.comp ((snd Q K).prod cat)
  exact queryWith_poly.comp (base.prod wait)

theorem pairedFrames_poly : ComputableInPolyTime pairedFrames C Answer := by
  let both := (rebuildSnapshot_poly false).prod (rebuildSnapshot_poly true)
  have someFrames := (optionSome P).comp both
  let run := optionElimWithInput (body := fun q p =>
    some (rebuildSnapshot false (q,p),rebuildSnapshot true (q,p)))
    completeExterior_poly (const none) someFrames
  apply (run.comp exteriorOnly_poly).of_enc_eq
  intro f
  unfold pairedFrames
  dsimp only [Function.comp_apply]
  cases completeExterior (exteriorOnly f) <;> rfl

theorem no_exterior_pairs_still_recovers_both : (pairedFrames []).isSome = true := by
  decide +kernel

theorem paired_frames_reject_empty_clause : pairedFrames [[]] = none := by
  decide +kernel

theorem exterior_equality_learned_once :
    completeExterior (exteriorOnly [[(0,false),(1,true)],[(1,false),(0,true)]]) =
      some [((5,6),true)] := by
  decide +kernel

end CanonicalResidual.OppositeBinaryBalance.Separated
