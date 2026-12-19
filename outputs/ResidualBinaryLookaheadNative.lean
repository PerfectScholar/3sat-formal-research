import ResidualBinaryLookahead

/-! Native fixed polynomial time for a complete pass over potential pivots. -/
namespace CanonicalResidual.BinaryLookahead

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open ComputableInPolyTime

private abbrev encAt := encPair encCNF encNat
private abbrev encResult := encOption encBool
private abbrev encAnswers := encPair encResult encResult

private theorem pin_poly (b : Bool) :
    ComputableInPolyTime (fun p : CNF Nat × Nat => pin p.1 p.2 b) encAt encCNF := by
  let encRow := BatchBinary.encRow
  have literal : ComputableInPolyTime (fun p : CNF Nat × Nat => (p.2,b)) encAt BatchBinary.encLit :=
    (snd encCNF encNat).prod (const b)
  have unit : ComputableInPolyTime (fun p : CNF Nat × Nat => [(p.2,b)]) encAt encRow :=
    cons' literal (const [])
  have rows : ComputableInPolyTime (fun p : CNF Nat × Nat => p.1) encAt encCNF := fst encCNF encNat
  change ComputableInPolyTime _ encAt (encList encRow) at rows ⊢
  exact cons' unit rows

private theorem phase_poly (b : Bool) :
    ComputableInPolyTime (fun p : CNF Nat × Nat => phase p.1 p.2 b) encAt encResult := by
  have h := LocalBinary.tryBinary_poly.comp (pin_poly b)
  exact h.of_enc_eq fun _ => rfl

private theorem combine_poly :
    ComputableInPolyTime (fun p : Option Bool × Option Bool => combine p.1 p.2) encAnswers encResult := by
  let a := fst encResult encResult
  let b := snd encResult encResult
  have model := bool_or.comp ((beq a (const (some true))).prod (beq b (const (some true))))
  have both := bool_and' (optionIsSome a) (optionIsSome b)
  have result := model.ite (const (encOut := encResult) (some true))
    (both.ite (const (some false)) (const none))
  exact result.of_enc_eq fun _ => rfl

theorem tryAt_poly :
    ComputableInPolyTime (fun p : CNF Nat × Nat => tryAt p.1 p.2) encAt encResult := by
  have h := combine_poly.comp ((phase_poly false).prod (phase_poly true))
  exact h.of_enc_eq fun _ => rfl

private theorem candidate_poly : ComputableInPolyTime candidate encCNF (encOption encNat) :=
  findWithInput (CNF.computableInPolyTime_vars encNat) (optionIsSome tryAt_poly)

private theorem scan_poly : ComputableInPolyTime scan encCNF encResult := by
  have keyed := (id' (encIn := encCNF)).prod (optionGetDWithInput candidate_poly (const 0))
  have result := (optionIsSome candidate_poly).ite (tryAt_poly.comp keyed) (const none)
  refine result.of_enc_eq fun f => ?_
  cases h : candidate f <;> simp [scan,h]

theorem tryLook_poly : ComputableInPolyTime tryLook encCNF encResult := by
  have test : ComputableInPolyTime widthTest encCNF encBool := by unfold widthTest; fun_prop
  exact test.ite scan_poly (const (some false))

end CanonicalResidual.BinaryLookahead

#print axioms CanonicalResidual.BinaryLookahead.tryLook_poly
