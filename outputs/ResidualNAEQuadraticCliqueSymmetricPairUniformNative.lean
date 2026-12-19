import ResidualNAEQuadraticCliqueSymmetricPairUniformEntry
import ResidualNAEQuadraticCliqueSymmetricPairUniformFrontierNative
import ResidualNAEQuadraticCliqueSymmetricPairUniformBankNative
import ResidualNAEQuadraticCliqueSymmetricPairJointNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.ExceptionSet.Joint.Uniform

open Cslib Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 445000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

private abbrev I := encIntBin
private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev K := encKey
private abbrev Ks := encKeys
private abbrev Ws := encList encCoupling
private abbrev D := encPair Ws Ks
private abbrev H := encPair D I
private abbrev V := encPair U D
private abbrev S := ExceptionSet.encState
private abbrev O := encOption Ks
private abbrev P := encOption B
private abbrev E := encEnergy
private abbrev X := List Coupling × List Key
private abbrev Prep := Nat × X
private abbrev RatesCode := encPair (encPair I I) (encPair I (encPair I I))
private abbrev M := encPair (encPair Ks Ks) RatesCode
private abbrev Cofactors := List Coupling × (List Key × List Key)
private abbrev C := encPair Ws (encPair Ks Ks)
private abbrev Source := (Nat × (X × Int)) × List Key
private abbrev R := encPair (encPair U H) Ks
private abbrev Base := encPair (encPair C I) U
private abbrev Summary := (Cofactors × (Model × Int)) × Nat
private abbrev T := encPair (encPair C (encPair M I)) U

theorem capacity_poly : ComputableInPolyTime capacity Ks U := by
  have n := unary_add' (length_list K) (const 1)
  exact (unary_pow 4).comp n

theorem choose_poly : ComputableInPolyTime (fun p : Prep => choose p.1 p.2.1 p.2.2) V O := by
  let E := encPair V S
  let input := fst V S
  let packedState := snd V S
  let b := unary_to_binary.comp input.fst'
  let lowerCount := (length_list Ks).comp packedState.snd'
  let lower := binary_lt' b (binary_pow' (const (encOut := N) 3) lowerCount)
  let packed := (flatten K).comp packedState.snd'
  let opt := explore_poly.comp input
  let picked := optionGetDWithInput opt.fst' packed
  let size := binary_pow' (const (encOut := N) 3) ((length_list K).comp picked)
  let take := ite_decide (binary_le' size b) ((optionSome Ks).comp picked) (const none)
  have run : ComputableInPolyTime (fun p : Prep × ExceptionSet.State =>
      if p.1.1 < 3^p.2.2.length then none else
        let pins := (explore p.1.1 p.1.2.1 p.1.2.2).1.getD p.2.2.flatten
        if 3^pins.length ≤ p.1.1 then some pins else none) E O :=
    ite_decide lower (const none) take
  exact run.comp ((id' (encIn := V)).prod (ExceptionSet.run_poly.comp (snd U D)))

private theorem scan_poly : ComputableInPolyTime
    (fun p : Summary => (codes p.2 p.1.1.2.1.length).map (fun rows =>
      rows.any (fun z => conditioned p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2.1 z p.1.2.2))) T P := by
  let data := fst (encPair C (encPair M I)) U
  let cap := snd (encPair C (encPair M I)) U
  let count := (length_list K).comp data.fst'.snd'.fst'
  let table := codes_poly.comp (cap.prod count)
  let Z := encPair T encWords
  let env := (fst Z encWord).fst'.fst'
  let xs := snd Z encWord
  let args := env.fst'.prod (env.snd'.fst'.prod (xs.prod env.snd'.snd'))
  have scan := anyWithInput (test := fun (p : Summary × List (List TernaryProfile.Spin)) z =>
      conditioned p.1.1.1.1 p.1.1.1.2.1 p.1.1.1.2.2 p.1.1.2.1 z p.1.1.2.2)
      (snd T encWords) (conditioned_poly.comp args)
  exact optionMapWithInput (f := fun (p : Summary) rows =>
    rows.any (fun z => conditioned p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2.1 z p.1.2.2)) table scan

theorem run_codes_poly : ComputableInPolyTime
    (fun p : Source => runCodes p.1.1 p.1.2.1.1 p.1.2.1.2 p.2 p.1.2.2) R P := by
  let arg := fst (encPair U H) Ks
  let cap := arg.fst'
  let es := arg.snd'.fst'.fst'
  let pins := snd (encPair U H) Ks
  let rest := remain_poly.comp (arg.snd'.fst'.snd'.prod pins)
  have prep : ComputableInPolyTime (fun p : Source =>
      (((p.1.2.1.1,p.2,remain p.1.2.1.2 p.2),p.1.2.2),p.1.1)) R Base :=
    ((es.prod (pins.prod rest)).prod arg.snd'.snd').prod cap
  let a := fst (encPair C I) U
  let info := a.fst'
  let m := ExceptionSet.model_poly.comp (info.fst'.prod info.snd'.snd')
  have built : ComputableInPolyTime (fun p : (Cofactors × Int) × Nat =>
      ((p.1.1,model p.1.1.1 p.1.1.2.2,p.1.2),p.2)) Base T :=
    (info.prod (m.prod a.snd')).prod (snd (encPair C I) U)
  exact ((scan_poly.comp built).comp prep).of_enc_eq (fun _ => rfl)

theorem solve_poly : ComputableInPolyTime (fun p : X × Int => solve p.1.1 p.1.2 p.2) H P := by
  let ps := (fst D I).snd'
  let cap := capacity_poly.comp ps
  let guard := RootDebit.symmetric_bias_poly.comp (fst D I)
  let selected := choose_poly.comp (cap.prod (fst D I))
  let head := fst H Ks
  let run := run_codes_poly.comp (((cap.comp head).prod head).prod (snd H Ks))
  have next := optionElimWithInput (body := fun (p : X × Int) ds =>
    runCodes (capacity p.1.2) p.1.1 p.1.2 ds p.2) selected (const (encOut := P) none) run
  refine (guard.ite next (const none)).of_enc_eq ?_
  intro p
  unfold solve
  by_cases h : RootDebit.symmetricBias p.1.1 p.1.2 = true
  · cases k : choose (capacity p.1.2) p.1.1 p.1.2 <;> simp [h,k]
  · simp [h]

private theorem prior_poly : ComputableInPolyTime (fun p : X => Pinned.combinedPin p.1 p.2) D B := by
  let m := ClassCounts.discover_poly
  let f := ClassCounts.fits_poly.comp ((id' (encIn := D)).prod m)
  let b := ClassCounts.net_reaches_poly.comp (m.prod (const (-1)))
  exact bool_or' Pinned.pin_check_poly (bool_or' (bool_and' f (bool_not.comp b))
    (bool_or' RootDebit.Peel.iterated_check_poly TernaryProfile.profile_check_poly))

theorem recognize_uniform_poly : ComputableInPolyTime recognizeUniform E (encOption E) := by
  let result := solve_poly.comp ((id' (encIn := D)).prod (const (-1)))
  let hit := beq result (const (encOut := P) (some false))
  exact recognize_with_poly (bool_or' hit prior_poly)

#print axioms capacity_poly
#print axioms choose_poly
#print axioms run_codes_poly
#print axioms solve_poly
#print axioms recognize_uniform_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.ExceptionSet.Joint.Uniform
