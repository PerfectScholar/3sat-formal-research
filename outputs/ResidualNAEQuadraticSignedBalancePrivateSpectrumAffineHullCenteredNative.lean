import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullCentered

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Centered

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Direction (TallyRow encTallyRow)
set_option maxHeartbeats 1800000
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev I := encIntBin
private abbrev Is := encList I
private abbrev B := encBool
private abbrev T := encTallyRow
abbrev encPlan := encPair B (encPair I (encPair I (encPair B B)))
private abbrev P := encPlan
private abbrev W := encPair B (encPair I I)
private abbrev A := encPair T (encPair B (encPair I (encPair I I)))
private abbrev X := encPair T (encPair Is (encPair Is (encPair I B)))
private abbrev Y := encPair T (encPair Is (encPair Is I))

theorem signed_value_poly : ComputableInPolyTime (fun p : Bool×Int=>signedValue p.1 p.2) (encPair B I) I :=
  (fst B I).ite (intBin_neg.comp (snd B I)) (snd B I)

theorem score_poly : ComputableInPolyTime (fun p : Bool×Int×Int=>score p.1 p.2.1 p.2.2) W I := by
  let p := snd B (encPair I I)
  let z := intBin_sub' (intBin_mul' (const 2) p.snd') p.fst'
  exact (signed_value_poly.comp ((fst B (encPair I I)).prod (intBin_mul' z z))).of_enc_eq
    (fun _=>by simp [score,Function.comp_apply,pow_two])

theorem dominates_poly : ComputableInPolyTime (fun p : List Int×Int=>dominates p.1 p.2) (encPair Is I) B := by
  let ctx := fst (encPair Is I) I
  exact allWithInput (test:=fun (p : List Int×Int) y=>decide (y≤p.2))
    (fst Is I) (intBin_le' (snd (encPair Is I) I) ctx.snd')

theorem maximum_poly : ComputableInPolyTime maximum Is I := by
  let test := dominates_poly
  let found := findWithInput (test:=fun (xs : List Int) x=>dominates xs x) (id' (encIn:=Is)) test
  exact optionGetDWithInput found (const (encOut:=I) 0)

theorem tight_at_poly : ComputableInPolyTime (fun p : TallyRow×Bool×Int×Int×Int=>tightAt p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) A B := by
  let q := snd T (encPair B (encPair I (encPair I I)))
  let z := q.snd'.snd'.snd'
  let limit := q.snd'.snd'.fst'
  let val := score_poly.comp (q.fst'.prod (q.snd'.fst'.prod z))
  let test := (intBin_le' limit val)
  exact bool_and' test (bool_or' (bool_not.comp (beq val limit)) (contains (fst T (encPair B (encPair I (encPair I I)))).snd' z))

attribute [local irreducible] score tightAt maximum in
theorem candidate_poly : ComputableInPolyTime (fun p : TallyRow×List Int×List Int×Int×Bool=>candidate p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    X P := by
  let args := (fst X I).snd'.snd'.snd'
  let code := score_poly.comp (args.snd'.prod (args.fst'.prod (snd X I)))
  let scores := mapWithInput (f:=fun (p : TallyRow×List Int×List Int×Int×Bool) z=>score p.2.2.2.2 p.2.2.2.1 z)
    (snd T (encPair Is (encPair Is (encPair I B)))).snd'.fst' code
  let bound := maximum_poly.comp scores
  let stage := (id' (encIn:=X)).prod bound
  let ctx := fst X I
  let src := ctx.snd'.snd'.snd'
  let z := snd (encPair X I) I
  let before := fst (encPair X I) I
  let body := tight_at_poly.comp (before.fst'.fst'.prod (before.fst'.snd'.snd'.snd'.snd'.prod
    (before.fst'.snd'.snd'.snd'.fst'.prod (before.snd'.prod z))))
  let all := allWithInput (test:=fun (p : (TallyRow×List Int×List Int×Int×Bool)×Int) z=>
      tightAt p.1.1 p.1.2.2.2.2 p.1.2.2.2.1 p.2 z)
    ctx.snd'.fst' body
  let nonempty := bool_not.comp ((listIsEmpty' I).comp ctx.snd'.snd'.fst')
  exact (src.snd'.prod (src.fst'.prod ((snd X I).prod (all.prod nonempty)))).comp stage

theorem endpoints_poly : ComputableInPolyTime endpoints Is I := by
  let first := headD (encA:=I) (encL:=Is) 0
  have last : ComputableInPolyTime (fun r : List Int=>r.getLastD 0) Is I := by
    have native := listGetDWithInput (id' (encIn:=Is)) (unary_sub' (length_list I) (const 1)) 0
    exact native.of_enc_eq (fun r=>by
      rw [List.getLastD_eq_getLast?,List.getLast?_eq_getElem?,List.getD_eq_getElem?_getD])
  exact intBin_add' first last

attribute [local irreducible] candidate endpoints in
theorem choose_poly : ComputableInPolyTime (fun p : TallyRow×List Int=>choose p.1 p.2) (encPair T Is) P := by
  let ctx := fst (encPair T Is) I
  let allowed := filterWithInput (test:=fun (p : TallyRow×List Int) z=>p.1.2.contains z)
    (snd T Is) (contains ctx.fst'.snd' (snd (encPair T Is) I))
  let gather := (id' (encIn:=encPair T Is)).prod allowed
  let next := (fst (encPair T Is) Is).fst'.prod ((fst (encPair T Is) Is).snd'.prod
    ((snd (encPair T Is) Is).prod (endpoints_poly.comp (snd (encPair T Is) Is))))
  let stage := next.comp gather
  let p := snd T (encPair Is (encPair Is I))
  let src (b : Bool) := candidate_poly.comp ((fst T (encPair Is (encPair Is I))).prod
    (p.fst'.prod (p.snd'.fst'.prod (p.snd'.snd'.prod (const (encOut:=B) b)))))
  let pair := (src false).prod (src true)
  let one := fst P P
  let two := snd P P
  let select := one.snd'.snd'.snd'.fst'.ite one (two.snd'.snd'.snd'.fst'.ite two one)
  exact ((select.comp pair).comp stage).of_enc_eq (fun _=>rfl)

attribute [local irreducible] choose TallyProject.reachable in
theorem profile_poly : ComputableInPolyTime (fun p : Nat×TallyRow=>profile p.1 p.2) (encPair U T) P := by
  unfold profile
  exact choose_poly.comp ((snd U T).prod (TallyProject.reachable_poly.comp ((fst U T).prod (snd U T).fst')))

#print axioms maximum_poly
#print axioms score_poly
#print axioms candidate_poly
#print axioms choose_poly
#print axioms profile_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Centered
