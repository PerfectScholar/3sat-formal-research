import ResidualFourChoiceFeedbackAffineCache
import ResidualScopeGuardPrivateNative

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ClauseInput.CofactorLearning.Feedback.AffineCache

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SharedAffineDenialReplay (Book Cut encBook encCut condition survives)

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime Feedback.seed cofactor condition survives

private abbrev C := encCNF
private abbrev B := encBool
private abbrev N := encNat
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev K := encPair L L
private abbrev E := encPair K (encPair C B)
private abbrev S := encList E
private abbrev G := XORSAT.encoding
private abbrev A := encPair C (encPair encBook C)
private abbrev O := encOption B

theorem core_poly : ComputableInPolyTime core C G := by
  let empty := const (encIn := N) (encOut := encList N) []
  let two := cons' id' (cons' id' empty)
  have zero_poly : ComputableInPolyTime zeroLabel N (encAffineEquation N) :=
    encAffineEquation_mk_polyTime N two (const false)
  let names := CNF.computableInPolyTime_distinctVars N
  exact listAppend' AffineCertificate.extract_poly ((map zero_poly).comp names)

theorem setup_poly : ComputableInPolyTime setup C A := by
  let book := SharedAffineDenialReplay.build_poly.comp core_poly
  let catalog := PinSummary.ExteriorScope.GuardPrivate.catalog_poly.comp
    (CNF.computableInPolyTime_distinctVars N)
  exact id'.prod (book.prod catalog)

theorem summary_poly :
    ComputableInPolyTime (fun p : Book × Cut × CNF Nat => summary p.1 p.2.1 p.2.2)
      (encPair encBook (encPair encCut C)) C := by
  let input := encPair encBook (encPair encCut C)
  let p := fst input R
  let clause := snd input R
  let check := SharedAffineDenialReplay.survives_poly.comp (p.fst'.prod (p.snd'.fst'.prod clause))
  exact filterWithInput (test := fun (p : Book × Cut × CNF Nat) c => !survives p.1 p.2.1 c)
    (snd encBook (encPair encCut C)).snd' (bool_not.comp check)

theorem rows_poly : ComputableInPolyTime (fun p : Setup × Key => rows p.1 p.2) (encPair A K) C := by
  let env := fst A K
  let p := snd A K
  let book := env.snd'.fst'
  let cut := SharedAffineDenialReplay.condition_poly.comp (book.prod (Feedback.denial_poly.comp p))
  exact summary_poly.comp (book.prod (cut.prod env.snd'.snd'))

theorem entry_poly : ComputableInPolyTime (fun p : Setup × Key => entry p.1 p.2) (encPair A K) E := by
  let p := snd A K
  let old := Feedback.seed_poly.comp ((fst A K).fst'.prod p)
  let extra := cofactor_poly.comp (rows_poly.prod p)
  exact p.prod ((listAppend' old.snd'.fst' extra).prod old.snd'.snd')

theorem stock_poly : ComputableInPolyTime stock C S := by
  let input := encPair C A
  let p := (fst input K).snd'
  let k := snd input K
  have prepare : ComputableInPolyTime (fun p : CNF Nat × Setup => (keys p.1).map (entry p.2)) input S :=
    mapWithInput (f := fun (p : CNF Nat × Setup) k => entry p.2 k)
      (keys_poly.comp (fst C A)) (entry_poly.comp (p.prod k))
  exact prepare.comp (id'.prod setup_poly)

theorem run_poly : ComputableInPolyTime run C O := by
  let state := snd C S
  let input := (fst C S).prod (state.prod (Feedback.close_poly.comp state))
  let ready := (Feedback.answer_poly.comp input).comp (id'.prod stock_poly)
  exact widthCheck_poly.ite ready (const (some false))

def solve (f : CNF Nat) : Option Bool :=
  (run f).orElse (fun _ => fastWithAffine f)

theorem solve_exact : Correct solve := by
  intro f b hit
  cases first : run f with
  | none => exact fastWithAffine_exact f b (by simpa [solve,first] using hit)
  | some a => exact run_exact f b (first.trans (by simpa [solve,first] using hit))

theorem solve_poly : ComputableInPolyTime solve C O := by
  let combined := optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    run_poly fastWithAffine_poly ((optionSome B).comp (snd C B))
  exact combined.of_enc_eq (fun f => by cases h : run f <;> simp [solve,h])

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ClauseInput.CofactorLearning.Feedback.AffineCache
