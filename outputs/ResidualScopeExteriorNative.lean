import ResidualScopeExteriorRecognition
import ResidualScopeMomentBallNative

/-! Binary machine bounds include scope discovery, the exterior scan and the final witness. -/
namespace CanonicalResidual.PinSummary.ExteriorScope

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open MomentBall (selections selections_poly)

private abbrev N := encNat
private abbrev B := encBool
private abbrev K := encList N
private abbrev KS := encList K
private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev E := encPair C K
private abbrev Q := encPair E K
private abbrev P := encPair Q K
private abbrev O := encOption K
private abbrev F := encPair C KS
private abbrev W := encPair F K

theorem passes_poly : ComputableInPolyTime
    (fun p : ((CNF Nat × List Nat) × List Nat) × List Nat => passes p.1.1.1 p.1.1.2 p.1.2 p.2) P B := by
  let env := fst P N
  let v := snd P N
  let s := contains env.fst'.fst'.snd' v
  let x := contains env.snd' v
  let a := contains env.fst'.snd' v
  have assignment : ComputableInPolyTime
      (fun p : (((CNF Nat × List Nat) × List Nat) × List Nat) × Nat =>
        blend p.1.1.1.2 p.1.2.contains p.1.1.2.contains p.2) (encPair P N) B :=
    s.ite x a
  exact CNF.computableInPolyTime_eval (encV := N) (fst Q K).fst'.fst' assignment

theorem complete_poly (d : Nat) : ComputableInPolyTime
    (fun p : (CNF Nat × List Nat) × List Nat => complete d p.1.1 p.1.2 p.2) Q O := by
  have choices : ComputableInPolyTime (fun p : (CNF Nat × List Nat) × List Nat => selections d p.1.2) Q KS :=
    (selections_poly d).comp (fst E K).snd'
  exact findWithInput (test := fun (p : (CNF Nat × List Nat) × List Nat) x =>
    passes p.1.1 p.1.2 p.2 x) choices passes_poly

theorem checkPrepared_poly (d : Nat) :
    ComputableInPolyTime
      (fun p : (CNF Nat × List (List Nat)) × List Nat => checkPrepared d p.1.1 p.1.2 p.2) W B := by
  let shared := encPair W KS
  let probe := encPair shared K
  let state := encPair probe K
  let atProbe := fst probe K
  let inside := snd probe K
  let associated := atProbe.fst'.fst'
  have pack : ComputableInPolyTime
      (fun p : ((((CNF Nat × List (List Nat)) × List Nat) × List (List Nat)) × List Nat) × List Nat =>
        (((p.1.1.1.1.1,p.1.1.1.2),p.1.2),p.2)) state P :=
    ((associated.fst'.fst'.prod associated.snd').prod atProbe.snd').prod inside
  have one : ComputableInPolyTime
      (fun p : (((CNF Nat × List (List Nat)) × List Nat) × List (List Nat)) × List Nat =>
        p.1.2.any (passes p.1.1.1.1 p.1.1.2 p.2)) probe B :=
    anyWithInput (test := fun (p : (((CNF Nat × List (List Nat)) × List Nat) × List (List Nat)) × List Nat) x =>
      passes p.1.1.1.1 p.1.1.2 p.2 x) (fst shared K).snd' (passes_poly.comp pack)
  have checks := allWithInput (test := fun (p : ((CNF Nat × List (List Nat)) × List Nat) × List (List Nat)) a =>
    p.2.any (passes p.1.1.1 p.1.2 a)) (fst W KS).fst'.snd' one
  exact checks.comp ((id' (encIn := W)).prod ((selections_poly d).comp (snd F K)))

private theorem exterior_poly (d : Nat) :
    ComputableInPolyTime (fun f : CNF Nat => selections (probeLimit d) f.distinctVars) C KS :=
  (selections_poly (probeLimit d)).comp (CNF.computableInPolyTime_distinctVars N)

theorem check_poly (d : Nat) :
    ComputableInPolyTime (fun p : CNF Nat × List Nat => check d p.1 p.2) E B := by
  let raw := fst C K
  exact (checkPrepared_poly d).comp ((raw.prod ((exterior_poly d).comp raw)).prod (snd C K))

theorem widthCheck_poly : ComputableInPolyTime widthCheck C B := by
  have rowTest : ComputableInPolyTime (fun r : Clause Nat => decide (r.length ≤ 3)) R B :=
    unary_le' (length_list BatchBinary.encLit) (const 3)
  exact allWithInput (test := fun (_ : CNF Nat) r => decide (r.length ≤ 3))
    (id' (encIn := C)) (rowTest.comp (snd C R))

theorem findScope_poly (d : Nat) : ComputableInPolyTime (findScope d) C O := by
  have candidates : ComputableInPolyTime
      (fun p : CNF Nat × List (List Nat) => selections d p.1.distinctVars) F KS :=
    (selections_poly d).comp ((CNF.computableInPolyTime_distinctVars N).comp (fst C KS))
  have scan := findWithInput (test := fun (p : CNF Nat × List (List Nat)) s => checkPrepared d p.1 p.2 s)
    candidates (checkPrepared_poly d)
  exact widthCheck_poly.ite (scan.comp ((id' (encIn := C)).prod (exterior_poly d))) (const none)

theorem solve_poly (d : Nat) : ComputableInPolyTime (solve d) C O := by
  have inputs : ComputableInPolyTime (fun p : CNF Nat × List Nat => (p,([] : List Nat))) E Q :=
    (id' (encIn := E)).prod (const (encOut := K) [])
  have yes := (complete_poly d).comp inputs
  have machine := optionElimWithInput (body := fun (f : CNF Nat) s => complete d f s [])
    (findScope_poly d) (const (encOut := O) none) yes
  exact machine.of_enc_eq (fun f => by cases h : findScope d f <;> simp [solve,h])

end CanonicalResidual.PinSummary.ExteriorScope
