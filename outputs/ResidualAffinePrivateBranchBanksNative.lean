import ResidualAffinePrivateBranchBanks
import ResidualAffinePrivateDenialNative

namespace CanonicalResidual.AffinePrivateDenialPair.BranchBanks

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineCertificate (fixEquation)
open AffineDenialHullFeedback (Denials)

private abbrev N := encNat
private abbrev G := XORSAT.encoding
private abbrev Gs := encList G
private abbrev E := encAffineEquation N
private abbrev Q := encPair Gs N
abbrev encBanks := encPair Gs (encPair Gs Gs)

set_option maxHeartbeats 2700000

private theorem hit_poly :
    ComputableInPolyTime (fun p : XORSAT.System × Nat => hit p.2 p.1) (encPair G N) encBool := by
  let pair := fst (encPair G N) E
  let names := encAffineEquation_vars_polyTime N (snd (encPair G N) E)
  have found := anyWithInput (encA := E)
    (test := fun (p : XORSAT.System × Nat) e => e.vars.contains p.2)
    (fst G N) (contains names pair.snd')
  refine found.of_enc_eq (fun _ => ?_)
  rw [hit,pivot]
  congr 1
  exact Bool.eq_iff_iff.mpr (List.find?_isSome.trans List.any_eq_true.symm)

private theorem pin_poly (b : Bool) :
    ComputableInPolyTime (fun p : Denials × Nat => pin p.2 b p.1) Q Gs := by
  let data := fst Q G
  let lit := data.snd'.prod (const (encOut := encBool) b)
  exact mapWithInput (f := fun (p : Denials × Nat) d => d.map (fixEquation p.2 b))
    (fst Gs N) (AffineScopes.carry_poly.comp ((snd Q G).prod lit))

theorem project_poly :
    ComputableInPolyTime (fun p : Denials × Nat => project p.2 p.1) Q encBanks := by
  let saved := fst Q G
  let v := snd Gs N
  let test := hit_poly.comp ((snd Q G).prod saved.snd')
  let all := fst Gs N
  let active := filterWithInput (test := fun (p : Denials × Nat) d => hit p.2 d) all test
  let idle := filterWithInput (test := fun (p : Denials × Nat) d => !hit p.2 d) all (bool_not.comp test)
  let query := active.prod v
  exact idle.prod (((pin_poly false).comp query).prod ((pin_poly true).comp query))

theorem arm_poly (b : Bool) : ComputableInPolyTime (fun s => arm s b) encBanks Gs := by
  let p := fst Gs (encPair Gs Gs)
  let tails := snd Gs (encPair Gs Gs)
  cases b
  · exact listAppend' p tails.fst'
  · exact listAppend' p tails.snd'

theorem expand_poly : ComputableInPolyTime expand encBanks Gs := by
  let R := encPair Gs Gs
  let pair := fst R G
  let left := snd R G
  have layer : ComputableInPolyTime (fun p : (Denials × Denials) × XORSAT.System =>
      p.1.2.map (fun r => p.2 ++ r)) (encPair R G) Gs := by
    let data := fst (encPair R G) G
    let row := snd (encPair R G) G
    exact mapWithInput (f := fun (p : (Denials × Denials) × XORSAT.System) r => p.2 ++ r)
      pair.snd' (listAppend' data.snd' row)
  let cross := flatMapWithInput (f := fun (p : Denials × Denials) l => p.2.map (fun r => l ++ r))
    (fst Gs Gs) layer
  exact listAppend' (fst Gs R) (cross.comp (snd Gs R))

#print axioms project_poly
#print axioms arm_poly
#print axioms expand_poly

end CanonicalResidual.AffinePrivateDenialPair.BranchBanks
