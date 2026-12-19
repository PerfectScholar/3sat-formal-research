import ResidualConditionalPartitionRecoveryComplete

namespace CanonicalResidual.ConditionalPartitionParity.Recovery

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.SignedAffineStamps
open scoped Cslib.Complexity.XORSAT.Dense

set_option maxRecDepth 9000
set_option maxHeartbeats 1900000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev G := XORSAT.encoding
private abbrev E := encAffineEquation N
private abbrev R := encPair (encPair N B) G
private abbrev St := encPair N XORSAT.Dense.encRow
private abbrev Ds := encList St
private abbrev C := encPair N (encPair N B)
private abbrev L := encList C
private abbrev Ch := encPair N (encPair B L)

theorem pinned_poly : ComputableInPolyTime pinned R G := by
  let pin := fst (encPair N B) G
  exact cons' (encAffineEquation_mk_polyTime N (cons' pin.fst' (const [])) pin.snd') (snd (encPair N B) G)

private theorem decodeCell_poly :
    ComputableInPolyTime (fun p : Stamps × Stamp => decodeCell p.1 p.2) (encPair Ds St) C := by
  let e := snd Ds St
  let r := representativeEncoding_poly
  have value : ComputableInPolyTime (fun z : Stamp => z.2.rhs) St B := by fun_prop
  exact e.fst'.prod (r.fst'.prod (bne (value.comp e) (value.comp r)))

theorem cells_poly : ComputableInPolyTime cells R L := by
  let data := encPair R Ds
  let head := fst R Ds
  let pool := snd R Ds
  let ns := filterWithInput (test := fun (p : Request × Stamps) (e : Stamp) => e.1 != p.1.1.1)
    pool (bne (snd data St).fst' (fst data St).fst'.fst'.fst')
  let output := mapWithInput (f := fun (p : Request × Stamps) (e : Stamp) => decodeCell p.2 e)
    ns (decodeCell_poly.comp ((fst data St).snd'.prod (snd data St)))
  exact output.comp ((id' (encIn := R)).prod ((analyze_poly.comp pinned_poly).snd'))

private theorem chart_poly : ComputableInPolyTime chart R Ch := by
  let p := fst (encPair N B) G
  exact p.fst'.prod (p.snd'.prod cells_poly)

theorem recover_poly : ComputableInPolyTime recover R (encOption L) := by
  let data := encPair G Ch
  let check := allWithInput (test := fun (p : Board × Chart) e => localTest p.2 e)
    (fst G Ch) (localTest_poly.comp ((fst data E).snd'.prod (snd data E)))
  let out := (optionSome L).comp (snd G Ch).snd'.snd'
  exact ((check.ite out (const none)).comp (pinned_poly.prod chart_poly)).of_enc_eq (fun _ => rfl)

def recoverPair (p : Nat × (Board × Board)) : Option Switch :=
  match recover ((p.1,false),p.2.1), recover ((p.1,true),p.2.2) with
  | some lo,some hi => some (p.1,lo,hi)
  | _,_ => none

theorem recoverPair_exact {p : Nat × (Board × Board)} {s : Switch}
    (hit : recoverPair p = some s) :
    s.1 = p.1 ∧ ∀ (b : Bool) (a : Assignment),
      (if b then p.2.2 else p.2.1).Holds a ∧ a p.1 = b ↔ InPhase s b a := by
  cases neg : recover ((p.1,false),p.2.1) with
  | none => simp [recoverPair,neg] at hit
  | some lo =>
    cases pos : recover ((p.1,true),p.2.2) with
    | none => simp [recoverPair,neg,pos] at hit
    | some hi =>
      have eq : (p.1,lo,hi) = s := by simpa [recoverPair,neg,pos] using hit
      subst s
      refine ⟨rfl,fun b a => ?_⟩
      cases b
      · exact ((pinned_exact ((p.1,false),p.2.1) a).trans and_comm).symm.trans (recover_exact neg a)
      · exact ((pinned_exact ((p.1,true),p.2.2) a).trans and_comm).symm.trans (recover_exact pos a)

private abbrev Q := encPair N (encPair G G)
private abbrev S := encPair N (encPair L L)
private abbrev O := encOption L
private abbrev T := encPair N (encPair O O)

theorem recoverPair_poly : ComputableInPolyTime recoverPair Q (encOption S) := by
  let inp := id' (encIn := Q)
  let lo := recover_poly.comp ((inp.fst'.prod (const false)).prod inp.snd'.fst')
  let hi := recover_poly.comp ((inp.fst'.prod (const true)).prod inp.snd'.snd')
  let read := inp.fst'.prod (lo.prod hi)
  let low := encPair T L
  let outer := fst low L
  let packed := (optionSome S).comp ((outer.fst'.fst').prod (outer.snd'.prod (snd low L)))
  let finish := optionElimWithInput
    (body := fun (p : (Nat × (Option (List Cell) × Option (List Cell))) × List Cell) cells =>
      some (p.1.1,p.2,cells)) (fst T L).snd'.snd' (const none) packed
  let join := optionElimWithInput (body := fun (p : Nat × (Option (List Cell) × Option (List Cell))) cs =>
    p.2.2.elim none (fun right => some (p.1,cs,right))) (snd N (encPair O O)).fst' (const none) finish
  exact (join.comp read).of_enc_eq (fun p => by
    cases h : recover ((p.1,false),p.2.1) <;> cases k : recover ((p.1,true),p.2.2) <;>
      simp [recoverPair,h,k])

end CanonicalResidual.ConditionalPartitionParity.Recovery
