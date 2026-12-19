import ResidualSharedAffineDenialReplay

namespace CanonicalResidual.SharedAffineDenialReplay

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open XORSAT.Dense (encRow encSystem encInput)
open scoped Cslib.Complexity.XORSAT.Dense
open SignedAffineStamps (Stamps)

private abbrev N := encNat
private abbrev B := encBool
private abbrev G := XORSAT.encoding
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev S := encPair N encRow
private abbrev Ds := encList S
abbrev encBook := encPair encUnary (encPair B Ds)
abbrev encCut := encPair (encList (encOption encRow)) B

set_option maxHeartbeats 1400000
attribute [local irreducible] build mapPin AffineSharedElimination.scan AffineSharedElimination.replay

theorem build_poly : ComputableInPolyTime build G encBook := by
  let out := encPair B Ds
  let pack := ((length_list S).comp (snd B Ds)).prod (id' (encIn := out))
  exact (pack.comp SignedAffineStamps.analyze_poly).of_enc_eq (fun _ => by rw [build]; rfl)

private theorem lookup_poly :
    ComputableInPolyTime (fun p : Stamps × Nat => lookup p.1 p.2) (encPair Ds N) encRow := by
  let I := encPair Ds N
  let p := fst I S
  let item := snd I S
  let names := beq item.fst' p.snd'
  let entry := findWithInput (test := fun (p : Stamps × Nat) e => e.1 == p.2) (fst Ds N) names
  let missing := (snd Ds N).prod (const (encOut := encRow) ⟨[],false⟩)
  exact (snd N encRow).comp (optionGetDWithInput entry missing)

theorem pin_poly : ComputableInPolyTime (fun p : Book × Literal Nat => mapPin p.1 p.2) (encPair encBook L) encRow := by
  let book := fst encBook L
  let l := snd encBook L
  let row := lookup_poly.comp (book.snd'.snd'.prod l.fst')
  have coeffs : ComputableInPolyTime (fun e : XORSAT.Dense.Row => e.coeffs) encRow encBits := by fun_prop
  have rhs : ComputableInPolyTime (fun e : XORSAT.Dense.Row => e.rhs) encRow B := by fun_prop
  have sign := bool_xor.comp ((rhs.comp row).prod (bool_not.comp l.snd'))
  exact (XORSAT.Dense.encRow_mk_polyTime (coeffs.comp row) sign).of_enc_eq
    (fun p => by simp only [mapPin,Bool.add_eq_xor,Function.comp_apply])

theorem pins_poly : ComputableInPolyTime (fun p : Book × Clause Nat => pins p.1 p.2) (encPair encBook R) encSystem := by
  let I := encPair encBook R
  have project : ComputableInPolyTime (fun p : (Book × Clause Nat) × Literal Nat => (p.1.1,p.2))
      (encPair I L) (encPair encBook L) := (fst I L).fst'.prod (snd I L)
  have fill : ComputableInPolyTime (fun p : (Book × Clause Nat) × Literal Nat => mapPin p.1.1 p.2)
      (encPair I L) encRow := pin_poly.comp project
  exact mapWithInput (f := fun (p : Book × Clause Nat) l => mapPin p.1 l) (snd encBook R) fill

theorem condition_poly :
    ComputableInPolyTime (fun p : Book × Clause Nat => condition p.1 p.2) (encPair encBook R) encCut :=
  AffineSharedElimination.scan_poly.comp ((fst encBook R).fst'.prod pins_poly)

theorem survives_poly : ComputableInPolyTime
    (fun p : Book × Cut × Clause Nat => survives p.1 p.2.1 p.2.2)
    (encPair encBook (encPair encCut R)) B := by
  let I := encPair encBook (encPair encCut R)
  let b := fst encBook (encPair encCut R)
  let rest := snd encBook (encPair encCut R)
  let p := fst I encRow
  let request := pins_poly.comp (b.prod rest.snd')
  let reduced := mapWithInput (f := fun (p : Book × Cut × Clause Nat) e => AffineSharedElimination.replay p.2.1.1 e)
    request (AffineSharedElimination.replay_poly.comp (p.snd'.fst'.fst'.prod (snd I encRow)))
  have mk : ComputableInPolyTime (fun p : Nat × XORSAT.Dense.System => (⟨p.1,p.2⟩ : XORSAT.Dense.Input))
      (encPair encUnary encSystem) encInput := by fun_prop
  let localTest := XORSAT.Dense.computableInPolyTime_decide.comp (mk.comp (b.fst'.prod reduced))
  exact bool_and' (bool_and' b.snd'.fst' rest.fst'.snd') localTest

end CanonicalResidual.SharedAffineDenialReplay
