import ResidualNAEQuadraticQuartic
import ResidualNAEQuadraticEnergyNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1400000

abbrev encCentres := encList encNat
abbrev encTerm := encPair encCentres encIntBin
abbrev encTerms := encList encTerm
abbrev encSpoke := encPair encNat encIntBin
abbrev encSpokes := encList encSpoke
private abbrev encTwoSpokes := encPair encSpoke encSpoke
abbrev encFour := encPair encTwoSpokes encTwoSpokes

private abbrev N := encNat
private abbrev U := encUnary
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev D := encTwoSpokes
private abbrev F := encFour
private abbrev Ns := encCentres
abbrev encFace := encPair B (encPair B B)
private abbrev FaceE := encFace

theorem signBit_poly : ComputableInPolyTime (fun p : Face × Face => signBit p.1 p.2)
    (encPair FaceE FaceE) B := by
  let m := fst FaceE FaceE
  let b := snd FaceE FaceE
  let x := bool_and' m.fst' (bool_not.comp b.fst')
  let y := bool_and' m.snd'.fst' (bool_not.comp b.snd'.fst')
  let z := bool_and' m.snd'.snd' (bool_not.comp b.snd'.snd')
  let parity := bool_xor.comp ((bool_xor.comp (x.prod y)).prod z)
  exact bool_not.comp parity

theorem intSpin_poly : ComputableInPolyTime (fun p : Bool × Int => intSpin p.1 p.2)
    (encPair B I) I :=
  (fst B I).ite (snd B I) (intBin_neg.comp (snd B I))

private theorem faceValue_poly : ComputableInPolyTime (fun p : Four × Face => faceValue p.1 p.2)
    (encPair F FaceE) I := by
  let q := fst F FaceE
  let p := snd F FaceE
  let a := q.fst'.fst'.snd'
  let b := intSpin_poly.comp (p.fst'.prod q.fst'.snd'.snd')
  let c := intSpin_poly.comp (p.snd'.fst'.prod q.snd'.fst'.snd')
  let d := intSpin_poly.comp (p.snd'.snd'.prod q.snd'.snd'.snd')
  let z := intBin_add' (intBin_add' (intBin_add' a b) c) d
  exact intBin_natCast.comp (intBin_natAbs.comp z)

theorem numerator_poly : ComputableInPolyTime (fun p : Four × Face => numerator p.1 p.2)
    (encPair F FaceE) I := by
  let J := encPair F FaceE
  let s := fst J FaceE
  let p := snd J FaceE
  let sign := signBit_poly.comp (s.snd'.prod p)
  let read := faceValue_poly.comp (s.fst'.prod p)
  have entry : ComputableInPolyTime (fun u : (Four × Face) × Face =>
      intSpin (signBit u.1.2 u.2) (faceValue u.1.1 u.2)) (encPair J FaceE) I :=
    intSpin_poly.comp (sign.prod read)
  have values := mapWithInput (f := fun (q : Four × Face) p => intSpin (signBit q.2 p) (faceValue q.1 p))
    (const (encOut := encList FaceE) masks) entry
  exact intBin_sum.comp values

theorem names_poly : ComputableInPolyTime names F Ns := by
  let u := fst D D
  let v := snd D D
  exact cons' u.fst'.fst' (cons' u.snd'.fst' (cons' v.fst'.fst' (cons' v.snd'.fst' (const []))))

private theorem ordered_poly : ComputableInPolyTime ordered Ns Ns := by
  let R := encPair Ns N
  exact insertionSortWithInput (r := fun (_ : Support) (x y : Nat) => x ≤ y) (id' (encIn := Ns))
    (binary_le.comp ((fst R N).snd'.prod (snd R N)))

theorem edgeSupport_poly : ComputableInPolyTime (fun p : Nat × Nat => edgeSupport p.1 p.2) encKey Ns := by
  let u := fst N N
  let v := snd N N
  let row := cons' u (cons' v (const []))
  exact (decide_eq' u v).ite_decide (const []) (ordered_poly.comp row)

theorem key_poly : ComputableInPolyTime (fun p : Four × Face => key p.1 p.2)
    (encPair F FaceE) Ns := by
  let q := fst F FaceE
  let m := snd F FaceE
  let x := q.fst'.fst'.fst'
  let y := q.fst'.snd'.fst'
  let z := q.snd'.fst'.fst'
  let w := q.snd'.snd'.fst'
  let all := ordered_poly.comp (names_poly.comp q)
  let xy := edgeSupport_poly.comp (x.prod y)
  let xz := edgeSupport_poly.comp (x.prod z)
  let xw := edgeSupport_poly.comp (x.prod w)
  let yz := edgeSupport_poly.comp (y.prod z)
  let yw := edgeSupport_poly.comp (y.prod w)
  let zw := edgeSupport_poly.comp (z.prod w)
  let last := m.snd'.snd'
  let mid := m.snd'.fst'
  have code := m.fst'.ite (mid.ite (last.ite all yz) (last.ite yw xy))
    (mid.ite (last.ite zw xz) (last.ite xw (const [])))
  exact code.of_enc_eq (fun p => by rcases p.2 with ⟨_ | _,_ | _,_ | _⟩ <;> rfl)

theorem emit_poly : ComputableInPolyTime (fun p : Four × Bool => emit p.1 p.2)
    (encPair F B) encTerms := by
  let J := encPair F B
  let a := fst J FaceE
  let m := snd J FaceE
  have payload : ComputableInPolyTime (fun p : (Four × Bool) × Face => (p.1.1,p.2))
      (encPair J FaceE) (encPair F FaceE) := a.fst'.prod m
  have phase : ComputableInPolyTime (fun p : Four × Bool =>
      if p.2 then masks else masks.filter (· != allThree)) J (encList FaceE) :=
    (snd F B).ite (const masks) (const (masks.filter (· != allThree)))
  have supportCode := key_poly.comp payload
  have weightCode := numerator_poly.comp payload
  have packed := supportCode.prod weightCode
  have entry : ComputableInPolyTime (fun x : (Four × Bool) × Face =>
      (key x.1.1 x.2,numerator x.1.1 x.2)) (encPair J FaceE) encTerm := by
    simpa only [Function.comp_def,Prod.fst,Prod.snd] using packed
  exact mapWithInput (f := fun (p : Four × Bool) m => (key p.1 m,numerator p.1 m)) phase entry

theorem atFour_poly : ComputableInPolyTime atFour encSpokes F := by
  let read (k : Nat) := listGetDWithInput (id' (encIn := encSpokes)) (const (encOut := U) k) ((0,0) : Spoke)
  exact ((read 0).prod (read 1)).prod ((read 2).prod (read 3))

#print axioms emit_poly

end CanonicalResidual.NAE.QuadraticStar.Batch
