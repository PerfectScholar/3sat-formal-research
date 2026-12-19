import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmScaledProfile

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev I := encIntBin
private abbrev D := encPair N N
private abbrev Ds := encList D
private abbrev R := encPair Ds N
private abbrev Ns := encList N
private abbrev C := encPair I N
private abbrev Cs := encList C
private abbrev Q := encPair Cs N

theorem prefix_mass_poly : ComputableInPolyTime (fun p : ProfileRequest => prefixMass p.1 p.2) R N := by
  let r := snd R D
  let k := (fst R D).snd'
  let test := binary_le' r.fst' k
  have value : ComputableInPolyTime (fun q : ProfileRequest × Ramp => if q.2.1 ≤ q.1.2 then q.2.2 else 0)
      (encPair R D) N :=
    (test.ite r.snd' (const 0)).of_enc_eq (fun p => by simp)
  exact binary_sum.comp (mapWithInput (fst Ds N) value)

theorem bucket_mass_poly : ComputableInPolyTime (fun p : ProfileRequest => bucketMass p.1 p.2) R N := by
  let r := snd R D
  let k := (fst R D).snd'
  have value : ComputableInPolyTime (fun q : ProfileRequest × Ramp => if q.2.1 = q.1.2 then q.2.2 else 0)
      (encPair R D) N :=
    ((beq r.fst' k).ite r.snd' (const 0)).of_enc_eq (fun p => by simp)
  exact binary_sum.comp (mapWithInput (fst Ds N) value)

theorem slope_poly : ComputableInPolyTime slope Ds N :=
  prefix_mass_poly.comp ((id' (encIn := Ds)).prod (const 0))

theorem interior_keys_poly : ComputableInPolyTime (fun p : ProfileRequest => interiorKeys p.1 p.2) R Ns := by
  let r := snd R D
  let cap := (fst R D).snd'
  let positive := binary_lt' (const 0) r.fst'
  let small := binary_lt' r.fst' cap
  let nonzero := binary_lt' (const 0) r.snd'
  have test : ComputableInPolyTime (fun p : ProfileRequest × Ramp =>
    decide (0 < p.2.1 ∧ p.2.1 < p.1.2 ∧ 0 < p.2.2)) (encPair R D) encBool :=
    (bool_and' positive (bool_and' small nonzero)).of_enc_eq (fun p => by simp)
  let selected := filterWithInput (test := fun (p : ProfileRequest) r =>
      decide (0 < r.1 ∧ r.1 < p.2 ∧ 0 < r.2)) (fst Ds N) test
  exact (CanonicalResidual.AutarkyProfile.dedup_poly N).comp ((map (fst N N)).comp selected)

theorem square_check_poly : ComputableInPolyTime squareCheck R encBool := by
  let rs := fst Ds N
  let cap := snd Ds N
  let q := slope_poly.comp rs
  let inside := interior_keys_poly
  let mass := prefix_mass_poly.comp (rs.prod (binary_sub' cap (const 1)))
  let count := beq (length_list_binary' inside) (binary_sub' cap (const 1))
  let all := allWithInput (test := fun (p : ProfileRequest) k => bucketMass p.1 k == 2*slope p.1) inside
    (beq (bucket_mass_poly.comp ((fst R N).fst'.prod (snd R N)))
      (binary_mul' (const 2) (slope_poly.comp (fst R N).fst')))
  let nonzero := bool_and' count all
  let zero := beq mass (const 0)
  exact ((beq cap (const 0)).ite (const true) ((beq q (const 0)).ite zero nonzero)).of_enc_eq
    (fun p => by simp [squareCheck])

theorem center_ramps_poly : ComputableInPolyTime centerRamps C Ds := by
  let a := fst I N
  let g := snd I N
  let mag := intBin_natAbs.comp a
  let t := binary_div' mag g
  let r := binary_mod' mag g
  let first := t.prod (binary_sub' g r)
  let second := (binary_add' t (const 1)).prod r
  let both := cons' first (cons' second (const []))
  let one := cons' ((const (encOut := N) 0).prod g) (const [])
  exact ((intBin_le' a (const 0)).ite one ((beq g (const 0)).ite (const []) both)).of_enc_eq
    (fun p => by simp [centerRamps])

theorem normalized_ramps_poly : ComputableInPolyTime normalizedRamps Cs Ds :=
  ((flatten D).comp (map center_ramps_poly)).of_enc_eq (fun cs => by simp [normalizedRamps,List.flatMap_def])

theorem list_offset_poly : ComputableInPolyTime listOffset Cs I := by
  let a := fst I N
  have value : ComputableInPolyTime centerOffset C I :=
    ((intBin_le' (const 0) a).ite (const 0) a).of_enc_eq (fun p => by simp [centerOffset,min_def])
  exact intBin_sum.comp (map value)

theorem scaled_check_poly : ComputableInPolyTime scaledCheck Q encBool :=
  square_check_poly.comp ((normalized_ramps_poly.comp (fst Cs N)).prod (snd Cs N))

theorem scaled_controls :
    scaledCheck ([(1,3),(3,3)],2) = true ∧
    scaledCheck ([(1,3),(2,3)],2) = false ∧
    scaledCheck ([(0,1),(1,2),(2,2)],2) = false ∧
    scaledCheck ([(0,1),(1,1),(1,1)],2) = true ∧
    scaledCheck ([(0,1),(1,1),(1,1)],1000000000000000000000000) = false ∧
    scaledCheck ([(1000000000000000000000000,1)],1000000000000000000000000) = true ∧
    scaledCheck ([(-10,1000000000000000000000000)],1) = true := by decide

#print axioms square_check_poly
#print axioms normalized_ramps_poly
#print axioms list_offset_poly
#print axioms scaled_check_poly
#print axioms scaled_controls

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

