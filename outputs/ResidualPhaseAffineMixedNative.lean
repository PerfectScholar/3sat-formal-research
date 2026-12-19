import ResidualPhaseAffineMixed
import ResidualPhaseAffineProjectionNative
import ResidualAffineCertificateNative

namespace CanonicalResidual.PhaseJoin.Neighbourhood.MixedAffine

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn Equations encEqn encSystem encNames)

abbrev encState := encPair encSystem encSplit
abbrev encQuery := encPair encState encNames
private abbrev encRow := BatchBinary.encRow

theorem fromCNF_poly : ComputableInPolyTime fromCNF encCNF encSplit :=
  (id'.prod (const ([] : CNF Nat))).prod (const ([([[]],[[]])] : List Group))

private theorem common_poly : ComputableInPolyTime common encSplit encCNF :=
  listAppend' (fst encPairCNF encGroups).fst' (fst encPairCNF encGroups).snd'

private theorem isUnit_poly : ComputableInPolyTime isUnit encRow encBool :=
  (decide_eq' (length_list BatchBinary.encLit) (const (encOut := encUnary) 1)).of_enc_eq (fun r => by
    apply congrArg encBool
    by_cases h : r.length = 1 <;> simp [isUnit,h])

private theorem unit_poly : ComputableInPolyTime unit encRow encEqn := by
  let l := headD (encA := BatchBinary.encLit) (encL := encRow) (0,false)
  have make : ComputableInPolyTime (fun p : Literal Nat => AffineEquation.mk [p.1] p.2)
      BatchBinary.encLit encEqn := by fun_prop
  exact make.comp l

theorem equations_poly : ComputableInPolyTime equations encCNF encSystem :=
  listAppend' AffineCertificate.extract_poly ((map unit_poly).comp (filter isUnit_poly))

private theorem keep_poly : ComputableInPolyTime (fun p : CNF Nat × Clause Nat => keep p.1 p.2)
    (encPair encCNF encRow) encBool :=
  bool_not.comp (bool_or' (isUnit_poly.comp (snd encCNF encRow)) AffineCertificate.eligible_poly)

theorem detach_poly : ComputableInPolyTime detach encSplit encState := by
  have test := keep_poly.comp ((common_poly.comp (fst encSplit encRow)).prod (snd encSplit encRow))
  have left := filterWithInput (test := fun (s : Split) r => keep (common s) r) (fst encPairCNF encGroups).fst' test
  have right := filterWithInput (test := fun (s : Split) r => keep (common s) r) (fst encPairCNF encGroups).snd' test
  exact (equations_poly.comp common_poly).prod ((left.prod right).prod (snd encPairCNF encGroups))

theorem ready_poly : ComputableInPolyTime ready encQuery encBool := by
  have names : ComputableInPolyTime blocks encSplit encNames :=
    listAppend' Sparse.leftNames_poly Sparse.rightNames_poly
  let ctx := fst encQuery encNat
  have all := bool_not.comp (contains (names.comp ctx.fst'.snd') (snd encQuery encNat))
  exact allWithInput (test := fun (q : State × List Nat) v => !(blocks q.1.2).contains v)
    (snd encState encNames) all

theorem project_poly : ComputableInPolyTime project encQuery (encOption encState) := by
  let now := fst encState encNames
  have affine := AffineRows.project_poly.comp (now.fst'.prod (snd encState encNames))
  exact ready_poly.ite ((optionSome encState).comp (affine.prod now.snd')) (const none)

theorem transform_poly : ComputableInPolyTime transform (encPair encSplit encNames) (encOption encState) :=
  project_poly.comp ((detach_poly.comp (fst encSplit encNames)).prod (snd encSplit encNames))

theorem join_poly : ComputableInPolyTime (fun p : State × Equations => join p.1 p.2)
    (encPair encState encSystem) encState := by
  let old := fst encState encSystem
  exact (listAppend' old.fst' (snd encState encSystem)).prod old.snd'

theorem project_size {q : State × List Nat} {out : State} (found : project q = some out) :
    (encState out).length ≤ 2 * (q.1.1.length * (4 * (encNames (XORSAT.labels q.1.1)).length + 5)) +
      1 + (encSplit q.1.2).length := by
  by_cases readyHere : ready q = true
  · have h : out = (AffineRows.project q.1.1 q.2,q.1.2) := by
      symm
      simpa only [project,readyHere,ite_true,Option.some.injEq] using found
    rw [h,length_encPair]
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ (AffineRows.project_size ..)) _) _
  · simp only [project,ite_eq_right readyHere] at found
    contradiction

end CanonicalResidual.PhaseJoin.Neighbourhood.MixedAffine

#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.MixedAffine.detach_poly
#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.MixedAffine.project_poly
#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.MixedAffine.transform_poly
#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.MixedAffine.project_size
