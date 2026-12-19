import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmSubsetTagDefect

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev I := encIntBin
private abbrev D := encPair N I
private abbrev Ds := encList D
private abbrev RR := encPair N N
private abbrev R := encList RR
private abbrev Ns := encList N
private abbrev Q := encPair Ns N
private abbrev J := encPair N U
private abbrev Js := encList J
private abbrev X := encPair Q J

theorem tag_scale_poly : ComputableInPolyTime (fun p : List Nat×Nat => p.1.sum+p.2+1) Q N := by
  exact binary_add' (binary_add' (binary_sum.comp (fst Ns N)) (snd Ns N)) (const 1)

theorem tag_ones_poly : ComputableInPolyTime tagOnes U N := by
  have pw : ComputableInPolyTime (fun j : Nat => 5^j) U N := binary_pow' (const 5) (id' (encIn := U))
  exact (binary_sum.comp ((map pw).comp (unary_range' (id' (encIn := U))))).of_enc_eq
    (fun n => by rw [tag_ones_range]; rfl)

theorem tag_target_poly : ComputableInPolyTime (fun p : List Nat×Nat => tagTarget p.1 p.2) Q N := by
  let n := (length_list N).comp (fst Ns N)
  let ones := tag_ones_poly.comp n
  exact binary_add' (binary_mul' tag_scale_poly ones) (snd Ns N)

theorem subset_tag_row_poly :
    ComputableInPolyTime (fun p : (List Nat×Nat)×(Nat×Nat) =>
      [(2*p.2.2,(((p.1.1.sum+p.1.2+1)*5^p.2.2+p.2.1:Nat):Int)),
       (2*p.2.2+1,(((p.1.1.sum+p.1.2+1)*5^p.2.2:Nat):Int))]) X Ds := by
  let ctx := fst Q J
  let ag := snd Q J
  let i := unary_to_binary.comp ag.snd'
  let label := binary_mul' (const 2) i
  let power := binary_pow' (const 5) ag.snd'
  let tag := binary_mul' (tag_scale_poly.comp ctx) power
  let first := label.prod (intBin_natCast.comp (binary_add' tag ag.fst'))
  let second := (binary_add' label (const 1)).prod (intBin_natCast.comp tag)
  exact cons' first (cons' second (const []))

theorem subset_defect_rows_poly :
    ComputableInPolyTime (fun p : List Nat×Nat => subsetDefectRows p.1 p.2) Q Ds := by
  let indexed := (zipIdx N).comp (fst Ns N)
  let rows := mapWithInput (f := fun (p : List Nat×Nat) (a : Nat×Nat) =>
    [(2*a.2,(((p.1.sum+p.2+1)*5^a.2+a.1:Nat):Int)),
     (2*a.2+1,(((p.1.sum+p.2+1)*5^a.2:Nat):Int))]) indexed subset_tag_row_poly
  exact ((flatten D).comp rows).of_enc_eq (fun p => by
    simp [subsetDefectRows,subset_tag_rows_zip,List.flatMap_def])

theorem subset_defect_radius_poly :
    ComputableInPolyTime (fun p : List Nat×Nat => subsetDefectRadius p.1 p.2) Q N :=
  binary_add' (base_radius_poly.comp subset_defect_rows_poly) tag_target_poly

theorem defect_head_poly : ComputableInPolyTime defectHead N N :=
  binary_add' (binary_mul' (const 3) (id' (encIn := N))) (const 1)

theorem point_defect_ramps_poly :
    ComputableInPolyTime (fun p : Nat×Nat => pointDefectRamps p.1 p.2) RR R := by
  let w := defect_head_poly.comp (fst N N)
  let t := snd N N
  let plus := binary_add' w t
  let first := t.prod (const (encOut := N) 2)
  let second := (binary_sub' w t).prod (const (encOut := N) 2)
  let third := (binary_sub' plus (const 1)).prod (const (encOut := N) 1)
  let fourth := (binary_add' plus (const 1)).prod (const (encOut := N) 1)
  exact cons' first (cons' second (cons' third (cons' fourth (const []))))

abbrev HeadDefectRequest := Ramps × ((Nat×Int) × Charges)

def subsetDefectRequest (xs : List Nat) (T : Nat) : HeadDefectRequest :=
  (pointDefectRamps (subsetDefectRadius xs T) (tagTarget xs T),
    (2*xs.length,(defectHead (subsetDefectRadius xs T):Int)),subsetDefectRows xs T)

theorem subset_defect_request_poly :
    ComputableInPolyTime (fun p : List Nat×Nat => subsetDefectRequest p.1 p.2)
      Q (encPair R (encPair D Ds)) := by
  let r := subset_defect_radius_poly
  let ramps := point_defect_ramps_poly.comp (r.prod tag_target_poly)
  let label := binary_mul' (const 2) (length_list_binary' (fst Ns N))
  let head := label.prod (intBin_natCast.comp (defect_head_poly.comp r))
  exact ramps.prod (head.prod subset_defect_rows_poly)

theorem subset_defect_request_exact (xs : List Nat) (T : Nat) (size : 2≤xs.length) :
    let q := subsetDefectRequest xs T
    HeadFits q.1 q.2.1 q.2.2 ↔ ¬SubsetTarget xs T :=
  subset_defect_head_fit_iff xs T size

theorem subset_defect_request_nodup (xs : List Nat) (T : Nat) :
    let q := subsetDefectRequest xs T
    ((q.2.1::q.2.2).map Prod.fst).Nodup := by
  change (((2*xs.length,(defectHead (subsetDefectRadius xs T):Int)) ::
    subsetTagRows (xs.sum+T+1) xs 0).map Prod.fst).Nodup
  rw [List.map_cons,subset_tag_names,List.nodup_cons]
  constructor
  · simp [List.mem_range']
  · exact List.nodup_range' _

#print axioms subset_defect_request_poly
#print axioms subset_defect_request_exact
#print axioms subset_defect_request_nodup

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

