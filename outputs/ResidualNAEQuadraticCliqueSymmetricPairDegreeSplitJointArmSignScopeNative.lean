import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmSignScopeClosure
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmSignDomainNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective TwoArmObjective Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev I := encIntBin
private abbrev U := encUnary
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev D := encPair N I
private abbrev Ds := encList D
private abbrev W := encCoupling
private abbrev Ws := encList W
private abbrev M := encPair Ds Ws
private abbrev A := encPair Ns Ds
private abbrev P := encPair M Ns
private abbrev Q := encPair P N

theorem scope_step_rows_poly :
    ComputableInPolyTime (fun p : List Nat×Charges=>scopeStepRows p.1 p.2) A Ds := by
  let d := snd A D
  let ns := (fst A D).fst'
  let signed := contains ns d.fst'
  let x := d.snd'
  let coeff := signed.ite (intBin_mul' (const 2) x) x
  exact mapWithInput (f:=fun (p : List Nat×Charges) d=>(d.1,if p.1.contains d.1 then 2*d.2 else d.2))
    (snd Ns Ds) (d.fst'.prod coeff)

theorem scope_field_offset_poly :
    ComputableInPolyTime (fun p : List Nat×Charges=>scopeFieldOffset p.1 p.2) A I := by
  let d := snd A D
  let ns := (fst A D).fst'
  let signed := contains ns d.fst'
  let vals := mapWithInput (f:=fun (p : List Nat×Charges) d=>if p.1.contains d.1 then d.2 else 0)
    (snd Ns Ds) (signed.ite d.snd' (const 0))
  exact intBin_sum.comp vals

theorem scope_field_modulus_poly :
    ComputableInPolyTime (fun p : List Nat×Charges=>scopeFieldModulus p.1 p.2) A N :=
  base_divisor_poly.comp scope_step_rows_poly

theorem modulus_distance_poly :
    ComputableInPolyTime (fun p : Nat×Int=>modulusDistance p.1 p.2) (encPair N I) N := by
  let g := fst N I
  let r := intBin_natAbs.comp (intBin_mod' (snd N I) (intBin_natCast.comp g))
  exact binary_min' r (binary_sub' g r)

theorem scope_field_lattice_lower_poly :
    ComputableInPolyTime (fun p : List Nat×Charges=>scopeFieldLatticeLower p.1 p.2) A N :=
  modulus_distance_poly.comp (scope_field_modulus_poly.prod scope_field_offset_poly)

private theorem foldr_max_poly :
    ComputableInPolyTime (fun xs : List Nat=>xs.foldr max 0) Ns N := by
  let step := binary_max' (snd (encPair B N) N) (fst (encPair B N) N).snd'
  have run := foldlWith_of_bounded_growth (step:=fun (_ : Bool) state value=>max value state)
    (const (encIn:=Ns) (encOut:=B) false) (listReverse N) (const 0) step
    (growth:=fun xs=>(Ns xs).length) .self (fun xs state value mem=>by
      have size : (N value).length≤(Ns xs).length := length_le_encList_of_mem N (List.mem_reverse.mp mem)
      by_cases le : value ≤ state
      · rw [max_eq_right le]; omega
      · rw [max_eq_left (by omega)]; omega)
  exact run.of_enc_eq (fun xs=>by rw [List.foldr_eq_foldl_reverse])

theorem scope_dominant_row_poly :
    ComputableInPolyTime (fun p : Charges×(Nat×Int)=>scopeDominantRow p.1 p.2) (encPair Ds D) N := by
  let base := base_radius_poly.comp (fst Ds D)
  let x := intBin_natAbs.comp (snd Ds D).snd'
  exact binary_sub' x (binary_sub' base x)

theorem scope_field_dominant_lower_poly :
    ComputableInPolyTime (fun p : List Nat×Charges=>scopeFieldDominantLower p.1 p.2) A N := by
  let d := snd A D
  let ns := (fst A D).fst'
  let accepted := filterWithInput (test:=fun (p : List Nat×Charges) d=>p.1.contains d.1)
    (snd Ns Ds) (contains ns d.fst')
  let term := scope_dominant_row_poly.comp (((fst A D).snd').prod d)
  let vals := mapWithInput (f:=fun (p : List Nat×Charges) d=>scopeDominantRow p.2 d) accepted term
  exact foldr_max_poly.comp vals

theorem scope_field_lower_poly :
    ComputableInPolyTime (fun p : (Model×List Nat)×Nat=>scopeFieldLower p.1.2 p.1.1 p.2) Q N := by
  let env := fst P N
  let u := snd P N
  let bs := coefficient_rows_poly.comp (env.fst'.prod u)
  let args := env.snd'.prod bs
  exact binary_max' (scope_field_lattice_lower_poly.comp args) (scope_field_dominant_lower_poly.comp args)

theorem scope_candidate_poly :
    ComputableInPolyTime (fun p : (Model×List Nat)×Nat=>scopeCandidate p.1.1 p.1.2 p.2) Q B := by
  let env := fst P N
  let u := snd P N
  let away := bool_not.comp (contains env.snd' u)
  let diag := local_diag_poly.comp (env.fst'.prod u)
  let bound := intBin_natCast.comp scope_field_lower_poly
  exact bool_and' away (intBin_le' diag bound)

theorem scope_find_poly :
    ComputableInPolyTime (fun p : Model×List Nat=>scopeFind p.1 p.2) P (encOption N) :=
  findWithInput (test:=fun (p : Model×List Nat) u=>scopeCandidate p.1 p.2 u)
    (model_names_poly.comp (fst M Ns)) scope_candidate_poly

theorem scope_advance_poly :
    ComputableInPolyTime (fun p : Model×List Nat=>scopeAdvance p.1 p.2) P Ns :=
  optionElimWithInput (body:=fun (p : Model×List Nat) u=>u::p.2)
    scope_find_poly (snd M Ns) (cons' (snd P N) (fst P N).snd')

private def scopeListBound (m : Model) : Nat :=
  let n := (Ns (modelNames m)).length
  n*(2*n+1)

private theorem scope_list_bound_poly : PolyBounded (fun m : Model=>(M m).length) scopeListBound := by
  unfold scopeListBound
  have h := model_names_poly.polyBounded_length
  exact h.mul (((PolyBounded.const 2).mul h).add (.const 1))

theorem scope_iterate_encoded_bound (m : Model) (i : Nat) :
    (Ns ((scopeAdvance m)^[i] [])).length ≤ scopeListBound m := by
  let ns := (scopeAdvance m)^[i] []
  let n := (Ns (modelNames m)).length
  obtain ⟨nd,sub⟩ := scope_iterate_support m [] i (by simp) (by simp)
  have len : ns.length≤n := (nd.length_le_of_subset sub).trans (length_le_length_encList N _)
  have bits : ∀ v∈ns,(N v).length≤n := fun v vm=>length_le_encList_of_mem N (sub vm)
  exact (length_encList_le N ns bits).trans (Nat.mul_le_mul_right _ len)

theorem scope_closure_poly : ComputableInPolyTime scopeClosure M Ns :=
  iterateWith (step:=scopeAdvance) id' ((length_list N).comp model_names_poly) (const [])
    scope_advance_poly scope_list_bound_poly (fun m i _=>scope_iterate_encoded_bound m i)

theorem scope_complete_poly : ComputableInPolyTime scopeComplete M B := by
  let names := model_names_poly
  let signed := contains (scope_closure_poly.comp (fst M N)) (snd M N)
  exact allWithInput (test:=fun (m : Model) u=>(scopeClosure m).contains u) names signed

#print axioms scope_field_lower_poly
#print axioms scope_closure_poly
#print axioms scope_complete_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
